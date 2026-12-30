// Lean compiler output
// Module: Lean.DocString.Add
// Imports: import Lean.Elab.DocString public import Lean.DocString.DeferredCheck public import Lean.DocString.Types import Lean.DocString.Parser public import Lean.Elab.Term.TermElabM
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
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
extern lean_object* l_Lean_Doc_deferredCheckExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Doc_Parser_BlockCtxt_forDocString(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_mkParserState(lean_object*);
lean_object* l_Lean_Parser_ParserState_setPos(lean_object*, lean_object*);
lean_object* l_Lean_Doc_Parser_documentFn(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_getTokenTable(lean_object*);
lean_object* l_Lean_Parser_ParserFn_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_allErrors(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Doc_Parser_locateError(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_Error_toString(lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Doc_elabModSnippet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Doc_DocM_execForModule___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getMainVersoModuleDocs(lean_object*);
lean_object* l_Lean_VersoModuleDocs_terminalNesting(lean_object*);
lean_object* l_Lean_TSyntax_getVersoBlocks(lean_object*);
lean_object* l_Lean_getMainModuleDoc(lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addVersoModuleDocSnippet(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
extern lean_object* l_Lean_versoDocStringExt;
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_TSyntax_getDocString(lean_object*);
lean_object* l_Lean_rewriteManualLinksCore(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo_x3f(lean_object*);
lean_object* l_Lean_SourceInfo_getPos_x3f(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_docStringExt;
lean_object* l_String_removeLeadingSpaces(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_FileMap_ofString(lean_object*);
struct lean_results_1 l_Lean_Core_getAndEmptyMessageLog___redArg(lean_object*);
struct lean_results_1 l_Lean_Core_setMessageLog___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Doc_elabBlocks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Doc_DocM_exec___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_toArray(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_getDocStringText___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_logErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_logError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_instMonadEIO___aux__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_setEnv___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Doc_parseFailureKind;
lean_object* l_Lean_Syntax_getAtomVal(lean_object*);
uint8_t l_Lean_isVersoDocComment(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_findInternalDocString_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_removeBuiltinDocString(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage___closed__0 = (const lean_object*)&l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_document_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_document_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_parseFailure_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_parseFailure_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_stx(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_stx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringView_of(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoDocstringView_of___boxed(lean_object*);
static const lean_string_object l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "The "};
static const lean_object* l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__0 = (const lean_object*)&l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__0_value;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__1;
static const lean_string_object l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = " of this documentation comment has no source location, so it cannot be parsed."};
static const lean_object* l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__2 = (const lean_object*)&l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__2_value;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_noSourceLocation(lean_object*);
static const lean_string_object l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "closing delimiter"};
static const lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__0 = (const lean_object*)&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__0_value;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__1;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2;
static const lean_string_object l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "content"};
static const lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__3 = (const lean_object*)&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__3_value;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__4;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5;
static const lean_string_object l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "opening delimiter"};
static const lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__6 = (const lean_object*)&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__6_value;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__7;
static lean_once_cell_t l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Add_0__Lean_docCommentRange(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___boxed(lean_object*);
static const lean_string_object l_Lean_docStringRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "This documentation comment has an unexpected structure, so it cannot be parsed."};
static const lean_object* l_Lean_docStringRange___closed__0 = (const lean_object*)&l_Lean_docStringRange___closed__0_value;
static lean_once_cell_t l_Lean_docStringRange___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_docStringRange___closed__1;
static lean_once_cell_t l_Lean_docStringRange___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_docStringRange___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_docStringRange(lean_object*);
LEAN_EXPORT lean_object* l_Lean_docStringRange___boxed(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_parseVersoDocStringAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_parseVersoDocStringAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_parseVersoDocString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_parseVersoDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_reportVersoParseFailure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_reportVersoParseFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Add_0__Lean_execVersoBlocks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_versoDocStringOfText_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_versoDocStringOfText_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_versoDocStringOfText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_versoDocStringOfText___closed__0 = (const lean_object*)&l_Lean_versoDocStringOfText___closed__0_value;
static const lean_ctor_object l_Lean_versoDocStringOfText___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_versoDocStringOfText___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_versoDocStringOfText___closed__1 = (const lean_object*)&l_Lean_versoDocStringOfText___closed__1_value;
static const lean_closure_object l_Lean_versoDocStringOfText___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_Parser_documentFn, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_versoDocStringOfText___closed__1_value)} };
static const lean_object* l_Lean_versoDocStringOfText___closed__2 = (const lean_object*)&l_Lean_versoDocStringOfText___closed__2_value;
static const lean_array_object l_Lean_versoDocStringOfText___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_versoDocStringOfText___closed__3 = (const lean_object*)&l_Lean_versoDocStringOfText___closed__3_value;
static const lean_ctor_object l_Lean_versoDocStringOfText___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_versoDocStringOfText___closed__3_value),((lean_object*)&l_Lean_versoDocStringOfText___closed__3_value)}};
static const lean_object* l_Lean_versoDocStringOfText___closed__4 = (const lean_object*)&l_Lean_versoDocStringOfText___closed__4_value;
static const lean_ctor_object l_Lean_versoDocStringOfText___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_versoDocStringOfText___closed__4_value),((lean_object*)&l_Lean_versoDocStringOfText___closed__3_value)}};
static const lean_object* l_Lean_versoDocStringOfText___closed__5 = (const lean_object*)&l_Lean_versoDocStringOfText___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_versoDocStringOfText(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_versoDocStringOfText___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_versoDocString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_versoDocString___closed__0 = (const lean_object*)&l_Lean_versoDocString___closed__0_value;
static const lean_string_object l_Lean_versoDocString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_versoDocString___closed__1 = (const lean_object*)&l_Lean_versoDocString___closed__1_value;
static const lean_string_object l_Lean_versoDocString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_versoDocString___closed__2 = (const lean_object*)&l_Lean_versoDocString___closed__2_value;
static const lean_string_object l_Lean_versoDocString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "versoCommentBody"};
static const lean_object* l_Lean_versoDocString___closed__3 = (const lean_object*)&l_Lean_versoDocString___closed__3_value;
static const lean_ctor_object l_Lean_versoDocString___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_versoDocString___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_versoDocString___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_versoDocString___closed__4_value_aux_0),((lean_object*)&l_Lean_versoDocString___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_versoDocString___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_versoDocString___closed__4_value_aux_1),((lean_object*)&l_Lean_versoDocString___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_versoDocString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_versoDocString___closed__4_value_aux_2),((lean_object*)&l_Lean_versoDocString___closed__3_value),LEAN_SCALAR_PTR_LITERAL(13, 150, 193, 173, 39, 149, 4, 235)}};
static const lean_object* l_Lean_versoDocString___closed__4 = (const lean_object*)&l_Lean_versoDocString___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_versoDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_versoDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_versoModDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_versoModDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_versoDocStringFromString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_versoDocStringFromString___closed__0 = (const lean_object*)&l_Lean_versoDocStringFromString___closed__0_value;
static const lean_string_object l_Lean_versoDocStringFromString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_versoDocStringFromString___closed__1 = (const lean_object*)&l_Lean_versoDocStringFromString___closed__1_value;
static const lean_ctor_object l_Lean_versoDocStringFromString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_versoDocStringFromString___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_versoDocStringFromString___closed__2 = (const lean_object*)&l_Lean_versoDocStringFromString___closed__2_value;
static const lean_ctor_object l_Lean_versoDocStringFromString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_versoDocStringFromString___closed__2_value),((lean_object*)&l_Lean_versoDocStringFromString___closed__0_value)}};
static const lean_object* l_Lean_versoDocStringFromString___closed__3 = (const lean_object*)&l_Lean_versoDocStringFromString___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_versoDocStringFromString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_versoDocStringFromString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__4(lean_object*, lean_object*);
static const lean_string_object l_Lean_addMarkdownDocString___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "invalid doc string, declaration `"};
static const lean_object* l_Lean_addMarkdownDocString___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_addMarkdownDocString___redArg___lam__5___closed__0_value;
static lean_once_cell_t l_Lean_addMarkdownDocString___redArg___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMarkdownDocString___redArg___lam__5___closed__1;
static const lean_string_object l_Lean_addMarkdownDocString___redArg___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is in an imported module"};
static const lean_object* l_Lean_addMarkdownDocString___redArg___lam__5___closed__2 = (const lean_object*)&l_Lean_addMarkdownDocString___redArg___lam__5___closed__2_value;
static lean_once_cell_t l_Lean_addMarkdownDocString___redArg___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMarkdownDocString___redArg___lam__5___closed__3;
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__0_value;
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__1_value;
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__2_value;
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__3_value;
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__4 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__4_value;
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__5 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__5_value;
static const lean_closure_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__6 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__6_value;
static const lean_ctor_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__0_value),((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__1_value)}};
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__7 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__7_value;
static const lean_ctor_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__7_value),((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__2_value),((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__3_value),((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__4_value),((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__5_value)}};
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__8 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__8_value;
static const lean_ctor_object l_Lean_addVersoDocStringCore___redArg___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__8_value),((lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__6_value)}};
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___closed__9 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__2___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "invalid doc string, declaration '"};
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0_value;
static const lean_string_object l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "' is in an imported module"};
static const lean_object* l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Error adding module docs: "};
static const lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = "Can't add Verso-format module docs because there is already Markdown-format content present."};
static const lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__3;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__4;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__6;
static lean_once_cell_t l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_addVersoDocString_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoDocStringFromString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringFromString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected doc string"};
static const lean_object* l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__1;
static const lean_string_object l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "commentBody"};
static const lean_object* l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__2 = (const lean_object*)&l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addDocStringOf(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "invalid doc string removal, declaration `"};
static const lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__0 = (const lean_object*)&l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_makeDocStringVerso___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Documentation for `"};
static const lean_object* l_Lean_makeDocStringVerso___closed__0 = (const lean_object*)&l_Lean_makeDocStringVerso___closed__0_value;
static lean_once_cell_t l_Lean_makeDocStringVerso___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_makeDocStringVerso___closed__1;
static const lean_string_object l_Lean_makeDocStringVerso___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "` is already in Verso format"};
static const lean_object* l_Lean_makeDocStringVerso___closed__2 = (const lean_object*)&l_Lean_makeDocStringVerso___closed__2_value;
static lean_once_cell_t l_Lean_makeDocStringVerso___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_makeDocStringVerso___closed__3;
static const lean_string_object l_Lean_makeDocStringVerso___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "No documentation found for `"};
static const lean_object* l_Lean_makeDocStringVerso___closed__4 = (const lean_object*)&l_Lean_makeDocStringVerso___closed__4_value;
static lean_once_cell_t l_Lean_makeDocStringVerso___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_makeDocStringVerso___closed__5;
static const lean_string_object l_Lean_makeDocStringVerso___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_makeDocStringVerso___closed__6 = (const lean_object*)&l_Lean_makeDocStringVerso___closed__6_value;
static lean_once_cell_t l_Lean_makeDocStringVerso___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_makeDocStringVerso___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_makeDocStringVerso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_makeDocStringVerso___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addDocString_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocString_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoModDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__0(lean_object* v_toPure_1_, lean_object* v_____s_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_box(0);
v___x_4_ = lean_apply_2(v_toPure_1_, lean_box(0), v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__1(lean_object* v___x_5_, lean_object* v_toPure_6_, lean_object* v_r_7_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_8_, 0, v___x_5_);
v___x_9_ = lean_apply_2(v_toPure_6_, lean_box(0), v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__3(lean_object* v___y_10_, lean_object* v_str_11_, lean_object* v_inst_12_, lean_object* v_inst_13_, lean_object* v_inst_14_, lean_object* v_inst_15_, lean_object* v_toBind_16_, lean_object* v___f_17_, lean_object* v___f_18_, lean_object* v_a_19_, lean_object* v_x_20_, lean_object* v___y_21_){
_start:
{
lean_object* v_fst_22_; 
v_fst_22_ = lean_ctor_get(v_a_19_, 0);
lean_inc(v_fst_22_);
if (lean_obj_tag(v___y_10_) == 1)
{
lean_object* v_snd_23_; lean_object* v_start_24_; lean_object* v_stop_25_; lean_object* v___x_27_; uint8_t v_isShared_28_; uint8_t v_isSharedCheck_48_; 
lean_dec(v___f_18_);
v_snd_23_ = lean_ctor_get(v_a_19_, 1);
lean_inc(v_snd_23_);
lean_dec_ref(v_a_19_);
v_start_24_ = lean_ctor_get(v_fst_22_, 0);
v_stop_25_ = lean_ctor_get(v_fst_22_, 1);
v_isSharedCheck_48_ = !lean_is_exclusive(v_fst_22_);
if (v_isSharedCheck_48_ == 0)
{
v___x_27_ = v_fst_22_;
v_isShared_28_ = v_isSharedCheck_48_;
goto v_resetjp_26_;
}
else
{
lean_inc(v_stop_25_);
lean_inc(v_start_24_);
lean_dec(v_fst_22_);
v___x_27_ = lean_box(0);
v_isShared_28_ = v_isSharedCheck_48_;
goto v_resetjp_26_;
}
v_resetjp_26_:
{
lean_object* v_val_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_47_; 
v_val_29_ = lean_ctor_get(v___y_10_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v___y_10_);
if (v_isSharedCheck_47_ == 0)
{
v___x_31_ = v___y_10_;
v_isShared_32_ = v_isSharedCheck_47_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_val_29_);
lean_dec(v___y_10_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_47_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_39_; 
v___x_33_ = lean_nat_add(v_val_29_, v_start_24_);
v___x_34_ = lean_nat_add(v_val_29_, v_stop_25_);
lean_dec(v_val_29_);
v___x_35_ = 0;
v___x_36_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_36_, 0, v___x_33_);
lean_ctor_set(v___x_36_, 1, v___x_34_);
lean_ctor_set_uint8(v___x_36_, sizeof(void*)*2, v___x_35_);
v___x_37_ = lean_string_utf8_extract(v_str_11_, v_start_24_, v_stop_25_);
lean_dec(v_stop_25_);
lean_dec(v_start_24_);
if (v_isShared_28_ == 0)
{
lean_ctor_set_tag(v___x_27_, 2);
lean_ctor_set(v___x_27_, 1, v___x_37_);
lean_ctor_set(v___x_27_, 0, v___x_36_);
v___x_39_ = v___x_27_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v___x_37_);
v___x_39_ = v_reuseFailAlloc_46_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
lean_object* v___x_41_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set_tag(v___x_31_, 3);
lean_ctor_set(v___x_31_, 0, v_snd_23_);
v___x_41_ = v___x_31_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_snd_23_);
v___x_41_ = v_reuseFailAlloc_45_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
v___x_43_ = l_Lean_logErrorAt___redArg(v_inst_12_, v_inst_13_, v_inst_14_, v_inst_15_, v___x_39_, v___x_42_);
v___x_44_ = lean_apply_4(v_toBind_16_, lean_box(0), lean_box(0), v___x_43_, v___f_17_);
return v___x_44_;
}
}
}
}
}
else
{
lean_object* v_snd_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
lean_dec(v_fst_22_);
lean_dec(v___f_17_);
lean_dec(v___y_10_);
v_snd_49_ = lean_ctor_get(v_a_19_, 1);
lean_inc(v_snd_49_);
lean_dec_ref(v_a_19_);
v___x_50_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_50_, 0, v_snd_49_);
v___x_51_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_51_, 0, v___x_50_);
v___x_52_ = l_Lean_logError___redArg(v_inst_12_, v_inst_13_, v_inst_14_, v_inst_15_, v___x_51_);
v___x_53_ = lean_apply_4(v_toBind_16_, lean_box(0), lean_box(0), v___x_52_, v___f_18_);
return v___x_53_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__3___boxed(lean_object* v___y_54_, lean_object* v_str_55_, lean_object* v_inst_56_, lean_object* v_inst_57_, lean_object* v_inst_58_, lean_object* v_inst_59_, lean_object* v_toBind_60_, lean_object* v___f_61_, lean_object* v___f_62_, lean_object* v_a_63_, lean_object* v_x_64_, lean_object* v___y_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lean_validateDocComment___redArg___lam__3(v___y_54_, v_str_55_, v_inst_56_, v_inst_57_, v_inst_58_, v_inst_59_, v_toBind_60_, v___f_61_, v___f_62_, v_a_63_, v_x_64_, v___y_65_);
lean_dec_ref(v_str_55_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___lam__2(lean_object* v_toPure_67_, lean_object* v___y_68_, lean_object* v_str_69_, lean_object* v_inst_70_, lean_object* v_inst_71_, lean_object* v_inst_72_, lean_object* v_inst_73_, lean_object* v_toBind_74_, lean_object* v___f_75_, lean_object* v_____x_76_){
_start:
{
lean_object* v_fst_77_; lean_object* v___x_78_; lean_object* v___f_79_; lean_object* v___f_80_; size_t v_sz_81_; size_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_fst_77_ = lean_ctor_get(v_____x_76_, 0);
lean_inc(v_fst_77_);
lean_dec_ref(v_____x_76_);
v___x_78_ = lean_box(0);
v___f_79_ = lean_alloc_closure((void*)(l_Lean_validateDocComment___redArg___lam__1), 3, 2);
lean_closure_set(v___f_79_, 0, v___x_78_);
lean_closure_set(v___f_79_, 1, v_toPure_67_);
lean_inc_ref(v___f_79_);
lean_inc(v_toBind_74_);
lean_inc_ref(v_inst_70_);
v___f_80_ = lean_alloc_closure((void*)(l_Lean_validateDocComment___redArg___lam__3___boxed), 12, 9);
lean_closure_set(v___f_80_, 0, v___y_68_);
lean_closure_set(v___f_80_, 1, v_str_69_);
lean_closure_set(v___f_80_, 2, v_inst_70_);
lean_closure_set(v___f_80_, 3, v_inst_71_);
lean_closure_set(v___f_80_, 4, v_inst_72_);
lean_closure_set(v___f_80_, 5, v_inst_73_);
lean_closure_set(v___f_80_, 6, v_toBind_74_);
lean_closure_set(v___f_80_, 7, v___f_79_);
lean_closure_set(v___f_80_, 8, v___f_79_);
v_sz_81_ = lean_array_size(v_fst_77_);
v___x_82_ = ((size_t)0ULL);
v___x_83_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_70_, v_fst_77_, v___f_80_, v_sz_81_, v___x_82_, v___x_78_);
v___x_84_ = lean_apply_4(v_toBind_74_, lean_box(0), lean_box(0), v___x_83_, v___f_75_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg(lean_object* v_inst_85_, lean_object* v_inst_86_, lean_object* v_inst_87_, lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_docstring_90_){
_start:
{
lean_object* v_toApplicative_91_; lean_object* v_toBind_92_; lean_object* v_toPure_93_; lean_object* v_str_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___f_98_; lean_object* v___y_100_; 
v_toApplicative_91_ = lean_ctor_get(v_inst_85_, 0);
v_toBind_92_ = lean_ctor_get(v_inst_85_, 1);
lean_inc(v_toBind_92_);
v_toPure_93_ = lean_ctor_get(v_toApplicative_91_, 1);
lean_inc_n(v_toPure_93_, 2);
v_str_94_ = l_Lean_TSyntax_getDocString(v_docstring_90_);
v___x_95_ = lean_unsigned_to_nat(1u);
v___x_96_ = l_Lean_Syntax_getArg(v_docstring_90_, v___x_95_);
v___x_97_ = l_Lean_Syntax_getHeadInfo_x3f(v___x_96_);
lean_dec(v___x_96_);
v___f_98_ = lean_alloc_closure((void*)(l_Lean_validateDocComment___redArg___lam__0), 2, 1);
lean_closure_set(v___f_98_, 0, v_toPure_93_);
if (!lean_is_scalar(v___x_97_))
{
lean_object* v_val_107_; uint8_t v___x_108_; lean_object* v___x_109_; 
v_val_107_ = lean_ctor_get(v___x_97_, 0);
lean_inc(v_val_107_);
lean_dec_ref_known(v___x_97_, 1);
v___x_108_ = 0;
v___x_109_ = l_Lean_SourceInfo_getPos_x3f(v_val_107_, v___x_108_);
lean_dec(v_val_107_);
v___y_100_ = v___x_109_;
goto v___jp_99_;
}
else
{
lean_object* v___x_106_; 
v___x_106_ = lean_box(0);
v___y_100_ = v___x_106_;
goto v___jp_99_;
}
v___jp_99_:
{
lean_object* v___f_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
lean_inc(v_toBind_92_);
lean_inc_ref(v_str_94_);
v___f_101_ = lean_alloc_closure((void*)(l_Lean_validateDocComment___redArg___lam__2), 10, 9);
lean_closure_set(v___f_101_, 0, v_toPure_93_);
lean_closure_set(v___f_101_, 1, v___y_100_);
lean_closure_set(v___f_101_, 2, v_str_94_);
lean_closure_set(v___f_101_, 3, v_inst_85_);
lean_closure_set(v___f_101_, 4, v_inst_87_);
lean_closure_set(v___f_101_, 5, v_inst_88_);
lean_closure_set(v___f_101_, 6, v_inst_89_);
lean_closure_set(v___f_101_, 7, v_toBind_92_);
lean_closure_set(v___f_101_, 8, v___f_98_);
v___x_102_ = l_Lean_rewriteManualLinksCore(v_str_94_);
v___x_103_ = lean_alloc_closure((void*)(l_instMonadEIO___aux__5___boxed), 4, 3);
lean_closure_set(v___x_103_, 0, lean_box(0));
lean_closure_set(v___x_103_, 1, lean_box(0));
lean_closure_set(v___x_103_, 2, v___x_102_);
v___x_104_ = lean_apply_2(v_inst_86_, lean_box(0), v___x_103_);
v___x_105_ = lean_apply_4(v_toBind_92_, lean_box(0), lean_box(0), v___x_104_, v___f_101_);
return v___x_105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___redArg___boxed(lean_object* v_inst_110_, lean_object* v_inst_111_, lean_object* v_inst_112_, lean_object* v_inst_113_, lean_object* v_inst_114_, lean_object* v_docstring_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lean_validateDocComment___redArg(v_inst_110_, v_inst_111_, v_inst_112_, v_inst_113_, v_inst_114_, v_docstring_115_);
lean_dec(v_docstring_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment(lean_object* v_m_117_, lean_object* v_inst_118_, lean_object* v_inst_119_, lean_object* v_inst_120_, lean_object* v_inst_121_, lean_object* v_inst_122_, lean_object* v_docstring_123_){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = l_Lean_validateDocComment___redArg(v_inst_118_, v_inst_119_, v_inst_120_, v_inst_121_, v_inst_122_, v_docstring_123_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___boxed(lean_object* v_m_125_, lean_object* v_inst_126_, lean_object* v_inst_127_, lean_object* v_inst_128_, lean_object* v_inst_129_, lean_object* v_inst_130_, lean_object* v_docstring_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l_Lean_validateDocComment(v_m_125_, v_inst_126_, v_inst_127_, v_inst_128_, v_inst_129_, v_inst_130_, v_docstring_131_);
lean_dec(v_docstring_131_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage(lean_object* v_ictx_134_, lean_object* v_pos_135_, lean_object* v_e_136_){
_start:
{
lean_object* v___x_137_; lean_object* v_snd_138_; lean_object* v_fst_139_; lean_object* v_fst_140_; lean_object* v_snd_141_; lean_object* v_fileName_142_; lean_object* v_fileMap_143_; lean_object* v___x_144_; lean_object* v___y_146_; 
v___x_137_ = l_Lean_Doc_Parser_locateError(v_ictx_134_, v_pos_135_, v_e_136_);
v_snd_138_ = lean_ctor_get(v___x_137_, 1);
lean_inc(v_snd_138_);
v_fst_139_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_fst_139_);
lean_dec_ref(v___x_137_);
v_fst_140_ = lean_ctor_get(v_snd_138_, 0);
lean_inc(v_fst_140_);
v_snd_141_ = lean_ctor_get(v_snd_138_, 1);
lean_inc(v_snd_141_);
lean_dec(v_snd_138_);
v_fileName_142_ = lean_ctor_get(v_ictx_134_, 1);
lean_inc_ref(v_fileName_142_);
v_fileMap_143_ = lean_ctor_get(v_ictx_134_, 2);
lean_inc_ref_n(v_fileMap_143_, 2);
lean_dec_ref(v_ictx_134_);
v___x_144_ = l_Lean_FileMap_toPosition(v_fileMap_143_, v_fst_139_);
lean_dec(v_fst_139_);
if (!lean_is_scalar(v_fst_140_))
{
lean_object* v_val_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_164_; 
v_val_156_ = lean_ctor_get(v_fst_140_, 0);
v_isSharedCheck_164_ = !lean_is_exclusive(v_fst_140_);
if (v_isSharedCheck_164_ == 0)
{
v___x_158_ = v_fst_140_;
v_isShared_159_ = v_isSharedCheck_164_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_val_156_);
lean_dec(v_fst_140_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_164_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; lean_object* v___x_162_; 
v___x_160_ = l_Lean_FileMap_toPosition(v_fileMap_143_, v_val_156_);
lean_dec(v_val_156_);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 0, v___x_160_);
v___x_162_ = v___x_158_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_160_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
v___y_146_ = v___x_162_;
goto v___jp_145_;
}
}
}
else
{
lean_object* v___x_155_; 
lean_dec_ref(v_fileMap_143_);
v___x_155_ = lean_box(0);
v___y_146_ = v___x_155_;
goto v___jp_145_;
}
v___jp_145_:
{
uint8_t v___x_147_; uint8_t v___x_148_; uint8_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_147_ = 1;
v___x_148_ = 2;
v___x_149_ = 0;
v___x_150_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage___closed__0));
v___x_151_ = l_Lean_Parser_Error_toString(v_snd_141_);
v___x_152_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_152_, 0, v___x_151_);
v___x_153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
v___x_154_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_154_, 0, v_fileName_142_);
lean_ctor_set(v___x_154_, 1, v___x_144_);
lean_ctor_set(v___x_154_, 2, v___y_146_);
lean_ctor_set(v___x_154_, 3, v___x_150_);
lean_ctor_set(v___x_154_, 4, v___x_153_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*5, v___x_147_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*5 + 1, v___x_148_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*5 + 2, v___x_149_);
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorIdx___impl(lean_object* v_x_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lean_obj_tag_nat(v_x_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorIdx___impl___boxed(lean_object* v_x_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_VersoDocstringMarkup_ctorIdx___impl(v_x_167_);
lean_dec_ref(v_x_167_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorElim___redArg(lean_object* v_t_169_, lean_object* v_k_170_){
_start:
{
lean_object* v_doc_171_; lean_object* v___x_172_; 
v_doc_171_ = lean_ctor_get(v_t_169_, 0);
lean_inc(v_doc_171_);
lean_dec_ref(v_t_169_);
v___x_172_ = lean_apply_1(v_k_170_, v_doc_171_);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorElim(lean_object* v_motive_173_, lean_object* v_ctorIdx_174_, lean_object* v_t_175_, lean_object* v_h_176_, lean_object* v_k_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = l_Lean_VersoDocstringMarkup_ctorElim___redArg(v_t_175_, v_k_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_ctorElim___boxed(lean_object* v_motive_179_, lean_object* v_ctorIdx_180_, lean_object* v_t_181_, lean_object* v_h_182_, lean_object* v_k_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_VersoDocstringMarkup_ctorElim(v_motive_179_, v_ctorIdx_180_, v_t_181_, v_h_182_, v_k_183_);
lean_dec(v_ctorIdx_180_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_document_elim___redArg(lean_object* v_t_185_, lean_object* v_document_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Lean_VersoDocstringMarkup_ctorElim___redArg(v_t_185_, v_document_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_document_elim(lean_object* v_motive_188_, lean_object* v_t_189_, lean_object* v_h_190_, lean_object* v_document_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l_Lean_VersoDocstringMarkup_ctorElim___redArg(v_t_189_, v_document_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_parseFailure_elim___redArg(lean_object* v_t_193_, lean_object* v_parseFailure_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l_Lean_VersoDocstringMarkup_ctorElim___redArg(v_t_193_, v_parseFailure_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_parseFailure_elim(lean_object* v_motive_196_, lean_object* v_t_197_, lean_object* v_h_198_, lean_object* v_parseFailure_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Lean_VersoDocstringMarkup_ctorElim___redArg(v_t_197_, v_parseFailure_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_stx(lean_object* v_x_201_){
_start:
{
lean_object* v_doc_202_; 
v_doc_202_ = lean_ctor_get(v_x_201_, 0);
lean_inc(v_doc_202_);
return v_doc_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringMarkup_stx___boxed(lean_object* v_x_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l_Lean_VersoDocstringMarkup_stx(v_x_203_);
lean_dec_ref(v_x_203_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringView_of(lean_object* v_docComment_205_){
_start:
{
lean_object* v___x_206_; lean_object* v_body_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___y_211_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; 
v___x_206_ = lean_unsigned_to_nat(1u);
v_body_207_ = l_Lean_Syntax_getArg(v_docComment_205_, v___x_206_);
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = l_Lean_Syntax_getArg(v_docComment_205_, v___x_208_);
v___x_214_ = l_Lean_Syntax_getArg(v_body_207_, v___x_208_);
v___x_215_ = l_Lean_Doc_parseFailureKind;
lean_inc(v___x_214_);
v___x_216_ = l_Lean_Syntax_isOfKind(v___x_214_, v___x_215_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; 
v___x_217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_217_, 0, v___x_214_);
v___y_211_ = v___x_217_;
goto v___jp_210_;
}
else
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = l_Lean_Syntax_getArg(v___x_214_, v___x_208_);
lean_dec(v___x_214_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
v___y_211_ = v___x_219_;
goto v___jp_210_;
}
v___jp_210_:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = l_Lean_Syntax_getArg(v_body_207_, v___x_206_);
lean_dec(v_body_207_);
v___x_213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_213_, 0, v___x_209_);
lean_ctor_set(v___x_213_, 1, v___y_211_);
lean_ctor_set(v___x_213_, 2, v___x_212_);
return v___x_213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoDocstringView_of___boxed(lean_object* v_docComment_220_){
_start:
{
lean_object* v_res_221_; 
v_res_221_ = l_Lean_VersoDocstringView_of(v_docComment_220_);
lean_dec(v_docComment_220_);
return v_res_221_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__1(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__0));
v___x_224_ = l_Lean_stringToMessageData(v___x_223_);
return v___x_224_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__3(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__2));
v___x_227_ = l_Lean_stringToMessageData(v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_noSourceLocation(lean_object* v_what_228_){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_229_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__1, &l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__1_once, _init_l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__1);
v___x_230_ = l_Lean_stringToMessageData(v_what_228_);
v___x_231_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_229_);
lean_ctor_set(v___x_231_, 1, v___x_230_);
v___x_232_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__3, &l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__3_once, _init_l___private_Lean_DocString_Add_0__Lean_noSourceLocation___closed__3);
v___x_233_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_231_);
lean_ctor_set(v___x_233_, 1, v___x_232_);
return v___x_233_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__1(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__0));
v___x_236_ = l___private_Lean_DocString_Add_0__Lean_noSourceLocation(v___x_235_);
return v___x_236_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2(void){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__1, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__1_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__1);
v___x_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
return v___x_238_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__4(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_240_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__3));
v___x_241_ = l___private_Lean_DocString_Add_0__Lean_noSourceLocation(v___x_240_);
return v___x_241_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5(void){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__4, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__4_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__4);
v___x_243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
return v___x_243_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__7(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__6));
v___x_246_ = l___private_Lean_DocString_Add_0__Lean_noSourceLocation(v___x_245_);
return v___x_246_;
}
}
static lean_object* _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__7, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__7_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__7);
v___x_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
return v___x_248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Add_0__Lean_docCommentRange(lean_object* v_view_249_){
_start:
{
lean_object* v_opener_250_; lean_object* v_markup_251_; lean_object* v_closer_252_; uint8_t v___x_253_; lean_object* v___x_254_; 
v_opener_250_ = lean_ctor_get(v_view_249_, 0);
v_markup_251_ = lean_ctor_get(v_view_249_, 1);
v_closer_252_ = lean_ctor_get(v_view_249_, 2);
v___x_253_ = 1;
v___x_254_ = l_Lean_Syntax_getPos_x3f(v_opener_250_, v___x_253_);
if (lean_obj_tag(v___x_254_) == 1)
{
lean_object* v_val_255_; lean_object* v___y_257_; lean_object* v_doc_267_; 
v_val_255_ = lean_ctor_get(v___x_254_, 0);
lean_inc(v_val_255_);
lean_dec_ref_known(v___x_254_, 1);
v_doc_267_ = lean_ctor_get(v_markup_251_, 0);
v___y_257_ = v_doc_267_;
goto v___jp_256_;
v___jp_256_:
{
lean_object* v___x_258_; 
v___x_258_ = l_Lean_Syntax_getPos_x3f(v___y_257_, v___x_253_);
if (lean_obj_tag(v___x_258_) == 1)
{
lean_object* v_val_259_; lean_object* v___x_260_; 
v_val_259_ = lean_ctor_get(v___x_258_, 0);
lean_inc(v_val_259_);
lean_dec_ref_known(v___x_258_, 1);
v___x_260_ = l_Lean_Syntax_getPos_x3f(v_closer_252_, v___x_253_);
if (lean_obj_tag(v___x_260_) == 1)
{
lean_object* v_val_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v_tag_264_; 
v_val_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_val_261_);
lean_dec_ref_known(v___x_260_, 1);
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v_val_259_);
lean_ctor_set(v___x_262_, 1, v_val_261_);
v___x_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_263_, 0, v_val_255_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___x_263_, v_tag_264_};
return _res;
}
else
{
lean_object* v___x_265_; 
lean_dec(v___x_260_);
lean_dec(v_val_259_);
lean_dec(v_val_255_);
v___x_265_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_265_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_265_);
lean_dec_ref(v___x_265_);
return _res;
}
}
else
{
lean_object* v___x_266_; 
lean_dec(v___x_258_);
lean_dec(v_val_255_);
v___x_266_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_266_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_266_);
lean_dec_ref(v___x_266_);
return _res;
}
}
}
else
{
lean_object* v___x_268_; 
lean_dec(v___x_254_);
v___x_268_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_268_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_268_);
lean_dec_ref(v___x_268_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_docCommentRange___boxed(lean_object* v_view_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Add_0__Lean_docCommentRange(v_view_269_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec_ref(v_view_269_);
return v_res_270_;
}
}
static lean_object* _init_l_Lean_docStringRange___closed__1(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = ((lean_object*)(l_Lean_docStringRange___closed__0));
v___x_273_ = l_Lean_stringToMessageData(v___x_272_);
return v___x_273_;
}
}
static lean_object* _init_l_Lean_docStringRange___closed__2(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lean_obj_once(&l_Lean_docStringRange___closed__1, &l_Lean_docStringRange___closed__1_once, _init_l_Lean_docStringRange___closed__1);
v___x_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_275_, 0, v___x_274_);
return v___x_275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_docStringRange(lean_object* v_docComment_276_){
_start:
{
if (lean_obj_tag(v_docComment_276_) == 1)
{
lean_object* v_args_279_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v_args_279_ = lean_ctor_get(v_docComment_276_, 2);
v___x_280_ = lean_array_get_size(v_args_279_);
v___x_281_ = lean_unsigned_to_nat(2u);
v___x_282_ = lean_nat_dec_eq(v___x_280_, v___x_281_);
if (v___x_282_ == 0)
{
goto v___jp_277_;
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_283_ = lean_unsigned_to_nat(1u);
v___x_284_ = lean_array_fget_borrowed(v_args_279_, v___x_283_);
if (lean_obj_tag(v___x_284_) == 1)
{
lean_object* v_args_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v_args_285_ = lean_ctor_get(v___x_284_, 2);
v___x_286_ = lean_array_get_size(v_args_285_);
v___x_287_ = lean_nat_dec_eq(v___x_286_, v___x_281_);
if (v___x_287_ == 0)
{
goto v___jp_277_;
}
else
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = lean_unsigned_to_nat(0u);
v___x_289_ = lean_array_fget_borrowed(v_args_279_, v___x_288_);
v___x_290_ = l_Lean_Syntax_getPos_x3f(v___x_289_, v___x_287_);
if (lean_obj_tag(v___x_290_) == 1)
{
lean_object* v_val_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v_val_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_val_291_);
lean_dec_ref_known(v___x_290_, 1);
v___x_292_ = lean_array_fget_borrowed(v_args_285_, v___x_288_);
v___x_293_ = l_Lean_Syntax_getPos_x3f(v___x_292_, v___x_287_);
if (lean_obj_tag(v___x_293_) == 1)
{
lean_object* v_val_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v_val_294_ = lean_ctor_get(v___x_293_, 0);
lean_inc(v_val_294_);
lean_dec_ref_known(v___x_293_, 1);
v___x_295_ = lean_array_fget_borrowed(v_args_285_, v___x_283_);
v___x_296_ = l_Lean_Syntax_getPos_x3f(v___x_295_, v___x_287_);
if (lean_obj_tag(v___x_296_) == 1)
{
lean_object* v_val_297_; lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v_tag_300_; 
v_val_297_ = lean_ctor_get(v___x_296_, 0);
lean_inc(v_val_297_);
lean_dec_ref_known(v___x_296_, 1);
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v_val_294_);
lean_ctor_set(v___x_298_, 1, v_val_297_);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v_val_291_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
else
{
lean_object* v___x_301_; 
lean_dec(v___x_296_);
lean_dec(v_val_294_);
lean_dec(v_val_291_);
v___x_301_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_301_);
lean_dec_ref(v___x_301_);
return _res;
}
}
else
{
lean_object* v___x_302_; 
lean_dec(v___x_293_);
lean_dec(v_val_291_);
v___x_302_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__5);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_302_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_302_);
lean_dec_ref(v___x_302_);
return _res;
}
}
else
{
lean_object* v___x_303_; 
lean_dec(v___x_290_);
v___x_303_ = lean_obj_once(&l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8, &l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8_once, _init_l___private_Lean_DocString_Add_0__Lean_docCommentRange___closed__8);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_303_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_303_);
lean_dec_ref(v___x_303_);
return _res;
}
}
}
else
{
goto v___jp_277_;
}
}
}
else
{
goto v___jp_277_;
}
v___jp_277_:
{
lean_object* v___x_278_; 
v___x_278_ = lean_obj_once(&l_Lean_docStringRange___closed__2, &l_Lean_docStringRange___closed__2_once, _init_l_Lean_docStringRange___closed__2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_278_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_278_);
lean_dec_ref(v___x_278_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_docStringRange___boxed(lean_object* v_docComment_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l_Lean_docStringRange(v_docComment_304_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v_docComment_304_);
return v_res_305_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0(uint8_t v_suppressElabErrors_314_, uint8_t v___x_315_, lean_object* v_x_316_){
_start:
{
if (lean_obj_tag(v_x_316_) == 1)
{
lean_object* v_pre_317_; 
v_pre_317_ = lean_ctor_get(v_x_316_, 0);
switch(lean_obj_tag(v_pre_317_))
{
case 1:
{
lean_object* v_pre_318_; 
v_pre_318_ = lean_ctor_get(v_pre_317_, 0);
switch(lean_obj_tag(v_pre_318_))
{
case 0:
{
lean_object* v_str_319_; lean_object* v_str_320_; lean_object* v___x_321_; uint8_t v___x_322_; 
v_str_319_ = lean_ctor_get(v_x_316_, 1);
v_str_320_ = lean_ctor_get(v_pre_317_, 1);
v___x_321_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__0));
v___x_322_ = lean_string_dec_eq(v_str_320_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_323_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__1));
v___x_324_ = lean_string_dec_eq(v_str_320_, v___x_323_);
if (v___x_324_ == 0)
{
return v___x_324_;
}
else
{
lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__2));
v___x_326_ = lean_string_dec_eq(v_str_319_, v___x_325_);
if (v___x_326_ == 0)
{
return v___x_326_;
}
else
{
return v_suppressElabErrors_314_;
}
}
}
else
{
lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_327_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__3));
v___x_328_ = lean_string_dec_eq(v_str_319_, v___x_327_);
if (v___x_328_ == 0)
{
return v___x_328_;
}
else
{
return v_suppressElabErrors_314_;
}
}
}
case 1:
{
lean_object* v_pre_329_; 
v_pre_329_ = lean_ctor_get(v_pre_318_, 0);
if (lean_obj_tag(v_pre_329_) == 0)
{
lean_object* v_str_330_; lean_object* v_str_331_; lean_object* v_str_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v_str_330_ = lean_ctor_get(v_x_316_, 1);
v_str_331_ = lean_ctor_get(v_pre_317_, 1);
v_str_332_ = lean_ctor_get(v_pre_318_, 1);
v___x_333_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__4));
v___x_334_ = lean_string_dec_eq(v_str_332_, v___x_333_);
if (v___x_334_ == 0)
{
return v___x_334_;
}
else
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__5));
v___x_336_ = lean_string_dec_eq(v_str_331_, v___x_335_);
if (v___x_336_ == 0)
{
return v___x_336_;
}
else
{
lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_337_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__6));
v___x_338_ = lean_string_dec_eq(v_str_330_, v___x_337_);
if (v___x_338_ == 0)
{
return v___x_338_;
}
else
{
return v_suppressElabErrors_314_;
}
}
}
}
else
{
return v___x_315_;
}
}
default: 
{
return v___x_315_;
}
}
}
case 0:
{
lean_object* v_str_339_; lean_object* v___x_340_; uint8_t v___x_341_; 
v_str_339_ = lean_ctor_get(v_x_316_, 1);
v___x_340_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__7));
v___x_341_ = lean_string_dec_eq(v_str_339_, v___x_340_);
if (v___x_341_ == 0)
{
return v___x_341_;
}
else
{
return v_suppressElabErrors_314_;
}
}
default: 
{
return v___x_315_;
}
}
}
else
{
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___boxed(lean_object* v_suppressElabErrors_342_, lean_object* v___x_343_, lean_object* v_x_344_){
_start:
{
uint8_t v_suppressElabErrors_boxed_345_; uint8_t v___x_3171__boxed_346_; uint8_t v_res_347_; lean_object* v_r_348_; 
v_suppressElabErrors_boxed_345_ = lean_unbox(v_suppressElabErrors_342_);
v___x_3171__boxed_346_ = lean_unbox(v___x_343_);
v_res_347_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0(v_suppressElabErrors_boxed_345_, v___x_3171__boxed_346_, v_x_344_);
lean_dec(v_x_344_);
v_r_348_ = lean_box(v_res_347_);
return v_r_348_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0(lean_object* v___x_349_, lean_object* v___x_350_, lean_object* v_as_351_, size_t v_sz_352_, size_t v_i_353_, lean_object* v_b_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_a_359_; uint8_t v___x_364_; 
v___x_364_ = lean_usize_dec_lt(v_i_353_, v_sz_352_);
if (v___x_364_ == 0)
{
uint8_t v_tag_365_; 
lean_dec_ref(v___x_349_);
v_tag_365_ = 0;
struct lean_results_1 _res = {v_b_354_, v_tag_365_};
return _res;
}
else
{
lean_object* v_a_366_; lean_object* v_snd_367_; lean_object* v_fst_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_435_; 
v_a_366_ = lean_array_uget(v_as_351_, v_i_353_);
v_snd_367_ = lean_ctor_get(v_a_366_, 1);
v_fst_368_ = lean_ctor_get(v_a_366_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v_a_366_);
if (v_isSharedCheck_435_ == 0)
{
v___x_370_ = v_a_366_;
v_isShared_371_ = v_isSharedCheck_435_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_snd_367_);
lean_inc(v_fst_368_);
lean_dec(v_a_366_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_435_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v_snd_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_433_; 
v_snd_372_ = lean_ctor_get(v_snd_367_, 1);
v_isSharedCheck_433_ = !lean_is_exclusive(v_snd_367_);
if (v_isSharedCheck_433_ == 0)
{
lean_object* v_unused_434_; 
v_unused_434_ = lean_ctor_get(v_snd_367_, 0);
lean_dec(v_unused_434_);
v___x_374_ = v_snd_367_;
v_isShared_375_ = v_isSharedCheck_433_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_snd_372_);
lean_dec(v_snd_367_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_433_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
uint8_t v_suppressElabErrors_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___y_380_; lean_object* v___y_381_; 
v_suppressElabErrors_376_ = lean_ctor_get_uint8(v___y_355_, sizeof(void*)*3 + 2);
v___x_377_ = lean_box(0);
lean_inc_ref(v___x_349_);
v___x_378_ = l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage(v___x_349_, v_fst_368_, v_snd_372_);
if (v_suppressElabErrors_376_ == 0)
{
v___y_380_ = v___y_355_;
v___y_381_ = v___y_356_;
goto v___jp_379_;
}
else
{
lean_object* v_data_426_; lean_object* v___x_427_; uint8_t v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___f_431_; uint8_t v___x_432_; 
v_data_426_ = lean_ctor_get(v___x_378_, 4);
v___x_427_ = lean_unsigned_to_nat(0u);
v___x_428_ = lean_nat_dec_eq(v___x_350_, v___x_427_);
v___x_429_ = lean_box(v_suppressElabErrors_376_);
v___x_430_ = lean_box(v___x_428_);
v___f_431_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___boxed), 3, 2);
lean_closure_set(v___f_431_, 0, v___x_429_);
lean_closure_set(v___f_431_, 1, v___x_430_);
lean_inc(v_data_426_);
v___x_432_ = l_Lean_MessageData_hasTag(v___f_431_, v_data_426_);
if (v___x_432_ == 0)
{
lean_dec_ref(v___x_378_);
lean_del_object(v___x_374_);
lean_del_object(v___x_370_);
v_a_359_ = v___x_377_;
goto v___jp_358_;
}
else
{
v___y_380_ = v___y_355_;
v___y_381_ = v___y_356_;
goto v___jp_379_;
}
}
v___jp_379_:
{
lean_object* v_toCold_382_; lean_object* v_fileName_383_; lean_object* v_pos_384_; lean_object* v_endPos_385_; uint8_t v_keepFullRange_386_; uint8_t v_severity_387_; uint8_t v_isSilent_388_; lean_object* v_caption_389_; lean_object* v_data_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_425_; 
v_toCold_382_ = lean_ctor_get(v___y_380_, 0);
v_fileName_383_ = lean_ctor_get(v___x_378_, 0);
v_pos_384_ = lean_ctor_get(v___x_378_, 1);
v_endPos_385_ = lean_ctor_get(v___x_378_, 2);
v_keepFullRange_386_ = lean_ctor_get_uint8(v___x_378_, sizeof(void*)*5);
v_severity_387_ = lean_ctor_get_uint8(v___x_378_, sizeof(void*)*5 + 1);
v_isSilent_388_ = lean_ctor_get_uint8(v___x_378_, sizeof(void*)*5 + 2);
v_caption_389_ = lean_ctor_get(v___x_378_, 3);
v_data_390_ = lean_ctor_get(v___x_378_, 4);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_425_ == 0)
{
v___x_392_ = v___x_378_;
v_isShared_393_ = v_isSharedCheck_425_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_data_390_);
lean_inc(v_caption_389_);
lean_inc(v_endPos_385_);
lean_inc(v_pos_384_);
lean_inc(v_fileName_383_);
lean_dec(v___x_378_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_425_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v_currNamespace_394_; lean_object* v_openDecls_395_; lean_object* v___x_397_; 
v_currNamespace_394_ = lean_ctor_get(v_toCold_382_, 4);
v_openDecls_395_ = lean_ctor_get(v_toCold_382_, 5);
lean_inc(v_openDecls_395_);
lean_inc(v_currNamespace_394_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 1, v_openDecls_395_);
lean_ctor_set(v___x_374_, 0, v_currNamespace_394_);
v___x_397_ = v___x_374_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_currNamespace_394_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_openDecls_395_);
v___x_397_ = v_reuseFailAlloc_424_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
lean_object* v___x_399_; 
if (v_isShared_371_ == 0)
{
lean_ctor_set_tag(v___x_370_, 5);
lean_ctor_set(v___x_370_, 1, v_data_390_);
lean_ctor_set(v___x_370_, 0, v___x_397_);
v___x_399_ = v___x_370_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_397_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_data_390_);
v___x_399_ = v_reuseFailAlloc_423_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
lean_object* v___x_401_; 
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 4, v___x_399_);
v___x_401_ = v___x_392_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_fileName_383_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_pos_384_);
lean_ctor_set(v_reuseFailAlloc_422_, 2, v_endPos_385_);
lean_ctor_set(v_reuseFailAlloc_422_, 3, v_caption_389_);
lean_ctor_set(v_reuseFailAlloc_422_, 4, v___x_399_);
lean_ctor_set_uint8(v_reuseFailAlloc_422_, sizeof(void*)*5, v_keepFullRange_386_);
lean_ctor_set_uint8(v_reuseFailAlloc_422_, sizeof(void*)*5 + 1, v_severity_387_);
lean_ctor_set_uint8(v_reuseFailAlloc_422_, sizeof(void*)*5 + 2, v_isSilent_388_);
v___x_401_ = v_reuseFailAlloc_422_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
lean_object* v___x_402_; lean_object* v_env_403_; lean_object* v_nextMacroScope_404_; lean_object* v_ngen_405_; lean_object* v_auxDeclNGen_406_; lean_object* v_traceState_407_; lean_object* v_cache_408_; lean_object* v_recordedDeps_409_; lean_object* v_messages_410_; lean_object* v_infoState_411_; lean_object* v_snapshotTasks_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_421_; 
v___x_402_ = lean_st_ref_take(v___y_381_);
v_env_403_ = lean_ctor_get(v___x_402_, 0);
v_nextMacroScope_404_ = lean_ctor_get(v___x_402_, 1);
v_ngen_405_ = lean_ctor_get(v___x_402_, 2);
v_auxDeclNGen_406_ = lean_ctor_get(v___x_402_, 3);
v_traceState_407_ = lean_ctor_get(v___x_402_, 4);
v_cache_408_ = lean_ctor_get(v___x_402_, 5);
v_recordedDeps_409_ = lean_ctor_get(v___x_402_, 6);
v_messages_410_ = lean_ctor_get(v___x_402_, 7);
v_infoState_411_ = lean_ctor_get(v___x_402_, 8);
v_snapshotTasks_412_ = lean_ctor_get(v___x_402_, 9);
v_isSharedCheck_421_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_421_ == 0)
{
v___x_414_ = v___x_402_;
v_isShared_415_ = v_isSharedCheck_421_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_snapshotTasks_412_);
lean_inc(v_infoState_411_);
lean_inc(v_messages_410_);
lean_inc(v_recordedDeps_409_);
lean_inc(v_cache_408_);
lean_inc(v_traceState_407_);
lean_inc(v_auxDeclNGen_406_);
lean_inc(v_ngen_405_);
lean_inc(v_nextMacroScope_404_);
lean_inc(v_env_403_);
lean_dec(v___x_402_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_421_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_416_; lean_object* v___x_418_; 
v___x_416_ = l_Lean_MessageLog_add(v___x_401_, v_messages_410_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 7, v___x_416_);
v___x_418_ = v___x_414_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_env_403_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_nextMacroScope_404_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_ngen_405_);
lean_ctor_set(v_reuseFailAlloc_420_, 3, v_auxDeclNGen_406_);
lean_ctor_set(v_reuseFailAlloc_420_, 4, v_traceState_407_);
lean_ctor_set(v_reuseFailAlloc_420_, 5, v_cache_408_);
lean_ctor_set(v_reuseFailAlloc_420_, 6, v_recordedDeps_409_);
lean_ctor_set(v_reuseFailAlloc_420_, 7, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_420_, 8, v_infoState_411_);
lean_ctor_set(v_reuseFailAlloc_420_, 9, v_snapshotTasks_412_);
v___x_418_ = v_reuseFailAlloc_420_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
lean_object* v___x_419_; 
v___x_419_ = lean_st_ref_put(v___y_381_, v___x_418_);
v_a_359_ = v___x_377_;
goto v___jp_358_;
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
v___jp_358_:
{
size_t v___x_360_; size_t v___x_361_; 
v___x_360_ = ((size_t)1ULL);
v___x_361_ = lean_usize_add(v_i_353_, v___x_360_);
v_i_353_ = v___x_361_;
v_b_354_ = v_a_359_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___boxed(lean_object* v___x_436_, lean_object* v___x_437_, lean_object* v_as_438_, lean_object* v_sz_439_, lean_object* v_i_440_, lean_object* v_b_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
size_t v_sz_boxed_445_; size_t v_i_boxed_446_; lean_object* v_res_447_; 
v_sz_boxed_445_ = lean_unbox_usize(v_sz_439_);
lean_dec(v_sz_439_);
v_i_boxed_446_ = lean_unbox_usize(v_i_440_);
lean_dec(v_i_440_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0(v___x_436_, v___x_437_, v_as_438_, v_sz_boxed_445_, v_i_boxed_446_, v_b_441_, v___y_442_, v___y_443_);
v_res_447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_447_, 0, _res.v0);
}
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
lean_dec_ref(v_as_438_);
lean_dec(v___x_437_);
return v_res_447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_parseVersoDocStringAt(lean_object* v_openPos_448_, lean_object* v_startPos_449_, lean_object* v_endPos_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_toCold_454_; lean_object* v_fileMap_455_; lean_object* v_fileName_456_; lean_object* v_currNamespace_457_; lean_object* v_openDecls_458_; lean_object* v_source_459_; lean_object* v___y_461_; lean_object* v___x_489_; uint8_t v___x_490_; 
v_toCold_454_ = lean_ctor_get(v_a_451_, 0);
v_fileMap_455_ = lean_ctor_get(v_toCold_454_, 1);
v_fileName_456_ = lean_ctor_get(v_toCold_454_, 0);
v_currNamespace_457_ = lean_ctor_get(v_toCold_454_, 4);
v_openDecls_458_ = lean_ctor_get(v_toCold_454_, 5);
v_source_459_ = lean_ctor_get(v_fileMap_455_, 0);
v___x_489_ = lean_string_utf8_byte_size(v_source_459_);
v___x_490_ = lean_nat_dec_le(v_endPos_450_, v___x_489_);
if (v___x_490_ == 0)
{
lean_dec(v_endPos_450_);
v___y_461_ = v___x_489_;
goto v___jp_460_;
}
else
{
v___y_461_ = v_endPos_450_;
goto v___jp_460_;
}
v___jp_460_:
{
lean_object* v___x_462_; lean_object* v_env_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_462_ = lean_st_ref_get(v_a_452_);
v_env_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc_ref_n(v_env_463_, 2);
lean_dec(v___x_462_);
lean_inc(v___y_461_);
lean_inc_ref_n(v_fileMap_455_, 2);
lean_inc_ref(v_fileName_456_);
lean_inc_ref(v_source_459_);
v___x_464_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_464_, 0, v_source_459_);
lean_ctor_set(v___x_464_, 1, v_fileName_456_);
lean_ctor_set(v___x_464_, 2, v_fileMap_455_);
lean_ctor_set(v___x_464_, 3, v___y_461_);
v___x_465_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_451_);
lean_inc(v_openDecls_458_);
lean_inc(v_currNamespace_457_);
v___x_466_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_466_, 0, v_env_463_);
lean_ctor_set(v___x_466_, 1, v___x_465_);
lean_ctor_set(v___x_466_, 2, v_currNamespace_457_);
lean_ctor_set(v___x_466_, 3, v_openDecls_458_);
lean_inc(v_startPos_449_);
v___x_467_ = l_Lean_Doc_Parser_BlockCtxt_forDocString(v_fileMap_455_, v_openPos_448_, v_startPos_449_, v___y_461_);
v___x_468_ = l_Lean_Parser_mkParserState(v_source_459_);
v___x_469_ = l_Lean_Parser_ParserState_setPos(v___x_468_, v_startPos_449_);
v___x_470_ = lean_alloc_closure((void*)(l_Lean_Doc_Parser_documentFn), 3, 1);
lean_closure_set(v___x_470_, 0, v___x_467_);
v___x_471_ = l_Lean_Parser_getTokenTable(v_env_463_);
lean_dec_ref(v_env_463_);
lean_inc_ref(v___x_464_);
v___x_472_ = l_Lean_Parser_ParserFn_run(v___x_470_, v___x_464_, v___x_466_, v___x_471_, v___x_469_);
lean_inc_ref(v___x_472_);
v___x_473_ = l_Lean_Parser_ParserState_allErrors(v___x_472_);
v___x_474_ = lean_array_get_size(v___x_473_);
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_476_ = lean_nat_dec_eq(v___x_474_, v___x_475_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; size_t v_sz_478_; size_t v___x_479_; lean_object* v___y_480_; uint8_t v___y_481_; 
lean_dec_ref(v___x_472_);
v___x_477_ = lean_box(0);
v_sz_478_ = lean_array_size(v___x_473_);
v___x_479_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0(v___x_464_, v___x_474_, v___x_473_, v_sz_478_, v___x_479_, v___x_477_, v_a_451_, v_a_452_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
lean_dec_ref(v___x_473_);
if (v___y_481_ == 0)
{
lean_object* v___x_482_; uint8_t v_tag_483_; 
lean_dec(v___y_480_);
v___x_482_ = lean_box(0);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_483_};
return _res;
}
else
{
uint8_t v_tag_484_; 
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_480_, v_tag_484_};
return _res;
}
}
else
{
lean_object* v_stxStack_485_; lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v_tag_488_; 
lean_dec_ref(v___x_473_);
lean_dec_ref_known(v___x_464_, 4);
v_stxStack_485_ = lean_ctor_get(v___x_472_, 0);
lean_inc_ref(v_stxStack_485_);
lean_dec_ref(v___x_472_);
v___x_486_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_485_);
lean_dec_ref(v_stxStack_485_);
v___x_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
v_tag_488_ = 0;
struct lean_results_1 _res = {v___x_487_, v_tag_488_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_parseVersoDocStringAt___boxed(lean_object* v_openPos_491_, lean_object* v_startPos_492_, lean_object* v_endPos_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v_res_497_; 
{
struct lean_results_1 _res = l_Lean_parseVersoDocStringAt(v_openPos_491_, v_startPos_492_, v_endPos_493_, v_a_494_, v_a_495_);
v_res_497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_497_, 0, _res.v0);
}
lean_dec(v_a_495_);
lean_dec_ref(v_a_494_);
lean_dec(v_openPos_491_);
return v_res_497_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_498_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0);
v___x_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
return v___x_500_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1);
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
lean_ctor_set(v___x_503_, 2, v___x_502_);
lean_ctor_set(v___x_503_, 3, v___x_502_);
lean_ctor_set(v___x_503_, 4, v___x_501_);
lean_ctor_set(v___x_503_, 5, v___x_501_);
lean_ctor_set(v___x_503_, 6, v___x_501_);
lean_ctor_set(v___x_503_, 7, v___x_501_);
lean_ctor_set(v___x_503_, 8, v___x_501_);
lean_ctor_set(v___x_503_, 9, v___x_501_);
lean_ctor_set(v___x_503_, 10, v___x_501_);
return v___x_503_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_504_ = lean_unsigned_to_nat(32u);
v___x_505_ = lean_mk_empty_array_with_capacity(v___x_504_);
v___x_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
return v___x_506_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_507_ = ((size_t)5ULL);
v___x_508_ = lean_unsigned_to_nat(0u);
v___x_509_ = lean_unsigned_to_nat(32u);
v___x_510_ = lean_mk_empty_array_with_capacity(v___x_509_);
v___x_511_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__3);
v___x_512_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_512_, 0, v___x_511_);
lean_ctor_set(v___x_512_, 1, v___x_510_);
lean_ctor_set(v___x_512_, 2, v___x_508_);
lean_ctor_set(v___x_512_, 3, v___x_508_);
lean_ctor_set_usize(v___x_512_, 4, v___x_507_);
return v___x_512_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_513_ = lean_box(1);
v___x_514_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__4);
v___x_515_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__1);
v___x_516_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
lean_ctor_set(v___x_516_, 1, v___x_514_);
lean_ctor_set(v___x_516_, 2, v___x_513_);
return v___x_516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0(lean_object* v_msgData_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
lean_object* v___x_521_; lean_object* v_toCold_522_; lean_object* v_env_523_; lean_object* v_options_524_; uint8_t v___x_525_; lean_object* v_env_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v_tag_531_; 
v___x_521_ = lean_st_ref_get(v___y_519_);
v_toCold_522_ = lean_ctor_get(v___y_518_, 0);
v_env_523_ = lean_ctor_get(v___x_521_, 0);
lean_inc_ref(v_env_523_);
lean_dec(v___x_521_);
v_options_524_ = lean_ctor_get(v_toCold_522_, 2);
v___x_525_ = 0;
v_env_526_ = l_Lean_Environment_setRecordingDeps(v_env_523_, v___x_525_);
v___x_527_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__2);
v___x_528_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_524_);
v___x_529_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_529_, 0, v_env_526_);
lean_ctor_set(v___x_529_, 1, v___x_527_);
lean_ctor_set(v___x_529_, 2, v___x_528_);
lean_ctor_set(v___x_529_, 3, v_options_524_);
v___x_530_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
lean_ctor_set(v___x_530_, 1, v_msgData_517_);
v_tag_531_ = 0;
struct lean_results_1 _res = {v___x_530_, v_tag_531_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___boxed(lean_object* v_msgData_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0(v_msgData_532_, v___y_533_, v___y_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg(lean_object* v_msg_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v_ref_541_; lean_object* v___y_542_; uint8_t v___y_543_; lean_object* v___x_544_; uint8_t v_tag_545_; 
v_ref_541_ = lean_ctor_get(v___y_538_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0(v_msg_537_, v___y_538_, v___y_539_);
v___y_542_ = _res.v0;
v___y_543_ = _res.v1;
}
lean_inc(v_ref_541_);
v___x_544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_544_, 0, v_ref_541_);
lean_ctor_set(v___x_544_, 1, v___y_542_);
v_tag_545_ = 1;
struct lean_results_1 _res = {v___x_544_, v_tag_545_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg___boxed(lean_object* v_msg_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
lean_object* v_res_550_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg(v_msg_546_, v___y_547_, v___y_548_);
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
lean_dec(v___y_548_);
lean_dec_ref(v___y_547_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_parseVersoDocString(lean_object* v_docComment_551_, lean_object* v_a_552_, lean_object* v_a_553_){
_start:
{
lean_object* v_____x_556_; lean_object* v___y_557_; lean_object* v___y_558_; lean_object* v___y_565_; uint8_t v___y_566_; 
{
struct lean_results_1 _res = l_Lean_docStringRange(v_docComment_551_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v___y_567_; uint8_t v___y_568_; uint8_t v_tag_569_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg(v___y_565_, v_a_552_, v_a_553_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_569_};
return _res;
}
else
{
v_____x_556_ = v___y_565_;
v___y_557_ = v_a_552_;
v___y_558_ = v_a_553_;
goto v___jp_555_;
}
v___jp_555_:
{
lean_object* v_snd_559_; lean_object* v_fst_560_; lean_object* v_fst_561_; lean_object* v_snd_562_; lean_object* v___y_563_; uint8_t v___y_564_; 
v_snd_559_ = lean_ctor_get(v_____x_556_, 1);
lean_inc(v_snd_559_);
v_fst_560_ = lean_ctor_get(v_____x_556_, 0);
lean_inc(v_fst_560_);
lean_dec_ref(v_____x_556_);
v_fst_561_ = lean_ctor_get(v_snd_559_, 0);
lean_inc(v_fst_561_);
v_snd_562_ = lean_ctor_get(v_snd_559_, 1);
lean_inc(v_snd_562_);
lean_dec(v_snd_559_);
{
struct lean_results_1 _res = l_Lean_parseVersoDocStringAt(v_fst_560_, v_fst_561_, v_snd_562_, v___y_557_, v___y_558_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
lean_dec(v_fst_560_);
struct lean_results_1 _res = {v___y_563_, v___y_564_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_parseVersoDocString___boxed(lean_object* v_docComment_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
lean_object* v_res_574_; 
{
struct lean_results_1 _res = l_Lean_parseVersoDocString(v_docComment_570_, v_a_571_, v_a_572_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v_a_572_);
lean_dec_ref(v_a_571_);
lean_dec(v_docComment_570_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0(lean_object* v_00_u03b1_575_, lean_object* v_msg_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
return l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg(v_msg_576_, v___y_577_, v___y_578_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___boxed(lean_object* v_00_u03b1_582_, lean_object* v_msg_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0(v_00_u03b1_582_, v_msg_583_, v___y_584_, v___y_585_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
return v_res_587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_reportVersoParseFailure(lean_object* v_view_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v_____x_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_605_; uint8_t v___y_606_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Add_0__Lean_docCommentRange(v_view_588_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v___y_607_; uint8_t v___y_608_; uint8_t v_tag_609_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_parseVersoDocString_spec__0___redArg(v___y_605_, v_a_589_, v_a_590_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
v_tag_609_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_609_};
return _res;
}
else
{
v_____x_593_ = v___y_605_;
v___y_594_ = v_a_589_;
v___y_595_ = v_a_590_;
goto v___jp_592_;
}
v___jp_592_:
{
lean_object* v_snd_596_; lean_object* v_fst_597_; lean_object* v_fst_598_; lean_object* v_snd_599_; lean_object* v___x_600_; lean_object* v___y_601_; uint8_t v___y_602_; 
v_snd_596_ = lean_ctor_get(v_____x_593_, 1);
lean_inc(v_snd_596_);
v_fst_597_ = lean_ctor_get(v_____x_593_, 0);
lean_inc(v_fst_597_);
lean_dec_ref(v_____x_593_);
v_fst_598_ = lean_ctor_get(v_snd_596_, 0);
lean_inc(v_fst_598_);
v_snd_599_ = lean_ctor_get(v_snd_596_, 1);
lean_inc(v_snd_599_);
lean_dec(v_snd_596_);
v___x_600_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_parseVersoDocStringAt(v_fst_597_, v_fst_598_, v_snd_599_, v___y_594_, v___y_595_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
lean_dec(v_fst_597_);
if (v___y_602_ == 0)
{
uint8_t v_tag_603_; 
lean_dec(v___y_601_);
v_tag_603_ = 0;
struct lean_results_1 _res = {v___x_600_, v_tag_603_};
return _res;
}
else
{
uint8_t v_tag_604_; 
v_tag_604_ = 1;
struct lean_results_1 _res = {v___y_601_, v_tag_604_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_reportVersoParseFailure___boxed(lean_object* v_view_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l_Lean_reportVersoParseFailure(v_view_610_, v_a_611_, v_a_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v_a_612_);
lean_dec_ref(v_a_611_);
lean_dec_ref(v_view_610_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___lam__0(lean_object* v_fileMap_x3f_615_, lean_object* v_declName_616_, lean_object* v_binders_617_, lean_object* v___x_618_, uint8_t v___x_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
if (!lean_is_scalar(v_fileMap_x3f_615_))
{
lean_object* v_toCold_629_; lean_object* v_val_630_; lean_object* v_currRecDepth_631_; lean_object* v_ref_632_; uint16_t v_optionFlags_633_; uint8_t v_suppressElabErrors_634_; uint8_t v_checkDeprecated_635_; uint8_t v_isRecordingDeps_636_; lean_object* v_fileName_637_; lean_object* v_options_638_; lean_object* v_maxRecDepth_639_; lean_object* v_currNamespace_640_; lean_object* v_openDecls_641_; lean_object* v_initHeartbeats_642_; lean_object* v_maxHeartbeats_643_; lean_object* v_quotContext_644_; lean_object* v_currMacroScope_645_; lean_object* v_cancelTk_x3f_646_; lean_object* v_inheritedTraceOptions_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___y_650_; uint8_t v___y_651_; 
v_toCold_629_ = lean_ctor_get(v___y_624_, 0);
v_val_630_ = lean_ctor_get(v_fileMap_x3f_615_, 0);
v_currRecDepth_631_ = lean_ctor_get(v___y_624_, 1);
v_ref_632_ = lean_ctor_get(v___y_624_, 2);
v_optionFlags_633_ = lean_ctor_get_uint16(v___y_624_, sizeof(void*)*3);
v_suppressElabErrors_634_ = lean_ctor_get_uint8(v___y_624_, sizeof(void*)*3 + 2);
v_checkDeprecated_635_ = lean_ctor_get_uint8(v___y_624_, sizeof(void*)*3 + 3);
v_isRecordingDeps_636_ = lean_ctor_get_uint8(v___y_624_, sizeof(void*)*3 + 4);
v_fileName_637_ = lean_ctor_get(v_toCold_629_, 0);
v_options_638_ = lean_ctor_get(v_toCold_629_, 2);
v_maxRecDepth_639_ = lean_ctor_get(v_toCold_629_, 3);
v_currNamespace_640_ = lean_ctor_get(v_toCold_629_, 4);
v_openDecls_641_ = lean_ctor_get(v_toCold_629_, 5);
v_initHeartbeats_642_ = lean_ctor_get(v_toCold_629_, 6);
v_maxHeartbeats_643_ = lean_ctor_get(v_toCold_629_, 7);
v_quotContext_644_ = lean_ctor_get(v_toCold_629_, 8);
v_currMacroScope_645_ = lean_ctor_get(v_toCold_629_, 9);
v_cancelTk_x3f_646_ = lean_ctor_get(v_toCold_629_, 10);
v_inheritedTraceOptions_647_ = lean_ctor_get(v_toCold_629_, 11);
lean_inc_ref(v_inheritedTraceOptions_647_);
lean_inc(v_cancelTk_x3f_646_);
lean_inc(v_currMacroScope_645_);
lean_inc(v_quotContext_644_);
lean_inc(v_maxHeartbeats_643_);
lean_inc(v_initHeartbeats_642_);
lean_inc(v_openDecls_641_);
lean_inc(v_currNamespace_640_);
lean_inc(v_maxRecDepth_639_);
lean_inc_ref(v_options_638_);
lean_inc(v_val_630_);
lean_inc_ref(v_fileName_637_);
v___x_648_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_648_, 0, v_fileName_637_);
lean_ctor_set(v___x_648_, 1, v_val_630_);
lean_ctor_set(v___x_648_, 2, v_options_638_);
lean_ctor_set(v___x_648_, 3, v_maxRecDepth_639_);
lean_ctor_set(v___x_648_, 4, v_currNamespace_640_);
lean_ctor_set(v___x_648_, 5, v_openDecls_641_);
lean_ctor_set(v___x_648_, 6, v_initHeartbeats_642_);
lean_ctor_set(v___x_648_, 7, v_maxHeartbeats_643_);
lean_ctor_set(v___x_648_, 8, v_quotContext_644_);
lean_ctor_set(v___x_648_, 9, v_currMacroScope_645_);
lean_ctor_set(v___x_648_, 10, v_cancelTk_x3f_646_);
lean_ctor_set(v___x_648_, 11, v_inheritedTraceOptions_647_);
lean_inc(v_ref_632_);
lean_inc(v_currRecDepth_631_);
v___x_649_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_649_, 0, v___x_648_);
lean_ctor_set(v___x_649_, 1, v_currRecDepth_631_);
lean_ctor_set(v___x_649_, 2, v_ref_632_);
lean_ctor_set_uint16(v___x_649_, sizeof(void*)*3, v_optionFlags_633_);
lean_ctor_set_uint8(v___x_649_, sizeof(void*)*3 + 2, v_suppressElabErrors_634_);
lean_ctor_set_uint8(v___x_649_, sizeof(void*)*3 + 3, v_checkDeprecated_635_);
lean_ctor_set_uint8(v___x_649_, sizeof(void*)*3 + 4, v_isRecordingDeps_636_);
{
struct lean_results_1 _res = l_Lean_Doc_DocM_exec___redArg(v_declName_616_, v_binders_617_, v___x_618_, v___x_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___x_649_, v___y_625_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
lean_dec_ref_known(v___x_649_, 3);
struct lean_results_1 _res = {v___y_650_, v___y_651_};
return _res;
}
else
{
return l_Lean_Doc_DocM_exec___redArg(v_declName_616_, v_binders_617_, v___x_618_, v___x_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___lam__0___boxed(lean_object* v_fileMap_x3f_652_, lean_object* v_declName_653_, lean_object* v_binders_654_, lean_object* v___x_655_, lean_object* v___x_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
uint8_t v___x_8251__boxed_664_; lean_object* v_res_665_; 
v___x_8251__boxed_664_ = lean_unbox(v___x_656_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___lam__0(v_fileMap_x3f_652_, v_declName_653_, v_binders_654_, v___x_655_, v___x_8251__boxed_664_, v___y_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
lean_dec(v___y_660_);
lean_dec_ref(v___y_659_);
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec(v_fileMap_x3f_652_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__0(size_t v_sz_666_, size_t v_i_667_, lean_object* v_bs_668_){
_start:
{
uint8_t v___x_669_; 
v___x_669_ = lean_usize_dec_lt(v_i_667_, v_sz_666_);
if (v___x_669_ == 0)
{
return v_bs_668_;
}
else
{
lean_object* v_v_670_; lean_object* v___x_671_; lean_object* v_bs_x27_672_; size_t v___x_673_; size_t v___x_674_; lean_object* v___x_675_; 
v_v_670_ = lean_array_uget(v_bs_668_, v_i_667_);
v___x_671_ = lean_unsigned_to_nat(0u);
v_bs_x27_672_ = lean_array_uset(v_bs_668_, v_i_667_, v___x_671_);
v___x_673_ = ((size_t)1ULL);
v___x_674_ = lean_usize_add(v_i_667_, v___x_673_);
v___x_675_ = lean_array_uset(v_bs_x27_672_, v_i_667_, v_v_670_);
v_i_667_ = v___x_674_;
v_bs_668_ = v___x_675_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__0___boxed(lean_object* v_sz_677_, lean_object* v_i_678_, lean_object* v_bs_679_){
_start:
{
size_t v_sz_boxed_680_; size_t v_i_boxed_681_; lean_object* v_res_682_; 
v_sz_boxed_680_ = lean_unbox_usize(v_sz_677_);
lean_dec(v_sz_677_);
v_i_boxed_681_ = lean_unbox_usize(v_i_678_);
lean_dec(v_i_678_);
v_res_682_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__0(v_sz_boxed_680_, v_i_boxed_681_, v_bs_679_);
return v_res_682_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4(lean_object* v_opts_683_, lean_object* v_opt_684_){
_start:
{
lean_object* v_name_685_; lean_object* v_defValue_686_; lean_object* v_map_687_; lean_object* v___x_688_; 
v_name_685_ = lean_ctor_get(v_opt_684_, 0);
v_defValue_686_ = lean_ctor_get(v_opt_684_, 1);
v_map_687_ = lean_ctor_get(v_opts_683_, 0);
v___x_688_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_687_, v_name_685_);
if (!lean_is_scalar(v___x_688_))
{
lean_object* v_val_690_; 
v_val_690_ = lean_ctor_get(v___x_688_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v___x_688_, 1);
if (lean_obj_tag(v_val_690_) == 1)
{
uint8_t v_v_691_; 
v_v_691_ = lean_ctor_get_uint8(v_val_690_, 0);
lean_dec_ref_known(v_val_690_, 0);
return v_v_691_;
}
else
{
uint8_t v___x_692_; 
lean_dec(v_val_690_);
v___x_692_ = lean_unbox(v_defValue_686_);
return v___x_692_;
}
}
else
{
uint8_t v___x_689_; 
v___x_689_ = lean_unbox(v_defValue_686_);
return v___x_689_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4___boxed(lean_object* v_opts_693_, lean_object* v_opt_694_){
_start:
{
uint8_t v_res_695_; lean_object* v_r_696_; 
v_res_695_ = l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4(v_opts_693_, v_opt_694_);
lean_dec_ref(v_opt_694_);
lean_dec_ref(v_opts_693_);
v_r_696_ = lean_box(v_res_695_);
return v_r_696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3(lean_object* v_msgData_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
lean_object* v___x_703_; lean_object* v_env_704_; uint8_t v___x_705_; lean_object* v_env_706_; lean_object* v___x_707_; lean_object* v_toCold_708_; lean_object* v_mctx_709_; lean_object* v_lctx_710_; lean_object* v_options_711_; lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v_tag_714_; 
v___x_703_ = lean_st_ref_get(v___y_701_);
v_env_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc_ref(v_env_704_);
lean_dec(v___x_703_);
v___x_705_ = 0;
v_env_706_ = l_Lean_Environment_setRecordingDeps(v_env_704_, v___x_705_);
v___x_707_ = lean_st_ref_get(v___y_699_);
v_toCold_708_ = lean_ctor_get(v___y_700_, 0);
v_mctx_709_ = lean_ctor_get(v___x_707_, 0);
lean_inc_ref(v_mctx_709_);
lean_dec(v___x_707_);
v_lctx_710_ = lean_ctor_get(v___y_698_, 2);
v_options_711_ = lean_ctor_get(v_toCold_708_, 2);
lean_inc_ref(v_options_711_);
lean_inc_ref(v_lctx_710_);
v___x_712_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_712_, 0, v_env_706_);
lean_ctor_set(v___x_712_, 1, v_mctx_709_);
lean_ctor_set(v___x_712_, 2, v_lctx_710_);
lean_ctor_set(v___x_712_, 3, v_options_711_);
v___x_713_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v_msgData_697_);
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3___boxed(lean_object* v_msgData_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_res_721_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3(v_msgData_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_719_);
lean_dec_ref(v___y_718_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
return v_res_721_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___lam__0(uint8_t v_suppressElabErrors_722_, lean_object* v_x_723_){
_start:
{
if (lean_obj_tag(v_x_723_) == 1)
{
lean_object* v_pre_724_; 
v_pre_724_ = lean_ctor_get(v_x_723_, 0);
switch(lean_obj_tag(v_pre_724_))
{
case 1:
{
lean_object* v_pre_725_; 
v_pre_725_ = lean_ctor_get(v_pre_724_, 0);
switch(lean_obj_tag(v_pre_725_))
{
case 0:
{
lean_object* v_str_726_; lean_object* v_str_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v_str_726_ = lean_ctor_get(v_x_723_, 1);
v_str_727_ = lean_ctor_get(v_pre_724_, 1);
v___x_728_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__0));
v___x_729_ = lean_string_dec_eq(v_str_727_, v___x_728_);
if (v___x_729_ == 0)
{
lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_730_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__1));
v___x_731_ = lean_string_dec_eq(v_str_727_, v___x_730_);
if (v___x_731_ == 0)
{
return v___x_731_;
}
else
{
lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_732_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__2));
v___x_733_ = lean_string_dec_eq(v_str_726_, v___x_732_);
if (v___x_733_ == 0)
{
return v___x_733_;
}
else
{
return v_suppressElabErrors_722_;
}
}
}
else
{
lean_object* v___x_734_; uint8_t v___x_735_; 
v___x_734_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__3));
v___x_735_ = lean_string_dec_eq(v_str_726_, v___x_734_);
if (v___x_735_ == 0)
{
return v___x_735_;
}
else
{
return v_suppressElabErrors_722_;
}
}
}
case 1:
{
lean_object* v_pre_736_; 
v_pre_736_ = lean_ctor_get(v_pre_725_, 0);
if (lean_obj_tag(v_pre_736_) == 0)
{
lean_object* v_str_737_; lean_object* v_str_738_; lean_object* v_str_739_; lean_object* v___x_740_; uint8_t v___x_741_; 
v_str_737_ = lean_ctor_get(v_x_723_, 1);
v_str_738_ = lean_ctor_get(v_pre_724_, 1);
v_str_739_ = lean_ctor_get(v_pre_725_, 1);
v___x_740_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__4));
v___x_741_ = lean_string_dec_eq(v_str_739_, v___x_740_);
if (v___x_741_ == 0)
{
return v___x_741_;
}
else
{
lean_object* v___x_742_; uint8_t v___x_743_; 
v___x_742_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__5));
v___x_743_ = lean_string_dec_eq(v_str_738_, v___x_742_);
if (v___x_743_ == 0)
{
return v___x_743_;
}
else
{
lean_object* v___x_744_; uint8_t v___x_745_; 
v___x_744_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__6));
v___x_745_ = lean_string_dec_eq(v_str_737_, v___x_744_);
if (v___x_745_ == 0)
{
return v___x_745_;
}
else
{
return v_suppressElabErrors_722_;
}
}
}
}
else
{
uint8_t v___x_746_; 
v___x_746_ = 0;
return v___x_746_;
}
}
default: 
{
uint8_t v___x_747_; 
v___x_747_ = 0;
return v___x_747_;
}
}
}
case 0:
{
lean_object* v_str_748_; lean_object* v___x_749_; uint8_t v___x_750_; 
v_str_748_ = lean_ctor_get(v_x_723_, 1);
v___x_749_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_parseVersoDocStringAt_spec__0___lam__0___closed__7));
v___x_750_ = lean_string_dec_eq(v_str_748_, v___x_749_);
if (v___x_750_ == 0)
{
return v___x_750_;
}
else
{
return v_suppressElabErrors_722_;
}
}
default: 
{
uint8_t v___x_751_; 
v___x_751_ = 0;
return v___x_751_;
}
}
}
else
{
uint8_t v___x_752_; 
v___x_752_ = 0;
return v___x_752_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_753_, lean_object* v_x_754_){
_start:
{
uint8_t v_suppressElabErrors_boxed_755_; uint8_t v_res_756_; lean_object* v_r_757_; 
v_suppressElabErrors_boxed_755_ = lean_unbox(v_suppressElabErrors_753_);
v_res_756_ = l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___lam__0(v_suppressElabErrors_boxed_755_, v_x_754_);
lean_dec(v_x_754_);
v_r_757_ = lean_box(v_res_756_);
return v_r_757_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(lean_object* v_ref_758_, lean_object* v_msgData_759_, uint8_t v_severity_760_, uint8_t v_isSilent_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v___y_768_; uint8_t v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; uint8_t v___y_773_; lean_object* v___y_774_; lean_object* v_toCold_775_; lean_object* v___y_776_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; uint8_t v___y_808_; uint8_t v___y_809_; uint8_t v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; uint8_t v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; uint8_t v___y_830_; uint8_t v___y_831_; lean_object* v___y_832_; uint8_t v___y_836_; uint8_t v___y_837_; uint8_t v___x_847_; uint8_t v___y_849_; uint8_t v___x_855_; 
v___x_847_ = 2;
v___x_855_ = l_Lean_instBEqMessageSeverity_beq(v_severity_760_, v___x_847_);
if (v___x_855_ == 0)
{
v___y_849_ = v___x_855_;
goto v___jp_848_;
}
else
{
uint8_t v___x_856_; 
lean_inc_ref(v_msgData_759_);
v___x_856_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_759_);
if (v___x_856_ == 0)
{
v___y_849_ = v___x_856_;
goto v___jp_848_;
}
else
{
lean_object* v___x_857_; uint8_t v_tag_858_; 
lean_dec_ref(v_msgData_759_);
v___x_857_ = lean_box(0);
v_tag_858_ = 0;
struct lean_results_1 _res = {v___x_857_, v_tag_858_};
return _res;
}
}
v___jp_767_:
{
lean_object* v_currNamespace_777_; lean_object* v_openDecls_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v_env_783_; lean_object* v_nextMacroScope_784_; lean_object* v_ngen_785_; lean_object* v_auxDeclNGen_786_; lean_object* v_traceState_787_; lean_object* v_cache_788_; lean_object* v_recordedDeps_789_; lean_object* v_messages_790_; lean_object* v_infoState_791_; lean_object* v_snapshotTasks_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_803_; 
v_currNamespace_777_ = lean_ctor_get(v_toCold_775_, 4);
v_openDecls_778_ = lean_ctor_get(v_toCold_775_, 5);
lean_inc(v_openDecls_778_);
lean_inc(v_currNamespace_777_);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v_currNamespace_777_);
lean_ctor_set(v___x_779_, 1, v_openDecls_778_);
v___x_780_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
lean_ctor_set(v___x_780_, 1, v___y_768_);
lean_inc_ref(v___y_774_);
lean_inc_ref(v___y_771_);
v___x_781_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_781_, 0, v___y_771_);
lean_ctor_set(v___x_781_, 1, v___y_772_);
lean_ctor_set(v___x_781_, 2, v___y_770_);
lean_ctor_set(v___x_781_, 3, v___y_774_);
lean_ctor_set(v___x_781_, 4, v___x_780_);
lean_ctor_set_uint8(v___x_781_, sizeof(void*)*5, v___y_773_);
lean_ctor_set_uint8(v___x_781_, sizeof(void*)*5 + 1, v___y_769_);
lean_ctor_set_uint8(v___x_781_, sizeof(void*)*5 + 2, v_isSilent_761_);
v___x_782_ = lean_st_ref_take(v___y_776_);
v_env_783_ = lean_ctor_get(v___x_782_, 0);
v_nextMacroScope_784_ = lean_ctor_get(v___x_782_, 1);
v_ngen_785_ = lean_ctor_get(v___x_782_, 2);
v_auxDeclNGen_786_ = lean_ctor_get(v___x_782_, 3);
v_traceState_787_ = lean_ctor_get(v___x_782_, 4);
v_cache_788_ = lean_ctor_get(v___x_782_, 5);
v_recordedDeps_789_ = lean_ctor_get(v___x_782_, 6);
v_messages_790_ = lean_ctor_get(v___x_782_, 7);
v_infoState_791_ = lean_ctor_get(v___x_782_, 8);
v_snapshotTasks_792_ = lean_ctor_get(v___x_782_, 9);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_782_);
if (v_isSharedCheck_803_ == 0)
{
v___x_794_ = v___x_782_;
v_isShared_795_ = v_isSharedCheck_803_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_snapshotTasks_792_);
lean_inc(v_infoState_791_);
lean_inc(v_messages_790_);
lean_inc(v_recordedDeps_789_);
lean_inc(v_cache_788_);
lean_inc(v_traceState_787_);
lean_inc(v_auxDeclNGen_786_);
lean_inc(v_ngen_785_);
lean_inc(v_nextMacroScope_784_);
lean_inc(v_env_783_);
lean_dec(v___x_782_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_803_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_796_ = lean_box(0);
v___x_797_ = l_Lean_MessageLog_add(v___x_781_, v_messages_790_);
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 7, v___x_797_);
v___x_799_ = v___x_794_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_env_783_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v_nextMacroScope_784_);
lean_ctor_set(v_reuseFailAlloc_802_, 2, v_ngen_785_);
lean_ctor_set(v_reuseFailAlloc_802_, 3, v_auxDeclNGen_786_);
lean_ctor_set(v_reuseFailAlloc_802_, 4, v_traceState_787_);
lean_ctor_set(v_reuseFailAlloc_802_, 5, v_cache_788_);
lean_ctor_set(v_reuseFailAlloc_802_, 6, v_recordedDeps_789_);
lean_ctor_set(v_reuseFailAlloc_802_, 7, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_802_, 8, v_infoState_791_);
lean_ctor_set(v_reuseFailAlloc_802_, 9, v_snapshotTasks_792_);
v___x_799_ = v_reuseFailAlloc_802_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
lean_object* v___x_800_; uint8_t v_tag_801_; 
v___x_800_ = lean_st_ref_put(v___y_776_, v___x_799_);
v_tag_801_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_801_};
return _res;
}
}
}
v___jp_804_:
{
lean_object* v_fileName_813_; lean_object* v_fileMap_814_; lean_object* v___x_815_; lean_object* v___y_816_; uint8_t v___y_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v_fileName_813_ = lean_ctor_get(v___y_811_, 0);
v_fileMap_814_ = lean_ctor_get(v___y_811_, 1);
v___x_815_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_759_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3(v___x_815_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_814_, 2);
v___x_818_ = l_Lean_FileMap_toPosition(v_fileMap_814_, v___y_807_);
lean_dec(v___y_807_);
v___x_819_ = l_Lean_FileMap_toPosition(v_fileMap_814_, v___y_812_);
lean_dec(v___y_812_);
v___x_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_820_, 0, v___x_819_);
v___x_821_ = ((lean_object*)(l___private_Lean_DocString_Add_0__Lean_mkVersoParseMessage___closed__0));
if (v___y_809_ == 0)
{
lean_dec_ref(v___y_805_);
v___y_768_ = v___y_816_;
v___y_769_ = v___y_808_;
v___y_770_ = v___x_820_;
v___y_771_ = v_fileName_813_;
v___y_772_ = v___x_818_;
v___y_773_ = v___y_810_;
v___y_774_ = v___x_821_;
v_toCold_775_ = v___y_806_;
v___y_776_ = v___y_765_;
goto v___jp_767_;
}
else
{
uint8_t v___x_822_; 
lean_inc(v___y_816_);
v___x_822_ = l_Lean_MessageData_hasTag(v___y_805_, v___y_816_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; uint8_t v_tag_824_; 
lean_dec_ref_known(v___x_820_, 1);
lean_dec_ref(v___x_818_);
lean_dec(v___y_816_);
v___x_823_ = lean_box(0);
v_tag_824_ = 0;
struct lean_results_1 _res = {v___x_823_, v_tag_824_};
return _res;
}
else
{
v___y_768_ = v___y_816_;
v___y_769_ = v___y_808_;
v___y_770_ = v___x_820_;
v___y_771_ = v_fileName_813_;
v___y_772_ = v___x_818_;
v___y_773_ = v___y_810_;
v___y_774_ = v___x_821_;
v_toCold_775_ = v___y_806_;
v___y_776_ = v___y_765_;
goto v___jp_767_;
}
}
}
v___jp_825_:
{
lean_object* v___x_833_; 
v___x_833_ = l_Lean_Syntax_getTailPos_x3f(v___y_829_, v___y_831_);
lean_dec(v___y_829_);
if (!lean_is_scalar(v___x_833_))
{
lean_object* v_val_834_; 
v_val_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_val_834_);
lean_dec_ref_known(v___x_833_, 1);
v___y_805_ = v___y_827_;
v___y_806_ = v___y_828_;
v___y_807_ = v___y_832_;
v___y_808_ = v___y_830_;
v___y_809_ = v___y_826_;
v___y_810_ = v___y_831_;
v___y_811_ = v___y_828_;
v___y_812_ = v_val_834_;
goto v___jp_804_;
}
else
{
lean_inc(v___y_832_);
v___y_805_ = v___y_827_;
v___y_806_ = v___y_828_;
v___y_807_ = v___y_832_;
v___y_808_ = v___y_830_;
v___y_809_ = v___y_826_;
v___y_810_ = v___y_831_;
v___y_811_ = v___y_828_;
v___y_812_ = v___y_832_;
goto v___jp_804_;
}
}
v___jp_835_:
{
lean_object* v_toCold_838_; lean_object* v_ref_839_; uint8_t v_suppressElabErrors_840_; lean_object* v___x_841_; lean_object* v___f_842_; lean_object* v_ref_843_; lean_object* v___x_844_; 
v_toCold_838_ = lean_ctor_get(v___y_764_, 0);
v_ref_839_ = lean_ctor_get(v___y_764_, 2);
v_suppressElabErrors_840_ = lean_ctor_get_uint8(v___y_764_, sizeof(void*)*3 + 2);
v___x_841_ = lean_box(v_suppressElabErrors_840_);
v___f_842_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_842_, 0, v___x_841_);
v_ref_843_ = l_Lean_replaceRef(v_ref_758_, v_ref_839_);
v___x_844_ = l_Lean_Syntax_getPos_x3f(v_ref_843_, v___y_836_);
if (!lean_is_scalar(v___x_844_))
{
lean_object* v_val_846_; 
v_val_846_ = lean_ctor_get(v___x_844_, 0);
lean_inc(v_val_846_);
lean_dec_ref_known(v___x_844_, 1);
v___y_826_ = v_suppressElabErrors_840_;
v___y_827_ = v___f_842_;
v___y_828_ = v_toCold_838_;
v___y_829_ = v_ref_843_;
v___y_830_ = v___y_837_;
v___y_831_ = v___y_836_;
v___y_832_ = v_val_846_;
goto v___jp_825_;
}
else
{
lean_object* v___x_845_; 
v___x_845_ = lean_unsigned_to_nat(0u);
v___y_826_ = v_suppressElabErrors_840_;
v___y_827_ = v___f_842_;
v___y_828_ = v_toCold_838_;
v___y_829_ = v_ref_843_;
v___y_830_ = v___y_837_;
v___y_831_ = v___y_836_;
v___y_832_ = v___x_845_;
goto v___jp_825_;
}
}
v___jp_848_:
{
uint8_t v___x_850_; uint8_t v___x_851_; 
v___x_850_ = 1;
v___x_851_ = l_Lean_instBEqMessageSeverity_beq(v_severity_760_, v___x_850_);
if (v___x_851_ == 0)
{
v___y_836_ = v___y_849_;
v___y_837_ = v_severity_760_;
goto v___jp_835_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_852_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_764_);
v___x_853_ = l_Lean_warningAsError;
v___x_854_ = l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4(v___x_852_, v___x_853_);
lean_dec_ref(v___x_852_);
if (v___x_854_ == 0)
{
v___y_836_ = v___y_849_;
v___y_837_ = v_severity_760_;
goto v___jp_835_;
}
else
{
v___y_836_ = v___y_849_;
v___y_837_ = v___x_847_;
goto v___jp_835_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg___boxed(lean_object* v_ref_859_, lean_object* v_msgData_860_, lean_object* v_severity_861_, lean_object* v_isSilent_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_){
_start:
{
uint8_t v_severity_boxed_868_; uint8_t v_isSilent_boxed_869_; lean_object* v_res_870_; 
v_severity_boxed_868_ = lean_unbox(v_severity_861_);
v_isSilent_boxed_869_ = lean_unbox(v_isSilent_862_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(v_ref_859_, v_msgData_860_, v_severity_boxed_868_, v_isSilent_boxed_869_, v___y_863_, v___y_864_, v___y_865_, v___y_866_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v_ref_859_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__3(lean_object* v_as_871_, size_t v_sz_872_, size_t v_i_873_, lean_object* v_b_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
uint8_t v___x_882_; 
v___x_882_ = lean_usize_dec_lt(v_i_873_, v_sz_872_);
if (v___x_882_ == 0)
{
uint8_t v_tag_883_; 
v_tag_883_ = 0;
struct lean_results_1 _res = {v_b_874_, v_tag_883_};
return _res;
}
else
{
lean_object* v_ref_884_; lean_object* v_a_885_; uint8_t v_severity_886_; uint8_t v_isSilent_887_; lean_object* v_data_888_; lean_object* v___x_889_; lean_object* v___y_890_; uint8_t v___y_891_; 
v_ref_884_ = lean_ctor_get(v___y_879_, 2);
v_a_885_ = lean_array_uget_borrowed(v_as_871_, v_i_873_);
v_severity_886_ = lean_ctor_get_uint8(v_a_885_, sizeof(void*)*5 + 1);
v_isSilent_887_ = lean_ctor_get_uint8(v_a_885_, sizeof(void*)*5 + 2);
v_data_888_ = lean_ctor_get(v_a_885_, 4);
v___x_889_ = lean_box(0);
lean_inc(v_data_888_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(v_ref_884_, v_data_888_, v_severity_886_, v_isSilent_887_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
size_t v___x_892_; size_t v___x_893_; 
lean_dec(v___y_890_);
v___x_892_ = ((size_t)1ULL);
v___x_893_ = lean_usize_add(v_i_873_, v___x_892_);
v_i_873_ = v___x_893_;
v_b_874_ = v___x_889_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_890_, v___y_891_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__3___boxed(lean_object* v_as_896_, lean_object* v_sz_897_, lean_object* v_i_898_, lean_object* v_b_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
size_t v_sz_boxed_907_; size_t v_i_boxed_908_; lean_object* v_res_909_; 
v_sz_boxed_907_ = lean_unbox_usize(v_sz_897_);
lean_dec(v_sz_897_);
v_i_boxed_908_ = lean_unbox_usize(v_i_898_);
lean_dec(v_i_898_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__3(v_as_896_, v_sz_boxed_907_, v_i_boxed_908_, v_b_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_);
v_res_909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_909_, 0, _res.v0);
}
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
lean_dec_ref(v_as_896_);
return v_res_909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(uint8_t v_flag_910_, lean_object* v___y_911_){
_start:
{
lean_object* v___x_913_; lean_object* v_infoState_914_; lean_object* v_env_915_; lean_object* v_nextMacroScope_916_; lean_object* v_ngen_917_; lean_object* v_auxDeclNGen_918_; lean_object* v_traceState_919_; lean_object* v_cache_920_; lean_object* v_recordedDeps_921_; lean_object* v_messages_922_; lean_object* v_snapshotTasks_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_943_; 
v___x_913_ = lean_st_ref_take(v___y_911_);
v_infoState_914_ = lean_ctor_get(v___x_913_, 8);
v_env_915_ = lean_ctor_get(v___x_913_, 0);
v_nextMacroScope_916_ = lean_ctor_get(v___x_913_, 1);
v_ngen_917_ = lean_ctor_get(v___x_913_, 2);
v_auxDeclNGen_918_ = lean_ctor_get(v___x_913_, 3);
v_traceState_919_ = lean_ctor_get(v___x_913_, 4);
v_cache_920_ = lean_ctor_get(v___x_913_, 5);
v_recordedDeps_921_ = lean_ctor_get(v___x_913_, 6);
v_messages_922_ = lean_ctor_get(v___x_913_, 7);
v_snapshotTasks_923_ = lean_ctor_get(v___x_913_, 9);
v_isSharedCheck_943_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_943_ == 0)
{
v___x_925_ = v___x_913_;
v_isShared_926_ = v_isSharedCheck_943_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_snapshotTasks_923_);
lean_inc(v_infoState_914_);
lean_inc(v_messages_922_);
lean_inc(v_recordedDeps_921_);
lean_inc(v_cache_920_);
lean_inc(v_traceState_919_);
lean_inc(v_auxDeclNGen_918_);
lean_inc(v_ngen_917_);
lean_inc(v_nextMacroScope_916_);
lean_inc(v_env_915_);
lean_dec(v___x_913_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_943_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v_assignment_927_; lean_object* v_lazyAssignment_928_; lean_object* v_trees_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_942_; 
v_assignment_927_ = lean_ctor_get(v_infoState_914_, 0);
v_lazyAssignment_928_ = lean_ctor_get(v_infoState_914_, 1);
v_trees_929_ = lean_ctor_get(v_infoState_914_, 2);
v_isSharedCheck_942_ = !lean_is_exclusive(v_infoState_914_);
if (v_isSharedCheck_942_ == 0)
{
v___x_931_ = v_infoState_914_;
v_isShared_932_ = v_isSharedCheck_942_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_trees_929_);
lean_inc(v_lazyAssignment_928_);
lean_inc(v_assignment_927_);
lean_dec(v_infoState_914_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_942_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_933_ = lean_box(0);
if (v_isShared_932_ == 0)
{
v___x_935_ = v___x_931_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_assignment_927_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_lazyAssignment_928_);
lean_ctor_set(v_reuseFailAlloc_941_, 2, v_trees_929_);
v___x_935_ = v_reuseFailAlloc_941_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_937_; 
lean_ctor_set_uint8(v___x_935_, sizeof(void*)*3, v_flag_910_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 8, v___x_935_);
v___x_937_ = v___x_925_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_env_915_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v_nextMacroScope_916_);
lean_ctor_set(v_reuseFailAlloc_940_, 2, v_ngen_917_);
lean_ctor_set(v_reuseFailAlloc_940_, 3, v_auxDeclNGen_918_);
lean_ctor_set(v_reuseFailAlloc_940_, 4, v_traceState_919_);
lean_ctor_set(v_reuseFailAlloc_940_, 5, v_cache_920_);
lean_ctor_set(v_reuseFailAlloc_940_, 6, v_recordedDeps_921_);
lean_ctor_set(v_reuseFailAlloc_940_, 7, v_messages_922_);
lean_ctor_set(v_reuseFailAlloc_940_, 8, v___x_935_);
lean_ctor_set(v_reuseFailAlloc_940_, 9, v_snapshotTasks_923_);
v___x_937_ = v_reuseFailAlloc_940_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
lean_object* v___x_938_; uint8_t v_tag_939_; 
v___x_938_ = lean_st_ref_put(v___y_911_, v___x_937_);
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_933_, v_tag_939_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg___boxed(lean_object* v_flag_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
uint8_t v_flag_boxed_947_; lean_object* v_res_948_; 
v_flag_boxed_947_ = lean_unbox(v_flag_944_);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(v_flag_boxed_947_, v___y_945_);
v_res_948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_948_, 0, _res.v0);
}
lean_dec(v___y_945_);
return v_res_948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg(uint8_t v_flag_949_, lean_object* v_x_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v___x_958_; lean_object* v_infoState_959_; uint8_t v_enabled_960_; lean_object* v_a_962_; lean_object* v___y_966_; uint8_t v___y_967_; lean_object* v___x_968_; 
v___x_958_ = lean_st_ref_get(v___y_956_);
v_infoState_959_ = lean_ctor_get(v___x_958_, 8);
lean_inc_ref(v_infoState_959_);
lean_dec(v___x_958_);
v_enabled_960_ = lean_ctor_get_uint8(v_infoState_959_, sizeof(void*)*3);
lean_dec_ref(v_infoState_959_);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(v_flag_949_, v___y_956_);
v___y_966_ = _res.v0;
v___y_967_ = _res.v1;
}
lean_dec(v___y_966_);
lean_inc(v___y_956_);
lean_inc_ref(v___y_955_);
lean_inc(v___y_954_);
lean_inc_ref(v___y_953_);
lean_inc(v___y_952_);
lean_inc_ref(v___y_951_);
v___x_968_ = lean_apply_7(v_x_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, lean_box(0));
if (lean_ptr_tag(v___x_968_) == 0)
{
lean_object* v_a_969_; lean_object* v___y_970_; uint8_t v___y_971_; uint8_t v_tag_972_; 
v_a_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_a_969_);
lean_dec_ref_known(v___x_968_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(v_enabled_960_, v___y_956_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
lean_dec(v___y_970_);
v_tag_972_ = 0;
struct lean_results_1 _res = {v_a_969_, v_tag_972_};
return _res;
}
else
{
lean_object* v_a_973_; 
v_a_973_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_a_973_);
lean_dec_ref_known(v___x_968_, 1);
v_a_962_ = v_a_973_;
goto v___jp_961_;
}
v___jp_961_:
{
lean_object* v___y_963_; uint8_t v___y_964_; uint8_t v_tag_965_; 
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(v_enabled_960_, v___y_956_);
v___y_963_ = _res.v0;
v___y_964_ = _res.v1;
}
lean_dec(v___y_963_);
v_tag_965_ = 1;
struct lean_results_1 _res = {v_a_962_, v_tag_965_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg___boxed(lean_object* v_flag_974_, lean_object* v_x_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
uint8_t v_flag_boxed_983_; lean_object* v_res_984_; 
v_flag_boxed_983_ = lean_unbox(v_flag_974_);
{
struct lean_results_1 _res = l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg(v_flag_boxed_983_, v_x_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v_res_984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_984_, 0, _res.v0);
}
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
return v_res_984_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Add_0__Lean_execVersoBlocks(lean_object* v_declName_985_, lean_object* v_binders_986_, lean_object* v_blocks_987_, lean_object* v_fileMap_x3f_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_){
_start:
{
lean_object* v___y_996_; uint8_t v___y_997_; 
{
struct lean_results_1 _res = l_Lean_Core_getAndEmptyMessageLog___redArg(v_a_994_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
if (v___y_997_ == 0)
{
lean_object* v_a_999_; size_t v_sz_1004_; size_t v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; lean_object* v___x_1009_; lean_object* v___y_1010_; uint8_t v___x_1011_; lean_object* v___y_1012_; uint8_t v___y_1013_; 
v_sz_1004_ = lean_array_size(v_blocks_987_);
v___x_1005_ = ((size_t)0ULL);
v___x_1006_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__0(v_sz_1004_, v___x_1005_, v_blocks_987_);
v___x_1007_ = lean_alloc_closure((void*)(l_Lean_Doc_elabBlocks___boxed), 11, 1);
lean_closure_set(v___x_1007_, 0, v___x_1006_);
v___x_1008_ = 1;
v___x_1009_ = lean_box(v___x_1008_);
v___y_1010_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___lam__0___boxed), 12, 5);
lean_closure_set(v___y_1010_, 0, v_fileMap_x3f_988_);
lean_closure_set(v___y_1010_, 1, v_declName_985_);
lean_closure_set(v___y_1010_, 2, v_binders_986_);
lean_closure_set(v___y_1010_, 3, v___x_1007_);
lean_closure_set(v___y_1010_, 4, v___x_1009_);
v___x_1011_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg(v___x_1011_, v___y_1010_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
if (v___y_1013_ == 0)
{
lean_object* v___y_1014_; uint8_t v___y_1015_; 
{
struct lean_results_1 _res = l_Lean_Core_getAndEmptyMessageLog___redArg(v_a_994_);
v___y_1014_ = _res.v0;
v___y_1015_ = _res.v1;
}
if (v___y_1015_ == 0)
{
lean_object* v___y_1016_; uint8_t v___y_1017_; 
{
struct lean_results_1 _res = l_Lean_Core_setMessageLog___redArg(v___y_996_, v_a_994_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
if (v___y_1017_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; size_t v_sz_1020_; lean_object* v___y_1021_; uint8_t v___y_1022_; 
lean_dec(v___y_1016_);
v___x_1018_ = l_Lean_MessageLog_toArray(v___y_1014_);
lean_dec(v___y_1014_);
v___x_1019_ = lean_box(0);
v_sz_1020_ = lean_array_size(v___x_1018_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__3(v___x_1018_, v_sz_1020_, v___x_1005_, v___x_1019_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
v___y_1021_ = _res.v0;
v___y_1022_ = _res.v1;
}
lean_dec_ref(v___x_1018_);
if (v___y_1022_ == 0)
{
lean_object* v_fst_1023_; lean_object* v_snd_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1041_; 
lean_dec(v___y_1021_);
v_fst_1023_ = lean_ctor_get(v___y_1012_, 0);
v_snd_1024_ = lean_ctor_get(v___y_1012_, 1);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___y_1012_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1026_ = v___y_1012_;
v_isShared_1027_ = v_isSharedCheck_1041_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_snd_1024_);
lean_inc(v_fst_1023_);
lean_dec(v___y_1012_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1041_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v_fst_1028_; lean_object* v_snd_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1040_; 
v_fst_1028_ = lean_ctor_get(v_fst_1023_, 0);
v_snd_1029_ = lean_ctor_get(v_fst_1023_, 1);
v_isSharedCheck_1040_ = !lean_is_exclusive(v_fst_1023_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1031_ = v_fst_1023_;
v_isShared_1032_ = v_isSharedCheck_1040_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_snd_1029_);
lean_inc(v_fst_1028_);
lean_dec(v_fst_1023_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1040_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1034_; 
if (v_isShared_1032_ == 0)
{
v___x_1034_ = v___x_1031_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_fst_1028_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_snd_1029_);
v___x_1034_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
lean_object* v___x_1036_; 
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 0, v___x_1034_);
v___x_1036_ = v___x_1026_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_snd_1024_);
v___x_1036_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
uint8_t v_tag_1037_; 
v_tag_1037_ = 0;
struct lean_results_1 _res = {v___x_1036_, v_tag_1037_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1042_; 
lean_dec(v___y_1012_);
v_tag_1042_ = 1;
struct lean_results_1 _res = {v___y_1021_, v_tag_1042_};
return _res;
}
}
else
{
uint8_t v_tag_1043_; 
lean_dec(v___y_1014_);
lean_dec(v___y_1012_);
v_tag_1043_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1043_};
return _res;
}
}
else
{
lean_dec(v___y_1012_);
v_a_999_ = v___y_1014_;
goto v___jp_998_;
}
}
else
{
v_a_999_ = v___y_1012_;
goto v___jp_998_;
}
v___jp_998_:
{
lean_object* v___y_1000_; uint8_t v___y_1001_; 
{
struct lean_results_1 _res = l_Lean_Core_setMessageLog___redArg(v___y_996_, v_a_994_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
if (v___y_1001_ == 0)
{
uint8_t v_tag_1002_; 
lean_dec(v___y_1000_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v_a_999_, v_tag_1002_};
return _res;
}
else
{
uint8_t v_tag_1003_; 
lean_dec_ref(v_a_999_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1003_};
return _res;
}
}
}
else
{
uint8_t v_tag_1044_; 
lean_dec(v_fileMap_x3f_988_);
lean_dec_ref(v_blocks_987_);
lean_dec(v_binders_986_);
lean_dec(v_declName_985_);
v_tag_1044_ = 1;
struct lean_results_1 _res = {v___y_996_, v_tag_1044_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Add_0__Lean_execVersoBlocks___boxed(lean_object* v_declName_1045_, lean_object* v_binders_1046_, lean_object* v_blocks_1047_, lean_object* v_fileMap_x3f_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Add_0__Lean_execVersoBlocks(v_declName_1045_, v_binders_1046_, v_blocks_1047_, v_fileMap_x3f_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
return v_res_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1(uint8_t v_flag_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
return l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___redArg(v_flag_1057_, v___y_1063_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1___boxed(lean_object* v_flag_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
uint8_t v_flag_boxed_1075_; lean_object* v_res_1076_; 
v_flag_boxed_1075_ = lean_unbox(v_flag_1067_);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1_spec__1(v_flag_boxed_1075_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v_res_1076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1076_, 0, _res.v0);
}
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1(lean_object* v_00_u03b1_1077_, uint8_t v_flag_1078_, lean_object* v_x_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
return l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___redArg(v_flag_1078_, v_x_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1___boxed(lean_object* v_00_u03b1_1089_, lean_object* v_flag_1090_, lean_object* v_x_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
uint8_t v_flag_boxed_1099_; lean_object* v_res_1100_; 
v_flag_boxed_1099_ = lean_unbox(v_flag_1090_);
{
struct lean_results_1 _res = l_Lean_Elab_withEnableInfoTree___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__1(v_00_u03b1_1089_, v_flag_boxed_1099_, v_x_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v_res_1100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1100_, 0, _res.v0);
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
return v_res_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2(lean_object* v_ref_1101_, lean_object* v_msgData_1102_, uint8_t v_severity_1103_, uint8_t v_isSilent_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
return l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(v_ref_1101_, v_msgData_1102_, v_severity_1103_, v_isSilent_1104_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___boxed(lean_object* v_ref_1114_, lean_object* v_msgData_1115_, lean_object* v_severity_1116_, lean_object* v_isSilent_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
uint8_t v_severity_boxed_1125_; uint8_t v_isSilent_boxed_1126_; lean_object* v_res_1127_; 
v_severity_boxed_1125_ = lean_unbox(v_severity_1116_);
v_isSilent_boxed_1126_ = lean_unbox(v_isSilent_1117_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2(v_ref_1114_, v_msgData_1115_, v_severity_boxed_1125_, v_isSilent_boxed_1126_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v_ref_1114_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg(lean_object* v_msgData_1128_, uint8_t v_severity_1129_, uint8_t v_isSilent_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_ref_1136_; 
v_ref_1136_ = lean_ctor_get(v___y_1133_, 2);
return l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(v_ref_1136_, v_msgData_1128_, v_severity_1129_, v_isSilent_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg___boxed(lean_object* v_msgData_1139_, lean_object* v_severity_1140_, lean_object* v_isSilent_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
uint8_t v_severity_boxed_1147_; uint8_t v_isSilent_boxed_1148_; lean_object* v_res_1149_; 
v_severity_boxed_1147_ = lean_unbox(v_severity_1140_);
v_isSilent_boxed_1148_ = lean_unbox(v_isSilent_1141_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg(v_msgData_1139_, v_severity_boxed_1147_, v_isSilent_boxed_1148_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v_res_1149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1149_, 0, _res.v0);
}
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
return v_res_1149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0(lean_object* v_msgData_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
uint8_t v___x_1158_; uint8_t v___x_1159_; 
v___x_1158_ = 2;
v___x_1159_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg(v_msgData_1150_, v___x_1158_, v___x_1159_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0___boxed(lean_object* v_msgData_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0(v_msgData_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_versoDocStringOfText_spec__1(lean_object* v_as_1171_, size_t v_sz_1172_, size_t v_i_1173_, lean_object* v_b_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_){
_start:
{
uint8_t v___x_1182_; 
v___x_1182_ = lean_usize_dec_lt(v_i_1173_, v_sz_1172_);
if (v___x_1182_ == 0)
{
uint8_t v_tag_1183_; 
v_tag_1183_ = 0;
struct lean_results_1 _res = {v_b_1174_, v_tag_1183_};
return _res;
}
else
{
lean_object* v_a_1184_; lean_object* v_snd_1185_; lean_object* v_snd_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___y_1191_; uint8_t v___y_1192_; 
v_a_1184_ = lean_array_uget_borrowed(v_as_1171_, v_i_1173_);
v_snd_1185_ = lean_ctor_get(v_a_1184_, 1);
v_snd_1186_ = lean_ctor_get(v_snd_1185_, 1);
v___x_1187_ = lean_box(0);
lean_inc(v_snd_1186_);
v___x_1188_ = l_Lean_Parser_Error_toString(v_snd_1186_);
v___x_1189_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
v___x_1190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1189_);
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0(v___x_1190_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
if (v___y_1192_ == 0)
{
size_t v___x_1193_; size_t v___x_1194_; 
lean_dec(v___y_1191_);
v___x_1193_ = ((size_t)1ULL);
v___x_1194_ = lean_usize_add(v_i_1173_, v___x_1193_);
v_i_1173_ = v___x_1194_;
v_b_1174_ = v___x_1187_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1191_, v___y_1192_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_versoDocStringOfText_spec__1___boxed(lean_object* v_as_1197_, lean_object* v_sz_1198_, lean_object* v_i_1199_, lean_object* v_b_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
size_t v_sz_boxed_1208_; size_t v_i_boxed_1209_; lean_object* v_res_1210_; 
v_sz_boxed_1208_ = lean_unbox_usize(v_sz_1198_);
lean_dec(v_sz_1198_);
v_i_boxed_1209_ = lean_unbox_usize(v_i_1199_);
lean_dec(v_i_1199_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_versoDocStringOfText_spec__1(v_as_1197_, v_sz_boxed_1208_, v_i_boxed_1209_, v_b_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
v_res_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1210_, 0, _res.v0);
}
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec_ref(v_as_1197_);
return v_res_1210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_versoDocStringOfText(lean_object* v_declName_1229_, lean_object* v_binders_1230_, lean_object* v_docComment_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v___x_1239_; lean_object* v_toCold_1240_; lean_object* v_env_1241_; lean_object* v_fileName_1242_; lean_object* v_currNamespace_1243_; lean_object* v_openDecls_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1239_ = lean_st_ref_get(v_a_1237_);
v_toCold_1240_ = lean_ctor_get(v_a_1236_, 0);
v_env_1241_ = lean_ctor_get(v___x_1239_, 0);
lean_inc_ref_n(v_env_1241_, 2);
lean_dec(v___x_1239_);
v_fileName_1242_ = lean_ctor_get(v_toCold_1240_, 0);
v_currNamespace_1243_ = lean_ctor_get(v_toCold_1240_, 4);
v_openDecls_1244_ = lean_ctor_get(v_toCold_1240_, 5);
v___x_1245_ = lean_string_utf8_byte_size(v_docComment_1231_);
lean_inc_ref_n(v_docComment_1231_, 2);
v___x_1246_ = l_Lean_FileMap_ofString(v_docComment_1231_);
lean_inc_ref(v___x_1246_);
lean_inc_ref(v_fileName_1242_);
v___x_1247_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1247_, 0, v_docComment_1231_);
lean_ctor_set(v___x_1247_, 1, v_fileName_1242_);
lean_ctor_set(v___x_1247_, 2, v___x_1246_);
lean_ctor_set(v___x_1247_, 3, v___x_1245_);
v___x_1248_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1236_);
lean_inc(v_openDecls_1244_);
lean_inc(v_currNamespace_1243_);
v___x_1249_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1249_, 0, v_env_1241_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
lean_ctor_set(v___x_1249_, 2, v_currNamespace_1243_);
lean_ctor_set(v___x_1249_, 3, v_openDecls_1244_);
v___x_1250_ = l_Lean_Parser_mkParserState(v_docComment_1231_);
lean_dec_ref(v_docComment_1231_);
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = ((lean_object*)(l_Lean_versoDocStringOfText___closed__2));
v___x_1253_ = l_Lean_Parser_getTokenTable(v_env_1241_);
lean_dec_ref(v_env_1241_);
v___x_1254_ = l_Lean_Parser_ParserFn_run(v___x_1252_, v___x_1247_, v___x_1249_, v___x_1253_, v___x_1250_);
lean_inc_ref(v___x_1254_);
v___x_1255_ = l_Lean_Parser_ParserState_allErrors(v___x_1254_);
v___x_1256_ = lean_array_get_size(v___x_1255_);
v___x_1257_ = lean_nat_dec_eq(v___x_1256_, v___x_1251_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; size_t v_sz_1259_; size_t v___x_1260_; lean_object* v___y_1261_; uint8_t v___y_1262_; 
lean_dec_ref(v___x_1254_);
lean_dec_ref(v___x_1246_);
lean_dec(v_binders_1230_);
lean_dec(v_declName_1229_);
v___x_1258_ = lean_box(0);
v_sz_1259_ = lean_array_size(v___x_1255_);
v___x_1260_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_versoDocStringOfText_spec__1(v___x_1255_, v_sz_1259_, v___x_1260_, v___x_1258_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
v___y_1261_ = _res.v0;
v___y_1262_ = _res.v1;
}
lean_dec_ref(v___x_1255_);
if (v___y_1262_ == 0)
{
lean_object* v___x_1263_; uint8_t v_tag_1264_; 
lean_dec(v___y_1261_);
v___x_1263_ = ((lean_object*)(l_Lean_versoDocStringOfText___closed__5));
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
else
{
uint8_t v_tag_1265_; 
v_tag_1265_ = 1;
struct lean_results_1 _res = {v___y_1261_, v_tag_1265_};
return _res;
}
}
else
{
lean_object* v_stxStack_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
lean_dec_ref(v___x_1255_);
v_stxStack_1266_ = lean_ctor_get(v___x_1254_, 0);
lean_inc_ref(v_stxStack_1266_);
lean_dec_ref(v___x_1254_);
v___x_1267_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1266_);
lean_dec_ref(v_stxStack_1266_);
v___x_1268_ = l_Lean_TSyntax_getVersoBlocks(v___x_1267_);
lean_dec(v___x_1267_);
v___x_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1246_);
return l___private_Lean_DocString_Add_0__Lean_execVersoBlocks(v_declName_1229_, v_binders_1230_, v___x_1268_, v___x_1269_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_versoDocStringOfText___boxed(lean_object* v_declName_1272_, lean_object* v_binders_1273_, lean_object* v_docComment_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_){
_start:
{
lean_object* v_res_1282_; 
{
struct lean_results_1 _res = l_Lean_versoDocStringOfText(v_declName_1272_, v_binders_1273_, v_docComment_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_);
v_res_1282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1282_, 0, _res.v0);
}
lean_dec(v_a_1280_);
lean_dec_ref(v_a_1279_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
return v_res_1282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0(lean_object* v_msgData_1283_, uint8_t v_severity_1284_, uint8_t v_isSilent_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_){
_start:
{
return l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___redArg(v_msgData_1283_, v_severity_1284_, v_isSilent_1285_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0___boxed(lean_object* v_msgData_1295_, lean_object* v_severity_1296_, lean_object* v_isSilent_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
uint8_t v_severity_boxed_1305_; uint8_t v_isSilent_boxed_1306_; lean_object* v_res_1307_; 
v_severity_boxed_1305_ = lean_unbox(v_severity_1296_);
v_isSilent_boxed_1306_ = lean_unbox(v_isSilent_1297_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_versoDocStringOfText_spec__0_spec__0(v_msgData_1295_, v_severity_boxed_1305_, v_isSilent_boxed_1306_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
return v_res_1307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_versoDocString(lean_object* v_declName_1317_, lean_object* v_binders_1318_, lean_object* v_docComment_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v___y_1327_; uint8_t v___y_1328_; 
{
struct lean_results_1 _res = l_Lean_docStringRange(v_docComment_1319_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
lean_dec(v___y_1327_);
if (v___y_1328_ == 0)
{
lean_object* v___x_1329_; lean_object* v_body_1330_; lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1329_ = lean_unsigned_to_nat(1u);
v_body_1330_ = l_Lean_Syntax_getArg(v_docComment_1319_, v___x_1329_);
v___x_1331_ = ((lean_object*)(l_Lean_versoDocString___closed__4));
v___x_1332_ = l_Lean_Syntax_isOfKind(v_body_1330_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; 
v___x_1333_ = l_Lean_TSyntax_getDocString(v_docComment_1319_);
return l_Lean_versoDocStringOfText(v_declName_1317_, v_binders_1318_, v___x_1333_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
}
else
{
lean_object* v___x_1336_; lean_object* v_markup_1337_; 
v___x_1336_ = l_Lean_VersoDocstringView_of(v_docComment_1319_);
v_markup_1337_ = lean_ctor_get(v___x_1336_, 1);
lean_inc_ref(v_markup_1337_);
lean_dec_ref(v___x_1336_);
if (lean_ptr_tag(v_markup_1337_) == 0)
{
lean_object* v_doc_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v_doc_1338_ = lean_ctor_get(v_markup_1337_, 0);
lean_inc(v_doc_1338_);
lean_dec_ref_known(v_markup_1337_, 1);
v___x_1339_ = l_Lean_TSyntax_getVersoBlocks(v_doc_1338_);
lean_dec(v_doc_1338_);
v___x_1340_ = lean_box(0);
return l___private_Lean_DocString_Add_0__Lean_execVersoBlocks(v_declName_1317_, v_binders_1318_, v___x_1339_, v___x_1340_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
}
else
{
lean_object* v_text_1343_; lean_object* v___x_1344_; 
v_text_1343_ = lean_ctor_get(v_markup_1337_, 0);
lean_inc(v_text_1343_);
lean_dec_ref_known(v_markup_1337_, 1);
v___x_1344_ = l_Lean_Syntax_getAtomVal(v_text_1343_);
lean_dec(v_text_1343_);
return l_Lean_versoDocStringOfText(v_declName_1317_, v_binders_1318_, v___x_1344_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
}
}
}
else
{
lean_object* v___y_1347_; uint8_t v___y_1348_; 
{
struct lean_results_1 _res = l_Lean_parseVersoDocString(v_docComment_1319_, v_a_1324_, v_a_1325_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
if (lean_obj_tag(v___y_1347_) == 1)
{
lean_object* v_val_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; lean_object* v___y_1353_; uint8_t v___y_1354_; 
v_val_1349_ = lean_ctor_get(v___y_1347_, 0);
lean_inc(v_val_1349_);
lean_dec_ref_known(v___y_1347_, 1);
v___x_1350_ = l_Lean_TSyntax_getVersoBlocks(v_val_1349_);
lean_dec(v_val_1349_);
v___x_1351_ = lean_alloc_closure((void*)(l_Lean_Doc_elabBlocks___boxed), 11, 1);
lean_closure_set(v___x_1351_, 0, v___x_1350_);
v___x_1352_ = 0;
{
struct lean_results_1 _res = l_Lean_Doc_DocM_exec___redArg(v_declName_1317_, v_binders_1318_, v___x_1351_, v___x_1352_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
lean_object* v_fst_1355_; lean_object* v_snd_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1373_; 
v_fst_1355_ = lean_ctor_get(v___y_1353_, 0);
v_snd_1356_ = lean_ctor_get(v___y_1353_, 1);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___y_1353_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1358_ = v___y_1353_;
v_isShared_1359_ = v_isSharedCheck_1373_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_snd_1356_);
lean_inc(v_fst_1355_);
lean_dec(v___y_1353_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1373_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
lean_object* v_fst_1360_; lean_object* v_snd_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1372_; 
v_fst_1360_ = lean_ctor_get(v_fst_1355_, 0);
v_snd_1361_ = lean_ctor_get(v_fst_1355_, 1);
v_isSharedCheck_1372_ = !lean_is_exclusive(v_fst_1355_);
if (v_isSharedCheck_1372_ == 0)
{
v___x_1363_ = v_fst_1355_;
v_isShared_1364_ = v_isSharedCheck_1372_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_snd_1361_);
lean_inc(v_fst_1360_);
lean_dec(v_fst_1355_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1372_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v_fst_1360_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v_snd_1361_);
v___x_1366_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1368_; 
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 0, v___x_1366_);
v___x_1368_ = v___x_1358_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1370_, 1, v_snd_1356_);
v___x_1368_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
uint8_t v_tag_1369_; 
v_tag_1369_ = 0;
struct lean_results_1 _res = {v___x_1368_, v_tag_1369_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1374_; 
v_tag_1374_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1374_};
return _res;
}
}
else
{
lean_object* v___x_1375_; uint8_t v_tag_1376_; 
lean_dec(v___y_1347_);
lean_dec(v_binders_1318_);
lean_dec(v_declName_1317_);
v___x_1375_ = ((lean_object*)(l_Lean_versoDocStringOfText___closed__5));
v_tag_1376_ = 0;
struct lean_results_1 _res = {v___x_1375_, v_tag_1376_};
return _res;
}
}
else
{
uint8_t v_tag_1377_; 
lean_dec(v_binders_1318_);
lean_dec(v_declName_1317_);
v_tag_1377_ = 1;
struct lean_results_1 _res = {v___y_1347_, v_tag_1377_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_versoDocString___boxed(lean_object* v_declName_1378_, lean_object* v_binders_1379_, lean_object* v_docComment_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_){
_start:
{
lean_object* v_res_1388_; 
{
struct lean_results_1 _res = l_Lean_versoDocString(v_declName_1378_, v_binders_1379_, v_docComment_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
v_res_1388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1388_, 0, _res.v0);
}
lean_dec(v_a_1386_);
lean_dec_ref(v_a_1385_);
lean_dec(v_a_1384_);
lean_dec_ref(v_a_1383_);
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_docComment_1380_);
return v_res_1388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_versoModDocString(lean_object* v_range_1389_, lean_object* v_doc_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v___x_1398_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v_env_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1398_ = lean_st_ref_get(v_a_1396_);
v_env_1406_ = lean_ctor_get(v___x_1398_, 0);
lean_inc_ref(v_env_1406_);
lean_dec(v___x_1398_);
v___x_1407_ = l_Lean_getMainVersoModuleDocs(v_env_1406_);
lean_dec_ref(v_env_1406_);
v___x_1408_ = l_Lean_VersoModuleDocs_terminalNesting(v___x_1407_);
lean_dec_ref(v___x_1407_);
if (!lean_is_scalar(v___x_1408_))
{
lean_object* v_val_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; 
v_val_1411_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_val_1411_);
lean_dec_ref_known(v___x_1408_, 1);
v___x_1412_ = lean_unsigned_to_nat(1u);
v___x_1413_ = lean_nat_add(v_val_1411_, v___x_1412_);
lean_dec(v_val_1411_);
v___x_1414_ = l_Lean_TSyntax_getVersoBlocks(v_doc_1390_);
v___y_1400_ = v___x_1414_;
v___y_1401_ = v___x_1413_;
goto v___jp_1399_;
}
else
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = l_Lean_TSyntax_getVersoBlocks(v_doc_1390_);
v___x_1410_ = lean_unsigned_to_nat(0u);
v___y_1400_ = v___x_1409_;
v___y_1401_ = v___x_1410_;
goto v___jp_1399_;
}
v___jp_1399_:
{
lean_object* v___x_1402_; uint8_t v___x_1403_; 
v___x_1402_ = lean_alloc_closure((void*)(l_Lean_Doc_elabModSnippet___boxed), 13, 3);
lean_closure_set(v___x_1402_, 0, v_range_1389_);
lean_closure_set(v___x_1402_, 1, v___y_1400_);
lean_closure_set(v___x_1402_, 2, v___y_1401_);
v___x_1403_ = 0;
return l_Lean_Doc_DocM_execForModule___redArg(v___x_1402_, v___x_1403_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_versoModDocString___boxed(lean_object* v_range_1415_, lean_object* v_doc_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_){
_start:
{
lean_object* v_res_1424_; 
{
struct lean_results_1 _res = l_Lean_versoModDocString(v_range_1415_, v_doc_1416_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_);
v_res_1424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1424_, 0, _res.v0);
}
lean_dec(v_a_1422_);
lean_dec_ref(v_a_1421_);
lean_dec(v_a_1420_);
lean_dec_ref(v_a_1419_);
lean_dec(v_a_1418_);
lean_dec_ref(v_a_1417_);
lean_dec(v_doc_1416_);
return v_res_1424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_versoDocStringFromString(lean_object* v_declName_1434_, lean_object* v_docComment_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = ((lean_object*)(l_Lean_versoDocStringFromString___closed__3));
return l_Lean_versoDocStringOfText(v_declName_1434_, v___x_1443_, v_docComment_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_);
}
}
LEAN_EXPORT lean_object* l_Lean_versoDocStringFromString___boxed(lean_object* v_declName_1446_, lean_object* v_docComment_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_){
_start:
{
lean_object* v_res_1455_; 
{
struct lean_results_1 _res = l_Lean_versoDocStringFromString(v_declName_1446_, v_docComment_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_);
v_res_1455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1455_, 0, _res.v0);
}
lean_dec(v_a_1453_);
lean_dec_ref(v_a_1452_);
lean_dec(v_a_1451_);
lean_dec_ref(v_a_1450_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__0(lean_object* v_docString_1456_, lean_object* v_declName_1457_, uint8_t v___x_1458_, lean_object* v_env_1459_){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1460_ = l_Lean_docStringExt;
v___x_1461_ = l_String_removeLeadingSpaces(v_docString_1456_);
v___x_1462_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1460_, v_env_1459_, v_declName_1457_, v___x_1461_, v___x_1458_);
return v___x_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__0___boxed(lean_object* v_docString_1463_, lean_object* v_declName_1464_, lean_object* v___x_1465_, lean_object* v_env_1466_){
_start:
{
uint8_t v___x_198__boxed_1467_; lean_object* v_res_1468_; 
v___x_198__boxed_1467_ = lean_unbox(v___x_1465_);
v_res_1468_ = l_Lean_addMarkdownDocString___redArg___lam__0(v_docString_1463_, v_declName_1464_, v___x_198__boxed_1467_, v_env_1466_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__1(lean_object* v_declName_1469_, uint8_t v___x_1470_, lean_object* v_modifyEnv_1471_, lean_object* v_docString_1472_){
_start:
{
lean_object* v___x_1473_; lean_object* v___f_1474_; lean_object* v___x_1475_; 
v___x_1473_ = lean_box(v___x_1470_);
v___f_1474_ = lean_alloc_closure((void*)(l_Lean_addMarkdownDocString___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1474_, 0, v_docString_1472_);
lean_closure_set(v___f_1474_, 1, v_declName_1469_);
lean_closure_set(v___f_1474_, 2, v___x_1473_);
v___x_1475_ = lean_apply_1(v_modifyEnv_1471_, v___f_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__1___boxed(lean_object* v_declName_1476_, lean_object* v___x_1477_, lean_object* v_modifyEnv_1478_, lean_object* v_docString_1479_){
_start:
{
uint8_t v___x_207__boxed_1480_; lean_object* v_res_1481_; 
v___x_207__boxed_1480_ = lean_unbox(v___x_1477_);
v_res_1481_ = l_Lean_addMarkdownDocString___redArg___lam__1(v_declName_1476_, v___x_207__boxed_1480_, v_modifyEnv_1478_, v_docString_1479_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__2(lean_object* v_inst_1482_, lean_object* v_inst_1483_, lean_object* v_docComment_1484_, lean_object* v_toBind_1485_, lean_object* v___f_1486_, lean_object* v_____r_1487_){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = l_Lean_getDocStringText___redArg(v_inst_1482_, v_inst_1483_, v_docComment_1484_);
v___x_1489_ = lean_apply_4(v_toBind_1485_, lean_box(0), lean_box(0), v___x_1488_, v___f_1486_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__3(lean_object* v_inst_1490_, lean_object* v_inst_1491_, lean_object* v_inst_1492_, lean_object* v_inst_1493_, lean_object* v_inst_1494_, lean_object* v_docComment_1495_, lean_object* v_toBind_1496_, lean_object* v___f_1497_, lean_object* v_____r_1498_){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1499_ = l_Lean_validateDocComment___redArg(v_inst_1490_, v_inst_1491_, v_inst_1492_, v_inst_1493_, v_inst_1494_, v_docComment_1495_);
v___x_1500_ = lean_apply_4(v_toBind_1496_, lean_box(0), lean_box(0), v___x_1499_, v___f_1497_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__3___boxed(lean_object* v_inst_1501_, lean_object* v_inst_1502_, lean_object* v_inst_1503_, lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_docComment_1506_, lean_object* v_toBind_1507_, lean_object* v___f_1508_, lean_object* v_____r_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l_Lean_addMarkdownDocString___redArg___lam__3(v_inst_1501_, v_inst_1502_, v_inst_1503_, v_inst_1504_, v_inst_1505_, v_docComment_1506_, v_toBind_1507_, v___f_1508_, v_____r_1509_);
lean_dec(v_docComment_1506_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__4(lean_object* v___f_1511_, lean_object* v_____r_1512_){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = lean_apply_1(v___f_1511_, v_____r_1512_);
return v___x_1513_;
}
}
static lean_object* _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1515_ = ((lean_object*)(l_Lean_addMarkdownDocString___redArg___lam__5___closed__0));
v___x_1516_ = l_Lean_stringToMessageData(v___x_1515_);
return v___x_1516_;
}
}
static lean_object* _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1518_ = ((lean_object*)(l_Lean_addMarkdownDocString___redArg___lam__5___closed__2));
v___x_1519_ = l_Lean_stringToMessageData(v___x_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__5(lean_object* v_declName_1520_, lean_object* v___f_1521_, uint8_t v___x_1522_, lean_object* v_inst_1523_, lean_object* v_inst_1524_, lean_object* v_toBind_1525_, lean_object* v___f_1526_, lean_object* v_____do__lift_1527_){
_start:
{
lean_object* v___x_1528_; 
v___x_1528_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_1527_, v_declName_1520_);
if (!lean_is_scalar(v___x_1528_))
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_dec_ref_known(v___x_1528_, 1);
lean_dec(v___f_1521_);
v___x_1531_ = lean_obj_once(&l_Lean_addMarkdownDocString___redArg___lam__5___closed__1, &l_Lean_addMarkdownDocString___redArg___lam__5___closed__1_once, _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__1);
v___x_1532_ = l_Lean_MessageData_ofConstName(v_declName_1520_, v___x_1522_);
v___x_1533_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1531_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
v___x_1534_ = lean_obj_once(&l_Lean_addMarkdownDocString___redArg___lam__5___closed__3, &l_Lean_addMarkdownDocString___redArg___lam__5___closed__3_once, _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__3);
v___x_1535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = l_Lean_throwError___redArg(v_inst_1523_, v_inst_1524_, v___x_1535_);
v___x_1537_ = lean_apply_4(v_toBind_1525_, lean_box(0), lean_box(0), v___x_1536_, v___f_1526_);
return v___x_1537_;
}
else
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
lean_dec(v___f_1526_);
lean_dec(v_toBind_1525_);
lean_dec_ref(v_inst_1524_);
lean_dec_ref(v_inst_1523_);
lean_dec(v_declName_1520_);
v___x_1529_ = lean_box(0);
v___x_1530_ = lean_apply_1(v___f_1521_, v___x_1529_);
return v___x_1530_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg___lam__5___boxed(lean_object* v_declName_1538_, lean_object* v___f_1539_, lean_object* v___x_1540_, lean_object* v_inst_1541_, lean_object* v_inst_1542_, lean_object* v_toBind_1543_, lean_object* v___f_1544_, lean_object* v_____do__lift_1545_){
_start:
{
uint8_t v___x_272__boxed_1546_; lean_object* v_res_1547_; 
v___x_272__boxed_1546_ = lean_unbox(v___x_1540_);
v_res_1547_ = l_Lean_addMarkdownDocString___redArg___lam__5(v_declName_1538_, v___f_1539_, v___x_272__boxed_1546_, v_inst_1541_, v_inst_1542_, v_toBind_1543_, v___f_1544_, v_____do__lift_1545_);
lean_dec_ref(v_____do__lift_1545_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___redArg(lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_inst_1551_, lean_object* v_inst_1552_, lean_object* v_inst_1553_, lean_object* v_inst_1554_, lean_object* v_declName_1555_, lean_object* v_docComment_1556_){
_start:
{
lean_object* v_toApplicative_1557_; lean_object* v_toBind_1558_; lean_object* v_toPure_1559_; uint8_t v___x_1560_; 
v_toApplicative_1557_ = lean_ctor_get(v_inst_1548_, 0);
v_toBind_1558_ = lean_ctor_get(v_inst_1548_, 1);
lean_inc(v_toBind_1558_);
v_toPure_1559_ = lean_ctor_get(v_toApplicative_1557_, 1);
v___x_1560_ = l_Lean_Name_isAnonymous(v_declName_1555_);
if (v___x_1560_ == 0)
{
lean_object* v_getEnv_1561_; lean_object* v_modifyEnv_1562_; uint8_t v___x_1563_; lean_object* v___x_1564_; lean_object* v___f_1565_; lean_object* v___f_1566_; lean_object* v___f_1567_; lean_object* v___f_1568_; lean_object* v___x_1569_; lean_object* v___f_1570_; lean_object* v___x_1571_; 
v_getEnv_1561_ = lean_ctor_get(v_inst_1551_, 0);
lean_inc(v_getEnv_1561_);
v_modifyEnv_1562_ = lean_ctor_get(v_inst_1551_, 1);
lean_inc(v_modifyEnv_1562_);
lean_dec_ref(v_inst_1551_);
v___x_1563_ = 1;
v___x_1564_ = lean_box(v___x_1563_);
lean_inc(v_declName_1555_);
v___f_1565_ = lean_alloc_closure((void*)(l_Lean_addMarkdownDocString___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1565_, 0, v_declName_1555_);
lean_closure_set(v___f_1565_, 1, v___x_1564_);
lean_closure_set(v___f_1565_, 2, v_modifyEnv_1562_);
lean_inc_n(v_toBind_1558_, 3);
lean_inc(v_docComment_1556_);
lean_inc_ref(v_inst_1552_);
lean_inc_ref_n(v_inst_1548_, 2);
v___f_1566_ = lean_alloc_closure((void*)(l_Lean_addMarkdownDocString___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1566_, 0, v_inst_1548_);
lean_closure_set(v___f_1566_, 1, v_inst_1552_);
lean_closure_set(v___f_1566_, 2, v_docComment_1556_);
lean_closure_set(v___f_1566_, 3, v_toBind_1558_);
lean_closure_set(v___f_1566_, 4, v___f_1565_);
v___f_1567_ = lean_alloc_closure((void*)(l_Lean_addMarkdownDocString___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_1567_, 0, v_inst_1548_);
lean_closure_set(v___f_1567_, 1, v_inst_1549_);
lean_closure_set(v___f_1567_, 2, v_inst_1553_);
lean_closure_set(v___f_1567_, 3, v_inst_1554_);
lean_closure_set(v___f_1567_, 4, v_inst_1550_);
lean_closure_set(v___f_1567_, 5, v_docComment_1556_);
lean_closure_set(v___f_1567_, 6, v_toBind_1558_);
lean_closure_set(v___f_1567_, 7, v___f_1566_);
lean_inc_ref(v___f_1567_);
v___f_1568_ = lean_alloc_closure((void*)(l_Lean_addMarkdownDocString___redArg___lam__4), 2, 1);
lean_closure_set(v___f_1568_, 0, v___f_1567_);
v___x_1569_ = lean_box(v___x_1560_);
v___f_1570_ = lean_alloc_closure((void*)(l_Lean_addMarkdownDocString___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_1570_, 0, v_declName_1555_);
lean_closure_set(v___f_1570_, 1, v___f_1567_);
lean_closure_set(v___f_1570_, 2, v___x_1569_);
lean_closure_set(v___f_1570_, 3, v_inst_1548_);
lean_closure_set(v___f_1570_, 4, v_inst_1552_);
lean_closure_set(v___f_1570_, 5, v_toBind_1558_);
lean_closure_set(v___f_1570_, 6, v___f_1568_);
v___x_1571_ = lean_apply_4(v_toBind_1558_, lean_box(0), lean_box(0), v_getEnv_1561_, v___f_1570_);
return v___x_1571_;
}
else
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
lean_inc(v_toPure_1559_);
lean_dec(v_toBind_1558_);
lean_dec(v_docComment_1556_);
lean_dec(v_declName_1555_);
lean_dec(v_inst_1554_);
lean_dec_ref(v_inst_1553_);
lean_dec_ref(v_inst_1552_);
lean_dec_ref(v_inst_1551_);
lean_dec_ref(v_inst_1550_);
lean_dec(v_inst_1549_);
lean_dec_ref(v_inst_1548_);
v___x_1572_ = lean_box(0);
v___x_1573_ = lean_apply_2(v_toPure_1559_, lean_box(0), v___x_1572_);
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString(lean_object* v_m_1574_, lean_object* v_inst_1575_, lean_object* v_inst_1576_, lean_object* v_inst_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_declName_1582_, lean_object* v_docComment_1583_){
_start:
{
lean_object* v___x_1584_; 
v___x_1584_ = l_Lean_addMarkdownDocString___redArg(v_inst_1575_, v_inst_1576_, v_inst_1577_, v_inst_1578_, v_inst_1579_, v_inst_1580_, v_inst_1581_, v_declName_1582_, v_docComment_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__0(lean_object* v_addEntryFn_1585_, lean_object* v___x_1586_, lean_object* v_s_1587_){
_start:
{
lean_object* v_importedEntries_1588_; lean_object* v_state_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1597_; 
v_importedEntries_1588_ = lean_ctor_get(v_s_1587_, 0);
v_state_1589_ = lean_ctor_get(v_s_1587_, 1);
v_isSharedCheck_1597_ = !lean_is_exclusive(v_s_1587_);
if (v_isSharedCheck_1597_ == 0)
{
v___x_1591_ = v_s_1587_;
v_isShared_1592_ = v_isSharedCheck_1597_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_state_1589_);
lean_inc(v_importedEntries_1588_);
lean_dec(v_s_1587_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1597_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v_state_1593_; lean_object* v___x_1595_; 
v_state_1593_ = lean_apply_2(v_addEntryFn_1585_, v_state_1589_, v___x_1586_);
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 1, v_state_1593_);
v___x_1595_ = v___x_1591_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_importedEntries_1588_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_state_1593_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
return v___x_1595_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__1(lean_object* v_declName_1598_, lean_object* v_x1_1599_, lean_object* v_x2_1600_){
_start:
{
lean_object* v_index_1601_; lean_object* v_sourceString_1602_; lean_object* v_imports_1603_; lean_object* v_currNamespace_1604_; lean_object* v_openDecls_1605_; lean_object* v_options_1606_; lean_object* v_check_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1626_; 
v_index_1601_ = lean_ctor_get(v_x2_1600_, 1);
v_sourceString_1602_ = lean_ctor_get(v_x2_1600_, 2);
v_imports_1603_ = lean_ctor_get(v_x2_1600_, 3);
v_currNamespace_1604_ = lean_ctor_get(v_x2_1600_, 4);
v_openDecls_1605_ = lean_ctor_get(v_x2_1600_, 5);
v_options_1606_ = lean_ctor_get(v_x2_1600_, 6);
v_check_1607_ = lean_ctor_get(v_x2_1600_, 7);
v_isSharedCheck_1626_ = !lean_is_exclusive(v_x2_1600_);
if (v_isSharedCheck_1626_ == 0)
{
lean_object* v_unused_1627_; 
v_unused_1627_ = lean_ctor_get(v_x2_1600_, 0);
lean_dec(v_unused_1627_);
v___x_1609_ = v_x2_1600_;
v_isShared_1610_ = v_isSharedCheck_1626_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_check_1607_);
lean_inc(v_options_1606_);
lean_inc(v_openDecls_1605_);
lean_inc(v_currNamespace_1604_);
lean_inc(v_imports_1603_);
lean_inc(v_sourceString_1602_);
lean_inc(v_index_1601_);
lean_dec(v_x2_1600_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1626_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1611_; lean_object* v_toEnvExtension_1612_; lean_object* v_addEntryFn_1613_; lean_object* v_asyncMode_1614_; uint8_t v_logWrites_1615_; lean_object* v___x_1616_; lean_object* v___x_1618_; 
v___x_1611_ = l_Lean_Doc_deferredCheckExt;
v_toEnvExtension_1612_ = lean_ctor_get(v___x_1611_, 0);
v_addEntryFn_1613_ = lean_ctor_get(v___x_1611_, 3);
v_asyncMode_1614_ = lean_ctor_get(v_toEnvExtension_1612_, 2);
v_logWrites_1615_ = lean_ctor_get_uint8(v_toEnvExtension_1612_, sizeof(void*)*6);
v___x_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1616_, 0, v_declName_1598_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 0, v___x_1616_);
v___x_1618_ = v___x_1609_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1616_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_index_1601_);
lean_ctor_set(v_reuseFailAlloc_1625_, 2, v_sourceString_1602_);
lean_ctor_set(v_reuseFailAlloc_1625_, 3, v_imports_1603_);
lean_ctor_set(v_reuseFailAlloc_1625_, 4, v_currNamespace_1604_);
lean_ctor_set(v_reuseFailAlloc_1625_, 5, v_openDecls_1605_);
lean_ctor_set(v_reuseFailAlloc_1625_, 6, v_options_1606_);
lean_ctor_set(v_reuseFailAlloc_1625_, 7, v_check_1607_);
v___x_1618_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___f_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; 
lean_inc(v_addEntryFn_1613_);
v___f_1619_ = lean_alloc_closure((void*)(l_Lean_addVersoDocStringCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1619_, 0, v_addEntryFn_1613_);
lean_closure_set(v___f_1619_, 1, v___x_1618_);
v___x_1620_ = lean_box(0);
v___x_1621_ = 1;
if (v_logWrites_1615_ == 0)
{
lean_object* v___x_1622_; 
lean_inc_ref(v_toEnvExtension_1612_);
v___x_1622_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1612_, v_x1_1599_, v___f_1619_, v_asyncMode_1614_, v___x_1620_, v___x_1621_);
return v___x_1622_;
}
else
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_inc_ref_n(v_toEnvExtension_1612_, 2);
v___x_1623_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1612_, v_x1_1599_);
lean_dec_ref(v_x1_1599_);
v___x_1624_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1612_, v___x_1623_, v___f_1619_, v_asyncMode_1614_, v___x_1620_, v___x_1621_);
return v___x_1624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2(lean_object* v_declName_1647_, lean_object* v_docs_1648_, uint8_t v___x_1649_, lean_object* v_deferred_1650_, lean_object* v___f_1651_, lean_object* v_env_1652_){
_start:
{
lean_object* v___x_1653_; lean_object* v_env_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; uint8_t v___x_1658_; 
v___x_1653_ = l_Lean_versoDocStringExt;
v_env_1654_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1653_, v_env_1652_, v_declName_1647_, v_docs_1648_, v___x_1649_);
v___x_1655_ = lean_unsigned_to_nat(0u);
v___x_1656_ = lean_array_get_size(v_deferred_1650_);
v___x_1657_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__2___closed__9));
v___x_1658_ = lean_nat_dec_lt(v___x_1655_, v___x_1656_);
if (v___x_1658_ == 0)
{
lean_dec_ref(v___f_1651_);
lean_dec_ref(v_deferred_1650_);
return v_env_1654_;
}
else
{
size_t v___x_1659_; size_t v___x_1660_; lean_object* v___x_1661_; 
v___x_1659_ = ((size_t)0ULL);
v___x_1660_ = lean_usize_of_nat(v___x_1656_);
v___x_1661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1657_, v___f_1651_, v_deferred_1650_, v___x_1659_, v___x_1660_, v_env_1654_);
return v___x_1661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__2___boxed(lean_object* v_declName_1662_, lean_object* v_docs_1663_, lean_object* v___x_1664_, lean_object* v_deferred_1665_, lean_object* v___f_1666_, lean_object* v_env_1667_){
_start:
{
uint8_t v___x_388__boxed_1668_; lean_object* v_res_1669_; 
v___x_388__boxed_1668_ = lean_unbox(v___x_1664_);
v_res_1669_ = l_Lean_addVersoDocStringCore___redArg___lam__2(v_declName_1662_, v_docs_1663_, v___x_388__boxed_1668_, v_deferred_1665_, v___f_1666_, v_env_1667_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__3(lean_object* v_modifyEnv_1670_, lean_object* v___f_1671_, lean_object* v_____r_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = lean_apply_1(v_modifyEnv_1670_, v___f_1671_);
return v___x_1673_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__4(lean_object* v_declName_1676_, lean_object* v_modifyEnv_1677_, lean_object* v___f_1678_, uint8_t v___x_1679_, lean_object* v_inst_1680_, lean_object* v_inst_1681_, lean_object* v_toBind_1682_, lean_object* v___f_1683_, lean_object* v_____do__lift_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_1684_, v_declName_1676_);
if (!lean_is_scalar(v___x_1685_))
{
lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1701_; 
lean_dec_ref(v___f_1678_);
lean_dec(v_modifyEnv_1677_);
v_isSharedCheck_1701_ = !lean_is_exclusive(v___x_1685_);
if (v_isSharedCheck_1701_ == 0)
{
lean_object* v_unused_1702_; 
v_unused_1702_ = lean_ctor_get(v___x_1685_, 0);
lean_dec(v_unused_1702_);
v___x_1688_ = v___x_1685_;
v_isShared_1689_ = v_isSharedCheck_1701_;
goto v_resetjp_1687_;
}
else
{
lean_dec(v___x_1685_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1701_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1696_; 
v___x_1690_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0));
v___x_1691_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1676_, v___x_1679_);
v___x_1692_ = lean_string_append(v___x_1690_, v___x_1691_);
lean_dec_ref(v___x_1691_);
v___x_1693_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1));
v___x_1694_ = lean_string_append(v___x_1692_, v___x_1693_);
if (v_isShared_1689_ == 0)
{
lean_ctor_set_tag(v___x_1688_, 3);
lean_ctor_set(v___x_1688_, 0, v___x_1694_);
v___x_1696_ = v___x_1688_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1694_);
v___x_1696_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1697_, 0, v___x_1696_);
v___x_1698_ = l_Lean_throwError___redArg(v_inst_1680_, v_inst_1681_, v___x_1697_);
v___x_1699_ = lean_apply_4(v_toBind_1682_, lean_box(0), lean_box(0), v___x_1698_, v___f_1683_);
return v___x_1699_;
}
}
}
else
{
lean_object* v___x_1686_; 
lean_dec(v___f_1683_);
lean_dec(v_toBind_1682_);
lean_dec_ref(v_inst_1681_);
lean_dec_ref(v_inst_1680_);
lean_dec(v_declName_1676_);
v___x_1686_ = lean_apply_1(v_modifyEnv_1677_, v___f_1678_);
return v___x_1686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg___lam__4___boxed(lean_object* v_declName_1703_, lean_object* v_modifyEnv_1704_, lean_object* v___f_1705_, lean_object* v___x_1706_, lean_object* v_inst_1707_, lean_object* v_inst_1708_, lean_object* v_toBind_1709_, lean_object* v___f_1710_, lean_object* v_____do__lift_1711_){
_start:
{
uint8_t v___x_440__boxed_1712_; lean_object* v_res_1713_; 
v___x_440__boxed_1712_ = lean_unbox(v___x_1706_);
v_res_1713_ = l_Lean_addVersoDocStringCore___redArg___lam__4(v_declName_1703_, v_modifyEnv_1704_, v___f_1705_, v___x_440__boxed_1712_, v_inst_1707_, v_inst_1708_, v_toBind_1709_, v___f_1710_, v_____do__lift_1711_);
lean_dec_ref(v_____do__lift_1711_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___redArg(lean_object* v_inst_1714_, lean_object* v_inst_1715_, lean_object* v_inst_1716_, lean_object* v_declName_1717_, lean_object* v_docs_1718_, lean_object* v_deferred_1719_){
_start:
{
lean_object* v_toApplicative_1720_; lean_object* v_toBind_1721_; lean_object* v_toPure_1722_; uint8_t v___x_1723_; 
v_toApplicative_1720_ = lean_ctor_get(v_inst_1714_, 0);
v_toBind_1721_ = lean_ctor_get(v_inst_1714_, 1);
lean_inc(v_toBind_1721_);
v_toPure_1722_ = lean_ctor_get(v_toApplicative_1720_, 1);
v___x_1723_ = l_Lean_Name_isAnonymous(v_declName_1717_);
if (v___x_1723_ == 0)
{
lean_object* v_getEnv_1724_; lean_object* v_modifyEnv_1725_; lean_object* v___f_1726_; uint8_t v___x_1727_; lean_object* v___x_1728_; lean_object* v___f_1729_; lean_object* v___f_1730_; lean_object* v___x_1731_; lean_object* v___f_1732_; lean_object* v___x_1733_; 
v_getEnv_1724_ = lean_ctor_get(v_inst_1715_, 0);
lean_inc(v_getEnv_1724_);
v_modifyEnv_1725_ = lean_ctor_get(v_inst_1715_, 1);
lean_inc_n(v_modifyEnv_1725_, 2);
lean_dec_ref(v_inst_1715_);
lean_inc_n(v_declName_1717_, 2);
v___f_1726_ = lean_alloc_closure((void*)(l_Lean_addVersoDocStringCore___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1726_, 0, v_declName_1717_);
v___x_1727_ = 1;
v___x_1728_ = lean_box(v___x_1727_);
v___f_1729_ = lean_alloc_closure((void*)(l_Lean_addVersoDocStringCore___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_1729_, 0, v_declName_1717_);
lean_closure_set(v___f_1729_, 1, v_docs_1718_);
lean_closure_set(v___f_1729_, 2, v___x_1728_);
lean_closure_set(v___f_1729_, 3, v_deferred_1719_);
lean_closure_set(v___f_1729_, 4, v___f_1726_);
lean_inc_ref(v___f_1729_);
v___f_1730_ = lean_alloc_closure((void*)(l_Lean_addVersoDocStringCore___redArg___lam__3), 3, 2);
lean_closure_set(v___f_1730_, 0, v_modifyEnv_1725_);
lean_closure_set(v___f_1730_, 1, v___f_1729_);
v___x_1731_ = lean_box(v___x_1727_);
lean_inc(v_toBind_1721_);
v___f_1732_ = lean_alloc_closure((void*)(l_Lean_addVersoDocStringCore___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_1732_, 0, v_declName_1717_);
lean_closure_set(v___f_1732_, 1, v_modifyEnv_1725_);
lean_closure_set(v___f_1732_, 2, v___f_1729_);
lean_closure_set(v___f_1732_, 3, v___x_1731_);
lean_closure_set(v___f_1732_, 4, v_inst_1714_);
lean_closure_set(v___f_1732_, 5, v_inst_1716_);
lean_closure_set(v___f_1732_, 6, v_toBind_1721_);
lean_closure_set(v___f_1732_, 7, v___f_1730_);
v___x_1733_ = lean_apply_4(v_toBind_1721_, lean_box(0), lean_box(0), v_getEnv_1724_, v___f_1732_);
return v___x_1733_;
}
else
{
lean_object* v___x_1734_; lean_object* v___x_1735_; 
lean_inc(v_toPure_1722_);
lean_dec(v_toBind_1721_);
lean_dec_ref(v_deferred_1719_);
lean_dec_ref(v_docs_1718_);
lean_dec(v_declName_1717_);
lean_dec_ref(v_inst_1716_);
lean_dec_ref(v_inst_1715_);
lean_dec_ref(v_inst_1714_);
v___x_1734_ = lean_box(0);
v___x_1735_ = lean_apply_2(v_toPure_1722_, lean_box(0), v___x_1734_);
return v___x_1735_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore(lean_object* v_m_1736_, lean_object* v_inst_1737_, lean_object* v_inst_1738_, lean_object* v_inst_1739_, lean_object* v_inst_1740_, lean_object* v_declName_1741_, lean_object* v_docs_1742_, lean_object* v_deferred_1743_){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = l_Lean_addVersoDocStringCore___redArg(v_inst_1737_, v_inst_1738_, v_inst_1740_, v_declName_1741_, v_docs_1742_, v_deferred_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___boxed(lean_object* v_m_1745_, lean_object* v_inst_1746_, lean_object* v_inst_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_declName_1750_, lean_object* v_docs_1751_, lean_object* v_deferred_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l_Lean_addVersoDocStringCore(v_m_1745_, v_inst_1746_, v_inst_1747_, v_inst_1748_, v_inst_1749_, v_declName_1750_, v_docs_1751_, v_deferred_1752_);
lean_dec(v_inst_1748_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__1(lean_object* v_size_1754_, uint8_t v___x_1755_, lean_object* v_x1_1756_, lean_object* v_x2_1757_){
_start:
{
lean_object* v_index_1758_; lean_object* v_sourceString_1759_; lean_object* v_imports_1760_; lean_object* v_currNamespace_1761_; lean_object* v_openDecls_1762_; lean_object* v_options_1763_; lean_object* v_check_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1782_; 
v_index_1758_ = lean_ctor_get(v_x2_1757_, 1);
v_sourceString_1759_ = lean_ctor_get(v_x2_1757_, 2);
v_imports_1760_ = lean_ctor_get(v_x2_1757_, 3);
v_currNamespace_1761_ = lean_ctor_get(v_x2_1757_, 4);
v_openDecls_1762_ = lean_ctor_get(v_x2_1757_, 5);
v_options_1763_ = lean_ctor_get(v_x2_1757_, 6);
v_check_1764_ = lean_ctor_get(v_x2_1757_, 7);
v_isSharedCheck_1782_ = !lean_is_exclusive(v_x2_1757_);
if (v_isSharedCheck_1782_ == 0)
{
lean_object* v_unused_1783_; 
v_unused_1783_ = lean_ctor_get(v_x2_1757_, 0);
lean_dec(v_unused_1783_);
v___x_1766_ = v_x2_1757_;
v_isShared_1767_ = v_isSharedCheck_1782_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_check_1764_);
lean_inc(v_options_1763_);
lean_inc(v_openDecls_1762_);
lean_inc(v_currNamespace_1761_);
lean_inc(v_imports_1760_);
lean_inc(v_sourceString_1759_);
lean_inc(v_index_1758_);
lean_dec(v_x2_1757_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1782_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1768_; lean_object* v_toEnvExtension_1769_; lean_object* v_addEntryFn_1770_; lean_object* v_asyncMode_1771_; uint8_t v_logWrites_1772_; lean_object* v___x_1773_; lean_object* v___x_1775_; 
v___x_1768_ = l_Lean_Doc_deferredCheckExt;
v_toEnvExtension_1769_ = lean_ctor_get(v___x_1768_, 0);
v_addEntryFn_1770_ = lean_ctor_get(v___x_1768_, 3);
v_asyncMode_1771_ = lean_ctor_get(v_toEnvExtension_1769_, 2);
v_logWrites_1772_ = lean_ctor_get_uint8(v_toEnvExtension_1769_, sizeof(void*)*6);
v___x_1773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1773_, 0, v_size_1754_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 0, v___x_1773_);
v___x_1775_ = v___x_1766_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1773_);
lean_ctor_set(v_reuseFailAlloc_1781_, 1, v_index_1758_);
lean_ctor_set(v_reuseFailAlloc_1781_, 2, v_sourceString_1759_);
lean_ctor_set(v_reuseFailAlloc_1781_, 3, v_imports_1760_);
lean_ctor_set(v_reuseFailAlloc_1781_, 4, v_currNamespace_1761_);
lean_ctor_set(v_reuseFailAlloc_1781_, 5, v_openDecls_1762_);
lean_ctor_set(v_reuseFailAlloc_1781_, 6, v_options_1763_);
lean_ctor_set(v_reuseFailAlloc_1781_, 7, v_check_1764_);
v___x_1775_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
lean_object* v___f_1776_; lean_object* v___x_1777_; 
lean_inc(v_addEntryFn_1770_);
v___f_1776_ = lean_alloc_closure((void*)(l_Lean_addVersoDocStringCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1776_, 0, v_addEntryFn_1770_);
lean_closure_set(v___f_1776_, 1, v___x_1775_);
v___x_1777_ = lean_box(0);
if (v_logWrites_1772_ == 0)
{
lean_object* v___x_1778_; 
lean_inc_ref(v_toEnvExtension_1769_);
v___x_1778_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1769_, v_x1_1756_, v___f_1776_, v_asyncMode_1771_, v___x_1777_, v___x_1755_);
return v___x_1778_;
}
else
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_inc_ref_n(v_toEnvExtension_1769_, 2);
v___x_1779_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1769_, v_x1_1756_);
lean_dec_ref(v_x1_1756_);
v___x_1780_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1769_, v___x_1779_, v___f_1776_, v_asyncMode_1771_, v___x_1777_, v___x_1755_);
return v___x_1780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__1___boxed(lean_object* v_size_1784_, lean_object* v___x_1785_, lean_object* v_x1_1786_, lean_object* v_x2_1787_){
_start:
{
uint8_t v___x_305__boxed_1788_; lean_object* v_res_1789_; 
v___x_305__boxed_1788_ = lean_unbox(v___x_1785_);
v_res_1789_ = l_Lean_addVersoModDocStringCore___redArg___lam__1(v_size_1784_, v___x_305__boxed_1788_, v_x1_1786_, v_x2_1787_);
return v_res_1789_;
}
}
static lean_object* _init_l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; 
v___x_1791_ = ((lean_object*)(l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__0));
v___x_1792_ = l_Lean_stringToMessageData(v___x_1791_);
return v___x_1792_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__0(lean_object* v_docs_1793_, lean_object* v_inst_1794_, lean_object* v_inst_1795_, lean_object* v_deferred_1796_, lean_object* v_inst_1797_, lean_object* v___f_1798_, lean_object* v_____do__lift_1799_){
_start:
{
lean_object* v___y_1800_; uint8_t v___y_1801_; 
{
struct lean_results_1 _res = l_Lean_addVersoModuleDocSnippet(v_____do__lift_1799_, v_docs_1793_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
if (v___y_1801_ == 0)
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
lean_dec_ref(v___f_1798_);
lean_dec_ref(v_inst_1797_);
lean_dec_ref(v_deferred_1796_);
v___x_1802_ = lean_obj_once(&l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1, &l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1_once, _init_l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1);
v___x_1803_ = l_Lean_stringToMessageData(v___y_1800_);
v___x_1804_ = l_Lean_indentD(v___x_1803_);
v___x_1805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1802_);
lean_ctor_set(v___x_1805_, 1, v___x_1804_);
v___x_1806_ = l_Lean_throwError___redArg(v_inst_1794_, v_inst_1795_, v___x_1805_);
return v___x_1806_;
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; uint8_t v___x_1810_; 
lean_dec_ref(v_inst_1795_);
lean_dec_ref(v_inst_1794_);
v___x_1807_ = lean_unsigned_to_nat(0u);
v___x_1808_ = lean_array_get_size(v_deferred_1796_);
v___x_1809_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__2___closed__9));
v___x_1810_ = lean_nat_dec_lt(v___x_1807_, v___x_1808_);
if (v___x_1810_ == 0)
{
lean_object* v___x_1811_; 
lean_dec_ref(v___f_1798_);
lean_dec_ref(v_deferred_1796_);
v___x_1811_ = l_Lean_setEnv___redArg(v_inst_1797_, v___y_1800_);
return v___x_1811_;
}
else
{
size_t v___x_1812_; size_t v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1812_ = ((size_t)0ULL);
v___x_1813_ = lean_usize_of_nat(v___x_1808_);
v___x_1814_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1809_, v___f_1798_, v_deferred_1796_, v___x_1812_, v___x_1813_, v___y_1800_);
v___x_1815_ = l_Lean_setEnv___redArg(v_inst_1797_, v___x_1814_);
return v___x_1815_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__2(uint8_t v___x_1816_, lean_object* v_docs_1817_, lean_object* v_inst_1818_, lean_object* v_inst_1819_, lean_object* v_deferred_1820_, lean_object* v_inst_1821_, lean_object* v_toBind_1822_, lean_object* v_getEnv_1823_, lean_object* v_____do__lift_1824_){
_start:
{
lean_object* v___x_1825_; lean_object* v_size_1826_; lean_object* v___x_1827_; lean_object* v___f_1828_; lean_object* v___f_1829_; lean_object* v___x_1830_; 
v___x_1825_ = l_Lean_getMainVersoModuleDocs(v_____do__lift_1824_);
v_size_1826_ = lean_ctor_get(v___x_1825_, 2);
lean_inc(v_size_1826_);
lean_dec_ref(v___x_1825_);
v___x_1827_ = lean_box(v___x_1816_);
v___f_1828_ = lean_alloc_closure((void*)(l_Lean_addVersoModDocStringCore___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1828_, 0, v_size_1826_);
lean_closure_set(v___f_1828_, 1, v___x_1827_);
v___f_1829_ = lean_alloc_closure((void*)(l_Lean_addVersoModDocStringCore___redArg___lam__0), 7, 6);
lean_closure_set(v___f_1829_, 0, v_docs_1817_);
lean_closure_set(v___f_1829_, 1, v_inst_1818_);
lean_closure_set(v___f_1829_, 2, v_inst_1819_);
lean_closure_set(v___f_1829_, 3, v_deferred_1820_);
lean_closure_set(v___f_1829_, 4, v_inst_1821_);
lean_closure_set(v___f_1829_, 5, v___f_1828_);
v___x_1830_ = lean_apply_4(v_toBind_1822_, lean_box(0), lean_box(0), v_getEnv_1823_, v___f_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__2___boxed(lean_object* v___x_1831_, lean_object* v_docs_1832_, lean_object* v_inst_1833_, lean_object* v_inst_1834_, lean_object* v_deferred_1835_, lean_object* v_inst_1836_, lean_object* v_toBind_1837_, lean_object* v_getEnv_1838_, lean_object* v_____do__lift_1839_){
_start:
{
uint8_t v___x_416__boxed_1840_; lean_object* v_res_1841_; 
v___x_416__boxed_1840_ = lean_unbox(v___x_1831_);
v_res_1841_ = l_Lean_addVersoModDocStringCore___redArg___lam__2(v___x_416__boxed_1840_, v_docs_1832_, v_inst_1833_, v_inst_1834_, v_deferred_1835_, v_inst_1836_, v_toBind_1837_, v_getEnv_1838_, v_____do__lift_1839_);
lean_dec_ref(v_____do__lift_1839_);
return v_res_1841_;
}
}
static lean_object* _init_l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = ((lean_object*)(l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__0));
v___x_1844_ = l_Lean_stringToMessageData(v___x_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__3(lean_object* v_inst_1845_, lean_object* v_inst_1846_, lean_object* v_docs_1847_, lean_object* v_deferred_1848_, lean_object* v_inst_1849_, lean_object* v_toBind_1850_, lean_object* v_getEnv_1851_, lean_object* v_____do__lift_1852_){
_start:
{
lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = l_Lean_getMainModuleDoc(v_____do__lift_1852_);
v___x_1854_ = l_Lean_PersistentArray_isEmpty___redArg(v___x_1853_);
lean_dec_ref(v___x_1853_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v___x_1856_; 
lean_dec(v_getEnv_1851_);
lean_dec(v_toBind_1850_);
lean_dec_ref(v_inst_1849_);
lean_dec_ref(v_deferred_1848_);
lean_dec_ref(v_docs_1847_);
v___x_1855_ = lean_obj_once(&l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1, &l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1_once, _init_l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1);
v___x_1856_ = l_Lean_throwError___redArg(v_inst_1845_, v_inst_1846_, v___x_1855_);
return v___x_1856_;
}
else
{
lean_object* v___x_1857_; lean_object* v___f_1858_; lean_object* v___x_1859_; 
v___x_1857_ = lean_box(v___x_1854_);
lean_inc(v_getEnv_1851_);
lean_inc(v_toBind_1850_);
v___f_1858_ = lean_alloc_closure((void*)(l_Lean_addVersoModDocStringCore___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_1858_, 0, v___x_1857_);
lean_closure_set(v___f_1858_, 1, v_docs_1847_);
lean_closure_set(v___f_1858_, 2, v_inst_1845_);
lean_closure_set(v___f_1858_, 3, v_inst_1846_);
lean_closure_set(v___f_1858_, 4, v_deferred_1848_);
lean_closure_set(v___f_1858_, 5, v_inst_1849_);
lean_closure_set(v___f_1858_, 6, v_toBind_1850_);
lean_closure_set(v___f_1858_, 7, v_getEnv_1851_);
v___x_1859_ = lean_apply_4(v_toBind_1850_, lean_box(0), lean_box(0), v_getEnv_1851_, v___f_1858_);
return v___x_1859_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg___lam__3___boxed(lean_object* v_inst_1860_, lean_object* v_inst_1861_, lean_object* v_docs_1862_, lean_object* v_deferred_1863_, lean_object* v_inst_1864_, lean_object* v_toBind_1865_, lean_object* v_getEnv_1866_, lean_object* v_____do__lift_1867_){
_start:
{
lean_object* v_res_1868_; 
v_res_1868_ = l_Lean_addVersoModDocStringCore___redArg___lam__3(v_inst_1860_, v_inst_1861_, v_docs_1862_, v_deferred_1863_, v_inst_1864_, v_toBind_1865_, v_getEnv_1866_, v_____do__lift_1867_);
lean_dec_ref(v_____do__lift_1867_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___redArg(lean_object* v_inst_1869_, lean_object* v_inst_1870_, lean_object* v_inst_1871_, lean_object* v_docs_1872_, lean_object* v_deferred_1873_){
_start:
{
lean_object* v_toBind_1874_; lean_object* v_getEnv_1875_; lean_object* v___f_1876_; lean_object* v___x_1877_; 
v_toBind_1874_ = lean_ctor_get(v_inst_1869_, 1);
lean_inc_n(v_toBind_1874_, 2);
v_getEnv_1875_ = lean_ctor_get(v_inst_1870_, 0);
lean_inc_n(v_getEnv_1875_, 2);
v___f_1876_ = lean_alloc_closure((void*)(l_Lean_addVersoModDocStringCore___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1876_, 0, v_inst_1869_);
lean_closure_set(v___f_1876_, 1, v_inst_1871_);
lean_closure_set(v___f_1876_, 2, v_docs_1872_);
lean_closure_set(v___f_1876_, 3, v_deferred_1873_);
lean_closure_set(v___f_1876_, 4, v_inst_1870_);
lean_closure_set(v___f_1876_, 5, v_toBind_1874_);
lean_closure_set(v___f_1876_, 6, v_getEnv_1875_);
v___x_1877_ = lean_apply_4(v_toBind_1874_, lean_box(0), lean_box(0), v_getEnv_1875_, v___f_1876_);
return v___x_1877_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore(lean_object* v_m_1878_, lean_object* v_inst_1879_, lean_object* v_inst_1880_, lean_object* v_inst_1881_, lean_object* v_inst_1882_, lean_object* v_docs_1883_, lean_object* v_deferred_1884_){
_start:
{
lean_object* v___x_1885_; 
v___x_1885_ = l_Lean_addVersoModDocStringCore___redArg(v_inst_1879_, v_inst_1880_, v_inst_1882_, v_docs_1883_, v_deferred_1884_);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___boxed(lean_object* v_m_1886_, lean_object* v_inst_1887_, lean_object* v_inst_1888_, lean_object* v_inst_1889_, lean_object* v_inst_1890_, lean_object* v_docs_1891_, lean_object* v_deferred_1892_){
_start:
{
lean_object* v_res_1893_; 
v_res_1893_ = l_Lean_addVersoModDocStringCore(v_m_1886_, v_inst_1887_, v_inst_1888_, v_inst_1889_, v_inst_1890_, v_docs_1891_, v_deferred_1892_);
lean_dec(v_inst_1889_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6(lean_object* v_x_1901_, lean_object* v_x_1902_){
_start:
{
if (!lean_is_scalar(v_x_1902_))
{
lean_object* v_head_1903_; lean_object* v_tail_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1926_; 
v_head_1903_ = lean_ctor_get(v_x_1902_, 0);
v_tail_1904_ = lean_ctor_get(v_x_1902_, 1);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_x_1902_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1906_ = v_x_1902_;
v_isShared_1907_ = v_isSharedCheck_1926_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_tail_1904_);
lean_inc(v_head_1903_);
lean_dec(v_x_1902_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1926_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v_before_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1924_; 
v_before_1908_ = lean_ctor_get(v_head_1903_, 0);
v_isSharedCheck_1924_ = !lean_is_exclusive(v_head_1903_);
if (v_isSharedCheck_1924_ == 0)
{
lean_object* v_unused_1925_; 
v_unused_1925_ = lean_ctor_get(v_head_1903_, 1);
lean_dec(v_unused_1925_);
v___x_1910_ = v_head_1903_;
v_isShared_1911_ = v_isSharedCheck_1924_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_before_1908_);
lean_dec(v_head_1903_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1924_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1912_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__0));
if (v_isShared_1911_ == 0)
{
lean_ctor_set_tag(v___x_1910_, 8);
lean_ctor_set(v___x_1910_, 1, v___x_1912_);
lean_ctor_set(v___x_1910_, 0, v_x_1901_);
v___x_1914_ = v___x_1910_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v_x_1901_);
lean_ctor_set(v_reuseFailAlloc_1923_, 1, v___x_1912_);
v___x_1914_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
lean_object* v___x_1915_; lean_object* v___x_1917_; 
v___x_1915_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__3));
if (v_isShared_1907_ == 0)
{
lean_ctor_set_tag(v___x_1906_, 8);
lean_ctor_set(v___x_1906_, 1, v___x_1915_);
lean_ctor_set(v___x_1906_, 0, v___x_1914_);
v___x_1917_ = v___x_1906_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v___x_1915_);
v___x_1917_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1918_ = l_Lean_MessageData_ofSyntax(v_before_1908_);
v___x_1919_ = l_Lean_indentD(v___x_1918_);
v___x_1920_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1917_);
lean_ctor_set(v___x_1920_, 1, v___x_1919_);
v_x_1901_ = v___x_1920_;
v_x_1902_ = v_tail_1904_;
goto _start;
}
}
}
}
}
else
{
return v_x_1901_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg(lean_object* v_msgData_1932_, lean_object* v_macroStack_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; uint8_t v___x_1938_; 
v___x_1936_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1934_);
v___x_1937_ = l_Lean_Elab_pp_macroStack;
v___x_1938_ = l_Lean_Option_get___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__4(v___x_1936_, v___x_1937_);
lean_dec_ref(v___x_1936_);
if (v___x_1938_ == 0)
{
uint8_t v_tag_1939_; 
lean_dec(v_macroStack_1933_);
v_tag_1939_ = 0;
struct lean_results_1 _res = {v_msgData_1932_, v_tag_1939_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1933_))
{
lean_object* v_head_1941_; lean_object* v_after_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1957_; 
v_head_1941_ = lean_ctor_get(v_macroStack_1933_, 0);
lean_inc(v_head_1941_);
v_after_1942_ = lean_ctor_get(v_head_1941_, 1);
v_isSharedCheck_1957_ = !lean_is_exclusive(v_head_1941_);
if (v_isSharedCheck_1957_ == 0)
{
lean_object* v_unused_1958_; 
v_unused_1958_ = lean_ctor_get(v_head_1941_, 0);
lean_dec(v_unused_1958_);
v___x_1944_ = v_head_1941_;
v_isShared_1945_ = v_isSharedCheck_1957_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_after_1942_);
lean_dec(v_head_1941_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1957_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v___x_1946_; lean_object* v___x_1948_; 
v___x_1946_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6___closed__0));
if (v_isShared_1945_ == 0)
{
lean_ctor_set_tag(v___x_1944_, 8);
lean_ctor_set(v___x_1944_, 1, v___x_1946_);
lean_ctor_set(v___x_1944_, 0, v_msgData_1932_);
v___x_1948_ = v___x_1944_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_msgData_1932_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___x_1946_);
v___x_1948_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v_msgData_1953_; lean_object* v___x_1954_; uint8_t v_tag_1955_; 
v___x_1949_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___closed__2));
v___x_1950_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1948_);
lean_ctor_set(v___x_1950_, 1, v___x_1949_);
v___x_1951_ = l_Lean_MessageData_ofSyntax(v_after_1942_);
v___x_1952_ = l_Lean_indentD(v___x_1951_);
v_msgData_1953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1953_, 0, v___x_1950_);
lean_ctor_set(v_msgData_1953_, 1, v___x_1952_);
v___x_1954_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4_spec__6(v_msgData_1953_, v_macroStack_1933_);
v_tag_1955_ = 0;
struct lean_results_1 _res = {v___x_1954_, v_tag_1955_};
return _res;
}
}
}
else
{
uint8_t v_tag_1940_; 
v_tag_1940_ = 0;
struct lean_results_1 _res = {v_msgData_1932_, v_tag_1940_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg___boxed(lean_object* v_msgData_1959_, lean_object* v_macroStack_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_){
_start:
{
lean_object* v_res_1963_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg(v_msgData_1959_, v_macroStack_1960_, v___y_1961_);
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
lean_dec_ref(v___y_1961_);
return v_res_1963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(lean_object* v_msg_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_){
_start:
{
lean_object* v_ref_1972_; lean_object* v_macroStack_1973_; lean_object* v___x_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; lean_object* v___y_1977_; uint8_t v___y_1978_; lean_object* v___x_1979_; uint8_t v_tag_1980_; 
v_ref_1972_ = lean_ctor_get(v___y_1969_, 2);
v_macroStack_1973_ = lean_ctor_get(v___y_1965_, 1);
v___x_1974_ = l_Lean_Elab_getBetterRef(v_ref_1972_, v_macroStack_1973_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2_spec__3(v_msg_1964_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
lean_inc(v_macroStack_1973_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg(v___y_1975_, v_macroStack_1973_, v___y_1969_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
v___x_1979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1974_);
lean_ctor_set(v___x_1979_, 1, v___y_1977_);
v_tag_1980_ = 1;
struct lean_results_1 _res = {v___x_1979_, v_tag_1980_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg___boxed(lean_object* v_msg_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v_msg_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
return v_res_1989_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1990_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0);
v___x_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_1993_; 
v___x_1993_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___closed__0);
return v___x_1993_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_1994_){
_start:
{
lean_object* v_res_1995_; 
v_res_1995_ = l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg();
return v_res_1995_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1996_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0);
v___x_1997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1997_, 0, v___x_1996_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_1999_; 
v___x_1999_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___closed__0);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg();
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2___lam__0(lean_object* v_addEntryFn_2002_, lean_object* v___x_2003_, lean_object* v_s_2004_){
_start:
{
lean_object* v_importedEntries_2005_; lean_object* v_state_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2014_; 
v_importedEntries_2005_ = lean_ctor_get(v_s_2004_, 0);
v_state_2006_ = lean_ctor_get(v_s_2004_, 1);
v_isSharedCheck_2014_ = !lean_is_exclusive(v_s_2004_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_2008_ = v_s_2004_;
v_isShared_2009_ = v_isSharedCheck_2014_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_state_2006_);
lean_inc(v_importedEntries_2005_);
lean_dec(v_s_2004_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2014_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v_state_2010_; lean_object* v___x_2012_; 
v_state_2010_ = lean_apply_2(v_addEntryFn_2002_, v_state_2006_, v___x_2003_);
if (v_isShared_2009_ == 0)
{
lean_ctor_set(v___x_2008_, 1, v_state_2010_);
v___x_2012_ = v___x_2008_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_importedEntries_2005_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_state_2010_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2(lean_object* v_declName_2015_, lean_object* v_as_2016_, size_t v_i_2017_, size_t v_stop_2018_, lean_object* v_b_2019_){
_start:
{
lean_object* v___y_2021_; uint8_t v___x_2025_; 
v___x_2025_ = lean_usize_dec_eq(v_i_2017_, v_stop_2018_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2026_; lean_object* v_index_2027_; lean_object* v_sourceString_2028_; lean_object* v_imports_2029_; lean_object* v_currNamespace_2030_; lean_object* v_openDecls_2031_; lean_object* v_options_2032_; lean_object* v_check_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2052_; 
v___x_2026_ = lean_array_uget(v_as_2016_, v_i_2017_);
v_index_2027_ = lean_ctor_get(v___x_2026_, 1);
v_sourceString_2028_ = lean_ctor_get(v___x_2026_, 2);
v_imports_2029_ = lean_ctor_get(v___x_2026_, 3);
v_currNamespace_2030_ = lean_ctor_get(v___x_2026_, 4);
v_openDecls_2031_ = lean_ctor_get(v___x_2026_, 5);
v_options_2032_ = lean_ctor_get(v___x_2026_, 6);
v_check_2033_ = lean_ctor_get(v___x_2026_, 7);
v_isSharedCheck_2052_ = !lean_is_exclusive(v___x_2026_);
if (v_isSharedCheck_2052_ == 0)
{
lean_object* v_unused_2053_; 
v_unused_2053_ = lean_ctor_get(v___x_2026_, 0);
lean_dec(v_unused_2053_);
v___x_2035_ = v___x_2026_;
v_isShared_2036_ = v_isSharedCheck_2052_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_check_2033_);
lean_inc(v_options_2032_);
lean_inc(v_openDecls_2031_);
lean_inc(v_currNamespace_2030_);
lean_inc(v_imports_2029_);
lean_inc(v_sourceString_2028_);
lean_inc(v_index_2027_);
lean_dec(v___x_2026_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2052_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2037_; lean_object* v_toEnvExtension_2038_; lean_object* v_addEntryFn_2039_; lean_object* v_asyncMode_2040_; uint8_t v_logWrites_2041_; lean_object* v___x_2042_; lean_object* v___x_2044_; 
v___x_2037_ = l_Lean_Doc_deferredCheckExt;
v_toEnvExtension_2038_ = lean_ctor_get(v___x_2037_, 0);
v_addEntryFn_2039_ = lean_ctor_get(v___x_2037_, 3);
v_asyncMode_2040_ = lean_ctor_get(v_toEnvExtension_2038_, 2);
v_logWrites_2041_ = lean_ctor_get_uint8(v_toEnvExtension_2038_, sizeof(void*)*6);
lean_inc(v_declName_2015_);
v___x_2042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2042_, 0, v_declName_2015_);
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 0, v___x_2042_);
v___x_2044_ = v___x_2035_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2051_, 1, v_index_2027_);
lean_ctor_set(v_reuseFailAlloc_2051_, 2, v_sourceString_2028_);
lean_ctor_set(v_reuseFailAlloc_2051_, 3, v_imports_2029_);
lean_ctor_set(v_reuseFailAlloc_2051_, 4, v_currNamespace_2030_);
lean_ctor_set(v_reuseFailAlloc_2051_, 5, v_openDecls_2031_);
lean_ctor_set(v_reuseFailAlloc_2051_, 6, v_options_2032_);
lean_ctor_set(v_reuseFailAlloc_2051_, 7, v_check_2033_);
v___x_2044_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
lean_object* v___f_2045_; lean_object* v___x_2046_; uint8_t v___x_2047_; 
lean_inc(v_addEntryFn_2039_);
v___f_2045_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2___lam__0), 3, 2);
lean_closure_set(v___f_2045_, 0, v_addEntryFn_2039_);
lean_closure_set(v___f_2045_, 1, v___x_2044_);
v___x_2046_ = lean_box(0);
v___x_2047_ = 1;
if (v_logWrites_2041_ == 0)
{
lean_object* v___x_2048_; 
lean_inc_ref(v_toEnvExtension_2038_);
v___x_2048_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2038_, v_b_2019_, v___f_2045_, v_asyncMode_2040_, v___x_2046_, v___x_2047_);
v___y_2021_ = v___x_2048_;
goto v___jp_2020_;
}
else
{
lean_object* v___x_2049_; lean_object* v___x_2050_; 
lean_inc_ref_n(v_toEnvExtension_2038_, 2);
v___x_2049_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2038_, v_b_2019_);
lean_dec_ref(v_b_2019_);
v___x_2050_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2038_, v___x_2049_, v___f_2045_, v_asyncMode_2040_, v___x_2046_, v___x_2047_);
v___y_2021_ = v___x_2050_;
goto v___jp_2020_;
}
}
}
}
else
{
lean_dec(v_declName_2015_);
return v_b_2019_;
}
v___jp_2020_:
{
size_t v___x_2022_; size_t v___x_2023_; 
v___x_2022_ = ((size_t)1ULL);
v___x_2023_ = lean_usize_add(v_i_2017_, v___x_2022_);
v_i_2017_ = v___x_2023_;
v_b_2019_ = v___y_2021_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2___boxed(lean_object* v_declName_2054_, lean_object* v_as_2055_, lean_object* v_i_2056_, lean_object* v_stop_2057_, lean_object* v_b_2058_){
_start:
{
size_t v_i_boxed_2059_; size_t v_stop_boxed_2060_; lean_object* v_res_2061_; 
v_i_boxed_2059_ = lean_unbox_usize(v_i_2056_);
lean_dec(v_i_2056_);
v_stop_boxed_2060_ = lean_unbox_usize(v_stop_2057_);
lean_dec(v_stop_2057_);
v_res_2061_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2(v_declName_2054_, v_as_2055_, v_i_boxed_2059_, v_stop_boxed_2060_, v_b_2058_);
lean_dec_ref(v_as_2055_);
return v_res_2061_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2062_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_parseVersoDocString_spec__0_spec__0___closed__0);
v___x_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
return v___x_2063_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2064_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0);
v___x_2065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2064_);
lean_ctor_set(v___x_2065_, 1, v___x_2064_);
return v___x_2065_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2(void){
_start:
{
lean_object* v___x_2066_; 
v___x_2066_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1___redArg();
return v___x_2066_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2067_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0);
v___x_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2067_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
return v___x_2068_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__4(void){
_start:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; 
v___x_2069_ = lean_unsigned_to_nat(0u);
v___x_2070_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0);
v___x_2071_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2070_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
lean_ctor_set(v___x_2071_, 2, v___x_2069_);
return v___x_2071_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5(void){
_start:
{
lean_object* v___x_2072_; 
v___x_2072_ = l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1___redArg();
return v___x_2072_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__6(void){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5);
v___x_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
lean_ctor_set(v___x_2074_, 1, v___x_2073_);
return v___x_2074_;
}
}
static lean_object* _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7(void){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2075_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5);
v___x_2076_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__6, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__6_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__6);
v___x_2077_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__4, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__4_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__4);
v___x_2078_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__3, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__3_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__3);
v___x_2079_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__0);
v___x_2080_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2);
v___x_2081_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2080_);
lean_ctor_set(v___x_2081_, 1, v___x_2079_);
lean_ctor_set(v___x_2081_, 2, v___x_2078_);
lean_ctor_set(v___x_2081_, 3, v___x_2079_);
lean_ctor_set(v___x_2081_, 4, v___x_2079_);
lean_ctor_set(v___x_2081_, 5, v___x_2079_);
lean_ctor_set(v___x_2081_, 6, v___x_2077_);
lean_ctor_set(v___x_2081_, 7, v___x_2076_);
lean_ctor_set(v___x_2081_, 8, v___x_2075_);
return v___x_2081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0(lean_object* v_declName_2082_, lean_object* v_docs_2083_, lean_object* v_deferred_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_){
_start:
{
lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___y_2095_; lean_object* v___y_2096_; lean_object* v___y_2097_; lean_object* v___y_2098_; lean_object* v___y_2099_; lean_object* v___y_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v___y_2103_; uint8_t v___x_2124_; 
v___x_2124_ = l_Lean_Name_isAnonymous(v_declName_2082_);
if (v___x_2124_ == 0)
{
uint8_t v___x_2125_; lean_object* v___y_2127_; lean_object* v___y_2128_; lean_object* v___x_2147_; lean_object* v_env_2148_; lean_object* v___x_2149_; 
v___x_2125_ = 1;
v___x_2147_ = lean_st_ref_get(v___y_2090_);
v_env_2148_ = lean_ctor_get(v___x_2147_, 0);
lean_inc_ref(v_env_2148_);
lean_dec(v___x_2147_);
v___x_2149_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2148_, v_declName_2082_);
lean_dec_ref(v_env_2148_);
if (!lean_is_scalar(v___x_2149_))
{
lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2164_; 
lean_dec_ref(v_docs_2083_);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___x_2149_);
if (v_isSharedCheck_2164_ == 0)
{
lean_object* v_unused_2165_; 
v_unused_2165_ = lean_ctor_get(v___x_2149_, 0);
lean_dec(v_unused_2165_);
v___x_2151_ = v___x_2149_;
v_isShared_2152_ = v_isSharedCheck_2164_;
goto v_resetjp_2150_;
}
else
{
lean_dec(v___x_2149_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2164_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2159_; 
v___x_2153_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0));
v___x_2154_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_2082_, v___x_2125_);
v___x_2155_ = lean_string_append(v___x_2153_, v___x_2154_);
lean_dec_ref(v___x_2154_);
v___x_2156_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1));
v___x_2157_ = lean_string_append(v___x_2155_, v___x_2156_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set_tag(v___x_2151_, 3);
lean_ctor_set(v___x_2151_, 0, v___x_2157_);
v___x_2159_ = v___x_2151_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v___x_2157_);
v___x_2159_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
lean_object* v___x_2160_; 
v___x_2160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_2160_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_);
}
}
}
else
{
v___y_2127_ = v___y_2088_;
v___y_2128_ = v___y_2090_;
goto v___jp_2126_;
}
v___jp_2126_:
{
lean_object* v___x_2129_; lean_object* v_env_2130_; lean_object* v_nextMacroScope_2131_; lean_object* v_ngen_2132_; lean_object* v_auxDeclNGen_2133_; lean_object* v_traceState_2134_; lean_object* v_recordedDeps_2135_; lean_object* v_messages_2136_; lean_object* v_infoState_2137_; lean_object* v_snapshotTasks_2138_; lean_object* v___x_2139_; lean_object* v_env_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; uint8_t v___x_2143_; 
v___x_2129_ = lean_st_ref_take(v___y_2128_);
v_env_2130_ = lean_ctor_get(v___x_2129_, 0);
lean_inc_ref(v_env_2130_);
v_nextMacroScope_2131_ = lean_ctor_get(v___x_2129_, 1);
lean_inc(v_nextMacroScope_2131_);
v_ngen_2132_ = lean_ctor_get(v___x_2129_, 2);
lean_inc_ref(v_ngen_2132_);
v_auxDeclNGen_2133_ = lean_ctor_get(v___x_2129_, 3);
lean_inc_ref(v_auxDeclNGen_2133_);
v_traceState_2134_ = lean_ctor_get(v___x_2129_, 4);
lean_inc_ref(v_traceState_2134_);
v_recordedDeps_2135_ = lean_ctor_get(v___x_2129_, 6);
lean_inc_ref(v_recordedDeps_2135_);
v_messages_2136_ = lean_ctor_get(v___x_2129_, 7);
lean_inc_ref(v_messages_2136_);
v_infoState_2137_ = lean_ctor_get(v___x_2129_, 8);
lean_inc_ref(v_infoState_2137_);
v_snapshotTasks_2138_ = lean_ctor_get(v___x_2129_, 9);
lean_inc_ref(v_snapshotTasks_2138_);
lean_dec(v___x_2129_);
v___x_2139_ = l_Lean_versoDocStringExt;
lean_inc(v_declName_2082_);
v_env_2140_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2139_, v_env_2130_, v_declName_2082_, v_docs_2083_, v___x_2125_);
v___x_2141_ = lean_unsigned_to_nat(0u);
v___x_2142_ = lean_array_get_size(v_deferred_2084_);
v___x_2143_ = lean_nat_dec_lt(v___x_2141_, v___x_2142_);
if (v___x_2143_ == 0)
{
lean_dec(v_declName_2082_);
v___y_2093_ = v_traceState_2134_;
v___y_2094_ = v_auxDeclNGen_2133_;
v___y_2095_ = v___y_2127_;
v___y_2096_ = v_recordedDeps_2135_;
v___y_2097_ = v_ngen_2132_;
v___y_2098_ = v_messages_2136_;
v___y_2099_ = v_snapshotTasks_2138_;
v___y_2100_ = v_nextMacroScope_2131_;
v___y_2101_ = v___y_2128_;
v___y_2102_ = v_infoState_2137_;
v___y_2103_ = v_env_2140_;
goto v___jp_2092_;
}
else
{
size_t v___x_2144_; size_t v___x_2145_; lean_object* v___x_2146_; 
v___x_2144_ = ((size_t)0ULL);
v___x_2145_ = lean_usize_of_nat(v___x_2142_);
v___x_2146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2(v_declName_2082_, v_deferred_2084_, v___x_2144_, v___x_2145_, v_env_2140_);
v___y_2093_ = v_traceState_2134_;
v___y_2094_ = v_auxDeclNGen_2133_;
v___y_2095_ = v___y_2127_;
v___y_2096_ = v_recordedDeps_2135_;
v___y_2097_ = v_ngen_2132_;
v___y_2098_ = v_messages_2136_;
v___y_2099_ = v_snapshotTasks_2138_;
v___y_2100_ = v_nextMacroScope_2131_;
v___y_2101_ = v___y_2128_;
v___y_2102_ = v_infoState_2137_;
v___y_2103_ = v___x_2146_;
goto v___jp_2092_;
}
}
}
else
{
lean_object* v___x_2166_; uint8_t v_tag_2167_; 
lean_dec_ref(v_docs_2083_);
lean_dec(v_declName_2082_);
v___x_2166_ = lean_box(0);
v_tag_2167_ = 0;
struct lean_results_1 _res = {v___x_2166_, v_tag_2167_};
return _res;
}
v___jp_2092_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v_mctx_2108_; lean_object* v_zetaDeltaFVarIds_2109_; lean_object* v_postponed_2110_; lean_object* v_diag_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2122_; 
v___x_2104_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1);
v___x_2105_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2105_, 0, v___y_2103_);
lean_ctor_set(v___x_2105_, 1, v___y_2100_);
lean_ctor_set(v___x_2105_, 2, v___y_2097_);
lean_ctor_set(v___x_2105_, 3, v___y_2094_);
lean_ctor_set(v___x_2105_, 4, v___y_2093_);
lean_ctor_set(v___x_2105_, 5, v___x_2104_);
lean_ctor_set(v___x_2105_, 6, v___y_2096_);
lean_ctor_set(v___x_2105_, 7, v___y_2098_);
lean_ctor_set(v___x_2105_, 8, v___y_2102_);
lean_ctor_set(v___x_2105_, 9, v___y_2099_);
v___x_2106_ = lean_st_ref_put(v___y_2101_, v___x_2105_);
v___x_2107_ = lean_st_ref_take(v___y_2095_);
v_mctx_2108_ = lean_ctor_get(v___x_2107_, 0);
v_zetaDeltaFVarIds_2109_ = lean_ctor_get(v___x_2107_, 2);
v_postponed_2110_ = lean_ctor_get(v___x_2107_, 3);
v_diag_2111_ = lean_ctor_get(v___x_2107_, 4);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2107_);
if (v_isSharedCheck_2122_ == 0)
{
lean_object* v_unused_2123_; 
v_unused_2123_ = lean_ctor_get(v___x_2107_, 1);
lean_dec(v_unused_2123_);
v___x_2113_ = v___x_2107_;
v_isShared_2114_ = v_isSharedCheck_2122_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_diag_2111_);
lean_inc(v_postponed_2110_);
lean_inc(v_zetaDeltaFVarIds_2109_);
lean_inc(v_mctx_2108_);
lean_dec(v___x_2107_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2122_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2115_ = lean_box(0);
v___x_2116_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v___x_2116_);
v___x_2118_ = v___x_2113_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_mctx_2108_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v_zetaDeltaFVarIds_2109_);
lean_ctor_set(v_reuseFailAlloc_2121_, 3, v_postponed_2110_);
lean_ctor_set(v_reuseFailAlloc_2121_, 4, v_diag_2111_);
v___x_2118_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2119_; uint8_t v_tag_2120_; 
v___x_2119_ = lean_st_ref_put(v___y_2095_, v___x_2118_);
v_tag_2120_ = 0;
struct lean_results_1 _res = {v___x_2115_, v_tag_2120_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___boxed(lean_object* v_declName_2168_, lean_object* v_docs_2169_, lean_object* v_deferred_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
lean_object* v_res_2178_; 
{
struct lean_results_1 _res = l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0(v_declName_2168_, v_docs_2169_, v_deferred_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
v_res_2178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2178_, 0, _res.v0);
}
lean_dec(v___y_2176_);
lean_dec_ref(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec_ref(v_deferred_2170_);
return v_res_2178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoDocString(lean_object* v_declName_2179_, lean_object* v_binders_2180_, lean_object* v_docComment_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_){
_start:
{
lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___x_2203_; lean_object* v_env_2204_; lean_object* v___x_2205_; 
v___x_2203_ = lean_st_ref_get(v_a_2187_);
v_env_2204_ = lean_ctor_get(v___x_2203_, 0);
lean_inc_ref(v_env_2204_);
lean_dec(v___x_2203_);
v___x_2205_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2204_, v_declName_2179_);
lean_dec_ref(v_env_2204_);
if (!lean_is_scalar(v___x_2205_))
{
lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2221_; 
lean_dec(v_binders_2180_);
v_isSharedCheck_2221_ = !lean_is_exclusive(v___x_2205_);
if (v_isSharedCheck_2221_ == 0)
{
lean_object* v_unused_2222_; 
v_unused_2222_ = lean_ctor_get(v___x_2205_, 0);
lean_dec(v_unused_2222_);
v___x_2207_ = v___x_2205_;
v_isShared_2208_ = v_isSharedCheck_2221_;
goto v_resetjp_2206_;
}
else
{
lean_dec(v___x_2205_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2221_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2209_; uint8_t v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2216_; 
v___x_2209_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0));
v___x_2210_ = 1;
v___x_2211_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_2179_, v___x_2210_);
v___x_2212_ = lean_string_append(v___x_2209_, v___x_2211_);
lean_dec_ref(v___x_2211_);
v___x_2213_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1));
v___x_2214_ = lean_string_append(v___x_2212_, v___x_2213_);
if (v_isShared_2208_ == 0)
{
lean_ctor_set_tag(v___x_2207_, 3);
lean_ctor_set(v___x_2207_, 0, v___x_2214_);
v___x_2216_ = v___x_2207_;
goto v_reusejp_2215_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v___x_2214_);
v___x_2216_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2215_;
}
v_reusejp_2215_:
{
lean_object* v___x_2217_; 
v___x_2217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_2217_, v_a_2182_, v_a_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_);
}
}
}
else
{
v___y_2190_ = v_a_2182_;
v___y_2191_ = v_a_2183_;
v___y_2192_ = v_a_2184_;
v___y_2193_ = v_a_2185_;
v___y_2194_ = v_a_2186_;
v___y_2195_ = v_a_2187_;
goto v___jp_2189_;
}
v___jp_2189_:
{
lean_object* v___y_2196_; uint8_t v___y_2197_; 
lean_inc(v_declName_2179_);
{
struct lean_results_1 _res = l_Lean_versoDocString(v_declName_2179_, v_binders_2180_, v_docComment_2181_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
v___y_2196_ = _res.v0;
v___y_2197_ = _res.v1;
}
if (v___y_2197_ == 0)
{
lean_object* v_toVersoDocString_2198_; lean_object* v_deferredChecks_2199_; lean_object* v___y_2200_; uint8_t v___y_2201_; 
v_toVersoDocString_2198_ = lean_ctor_get(v___y_2196_, 0);
lean_inc_ref(v_toVersoDocString_2198_);
v_deferredChecks_2199_ = lean_ctor_get(v___y_2196_, 1);
lean_inc_ref(v_deferredChecks_2199_);
lean_dec(v___y_2196_);
{
struct lean_results_1 _res = l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0(v_declName_2179_, v_toVersoDocString_2198_, v_deferredChecks_2199_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
v___y_2200_ = _res.v0;
v___y_2201_ = _res.v1;
}
lean_dec_ref(v_deferredChecks_2199_);
struct lean_results_1 _res = {v___y_2200_, v___y_2201_};
return _res;
}
else
{
uint8_t v_tag_2202_; 
lean_dec(v_declName_2179_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2196_, v_tag_2202_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocString___boxed(lean_object* v_declName_2223_, lean_object* v_binders_2224_, lean_object* v_docComment_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_){
_start:
{
lean_object* v_res_2233_; 
{
struct lean_results_1 _res = l_Lean_addVersoDocString(v_declName_2223_, v_binders_2224_, v_docComment_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_);
v_res_2233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2233_, 0, _res.v0);
}
lean_dec(v_a_2231_);
lean_dec_ref(v_a_2230_);
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_a_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_docComment_2225_);
return v_res_2233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__1(lean_object* v_00_u03b2_2234_){
_start:
{
lean_object* v___x_2235_; 
v___x_2235_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__5);
return v___x_2235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_addVersoDocString_spec__1(lean_object* v_00_u03b1_2236_, lean_object* v_msg_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v_msg_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___boxed(lean_object* v_00_u03b1_2247_, lean_object* v_msg_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_){
_start:
{
lean_object* v_res_2256_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_addVersoDocString_spec__1(v_00_u03b1_2247_, v_msg_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v_res_2256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2256_, 0, _res.v0);
}
lean_dec(v___y_2254_);
lean_dec_ref(v___y_2253_);
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2257_){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2);
return v___x_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_2260_; 
v___x_2260_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2);
return v___x_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_2261_){
_start:
{
lean_object* v_res_2262_; 
v_res_2262_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0___redArg();
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__0(lean_object* v_00_u03b2_2263_){
_start:
{
lean_object* v___x_2264_; 
v___x_2264_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__2);
return v___x_2264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4(lean_object* v_msgData_2265_, lean_object* v_macroStack_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___redArg(v_msgData_2265_, v_macroStack_2266_, v___y_2271_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4___boxed(lean_object* v_msgData_2276_, lean_object* v_macroStack_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v_res_2285_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_addVersoDocString_spec__1_spec__4(v_msgData_2276_, v_macroStack_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_);
v_res_2285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2285_, 0, _res.v0);
}
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
return v_res_2285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoDocStringFromString(lean_object* v_declName_2286_, lean_object* v_docComment_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_){
_start:
{
lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___x_2309_; lean_object* v_env_2310_; lean_object* v___x_2311_; 
v___x_2309_ = lean_st_ref_get(v_a_2293_);
v_env_2310_ = lean_ctor_get(v___x_2309_, 0);
lean_inc_ref(v_env_2310_);
lean_dec(v___x_2309_);
v___x_2311_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2310_, v_declName_2286_);
lean_dec_ref(v_env_2310_);
if (!lean_is_scalar(v___x_2311_))
{
lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2327_; 
lean_dec_ref(v_docComment_2287_);
v_isSharedCheck_2327_ = !lean_is_exclusive(v___x_2311_);
if (v_isSharedCheck_2327_ == 0)
{
lean_object* v_unused_2328_; 
v_unused_2328_ = lean_ctor_get(v___x_2311_, 0);
lean_dec(v_unused_2328_);
v___x_2313_ = v___x_2311_;
v_isShared_2314_ = v_isSharedCheck_2327_;
goto v_resetjp_2312_;
}
else
{
lean_dec(v___x_2311_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2327_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2315_; uint8_t v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2322_; 
v___x_2315_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__0));
v___x_2316_ = 1;
v___x_2317_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_2286_, v___x_2316_);
v___x_2318_ = lean_string_append(v___x_2315_, v___x_2317_);
lean_dec_ref(v___x_2317_);
v___x_2319_ = ((lean_object*)(l_Lean_addVersoDocStringCore___redArg___lam__4___closed__1));
v___x_2320_ = lean_string_append(v___x_2318_, v___x_2319_);
if (v_isShared_2314_ == 0)
{
lean_ctor_set_tag(v___x_2313_, 3);
lean_ctor_set(v___x_2313_, 0, v___x_2320_);
v___x_2322_ = v___x_2313_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v___x_2320_);
v___x_2322_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
lean_object* v___x_2323_; 
v___x_2323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_2323_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_);
}
}
}
else
{
v___y_2296_ = v_a_2288_;
v___y_2297_ = v_a_2289_;
v___y_2298_ = v_a_2290_;
v___y_2299_ = v_a_2291_;
v___y_2300_ = v_a_2292_;
v___y_2301_ = v_a_2293_;
goto v___jp_2295_;
}
v___jp_2295_:
{
lean_object* v___y_2302_; uint8_t v___y_2303_; 
lean_inc(v_declName_2286_);
{
struct lean_results_1 _res = l_Lean_versoDocStringFromString(v_declName_2286_, v_docComment_2287_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_);
v___y_2302_ = _res.v0;
v___y_2303_ = _res.v1;
}
if (v___y_2303_ == 0)
{
lean_object* v_toVersoDocString_2304_; lean_object* v_deferredChecks_2305_; lean_object* v___y_2306_; uint8_t v___y_2307_; 
v_toVersoDocString_2304_ = lean_ctor_get(v___y_2302_, 0);
lean_inc_ref(v_toVersoDocString_2304_);
v_deferredChecks_2305_ = lean_ctor_get(v___y_2302_, 1);
lean_inc_ref(v_deferredChecks_2305_);
lean_dec(v___y_2302_);
{
struct lean_results_1 _res = l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0(v_declName_2286_, v_toVersoDocString_2304_, v_deferredChecks_2305_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_);
v___y_2306_ = _res.v0;
v___y_2307_ = _res.v1;
}
lean_dec_ref(v_deferredChecks_2305_);
struct lean_results_1 _res = {v___y_2306_, v___y_2307_};
return _res;
}
else
{
uint8_t v_tag_2308_; 
lean_dec(v_declName_2286_);
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___y_2302_, v_tag_2308_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoDocStringFromString___boxed(lean_object* v_declName_2329_, lean_object* v_docComment_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_res_2338_; 
{
struct lean_results_1 _res = l_Lean_addVersoDocStringFromString(v_declName_2329_, v_docComment_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_, v_a_2336_);
v_res_2338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2338_, 0, _res.v0);
}
lean_dec(v_a_2336_);
lean_dec_ref(v_a_2335_);
lean_dec(v_a_2334_);
lean_dec_ref(v_a_2333_);
lean_dec(v_a_2332_);
lean_dec_ref(v_a_2331_);
return v_res_2338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_2339_, lean_object* v_msgData_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
uint8_t v___x_2346_; uint8_t v___x_2347_; 
v___x_2346_ = 2;
v___x_2347_ = 0;
return l_Lean_logAt___at___00__private_Lean_DocString_Add_0__Lean_execVersoBlocks_spec__2___redArg(v_ref_2339_, v_msgData_2340_, v___x_2346_, v___x_2347_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_2350_, lean_object* v_msgData_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v_res_2357_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg(v_ref_2350_, v_msgData_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_);
v_res_2357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2357_, 0, _res.v0);
}
lean_dec(v___y_2355_);
lean_dec_ref(v___y_2354_);
lean_dec(v___y_2353_);
lean_dec_ref(v___y_2352_);
lean_dec(v_ref_2350_);
return v_res_2357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__2(lean_object* v___y_2358_, lean_object* v_str_2359_, lean_object* v_as_2360_, size_t v_sz_2361_, size_t v_i_2362_, lean_object* v_b_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
lean_object* v_a_2372_; uint8_t v___x_2377_; 
v___x_2377_ = lean_usize_dec_lt(v_i_2362_, v_sz_2361_);
if (v___x_2377_ == 0)
{
uint8_t v_tag_2378_; 
v_tag_2378_ = 0;
struct lean_results_1 _res = {v_b_2363_, v_tag_2378_};
return _res;
}
else
{
lean_object* v_a_2379_; lean_object* v_fst_2380_; lean_object* v_snd_2381_; lean_object* v_start_2382_; lean_object* v_stop_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2405_; 
v_a_2379_ = lean_array_uget_borrowed(v_as_2360_, v_i_2362_);
v_fst_2380_ = lean_ctor_get(v_a_2379_, 0);
lean_inc(v_fst_2380_);
v_snd_2381_ = lean_ctor_get(v_a_2379_, 1);
v_start_2382_ = lean_ctor_get(v_fst_2380_, 0);
v_stop_2383_ = lean_ctor_get(v_fst_2380_, 1);
v_isSharedCheck_2405_ = !lean_is_exclusive(v_fst_2380_);
if (v_isSharedCheck_2405_ == 0)
{
v___x_2385_ = v_fst_2380_;
v_isShared_2386_ = v_isSharedCheck_2405_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_stop_2383_);
lean_inc(v_start_2382_);
lean_dec(v_fst_2380_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2405_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v___x_2387_; 
v___x_2387_ = lean_box(0);
if (lean_obj_tag(v___y_2358_) == 1)
{
lean_object* v_val_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; uint8_t v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2395_; 
v_val_2388_ = lean_ctor_get(v___y_2358_, 0);
v___x_2389_ = lean_nat_add(v_val_2388_, v_start_2382_);
v___x_2390_ = lean_nat_add(v_val_2388_, v_stop_2383_);
v___x_2391_ = 0;
v___x_2392_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_2392_, 0, v___x_2389_);
lean_ctor_set(v___x_2392_, 1, v___x_2390_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*2, v___x_2391_);
v___x_2393_ = lean_string_utf8_extract(v_str_2359_, v_start_2382_, v_stop_2383_);
lean_dec(v_stop_2383_);
lean_dec(v_start_2382_);
if (v_isShared_2386_ == 0)
{
lean_ctor_set_tag(v___x_2385_, 2);
lean_ctor_set(v___x_2385_, 1, v___x_2393_);
lean_ctor_set(v___x_2385_, 0, v___x_2392_);
v___x_2395_ = v___x_2385_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2392_);
lean_ctor_set(v_reuseFailAlloc_2400_, 1, v___x_2393_);
v___x_2395_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___y_2398_; uint8_t v___y_2399_; 
lean_inc(v_snd_2381_);
v___x_2396_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2396_, 0, v_snd_2381_);
v___x_2397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg(v___x_2395_, v___x_2397_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
lean_dec_ref(v___x_2395_);
if (v___y_2399_ == 0)
{
lean_dec(v___y_2398_);
v_a_2372_ = v___x_2387_;
goto v___jp_2371_;
}
else
{
struct lean_results_1 _res = {v___y_2398_, v___y_2399_};
return _res;
}
}
}
else
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___y_2403_; uint8_t v___y_2404_; 
lean_del_object(v___x_2385_);
lean_dec(v_stop_2383_);
lean_dec(v_start_2382_);
lean_inc(v_snd_2381_);
v___x_2401_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2401_, 0, v_snd_2381_);
v___x_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_versoDocStringOfText_spec__0(v___x_2402_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
if (v___y_2404_ == 0)
{
lean_dec(v___y_2403_);
v_a_2372_ = v___x_2387_;
goto v___jp_2371_;
}
else
{
struct lean_results_1 _res = {v___y_2403_, v___y_2404_};
return _res;
}
}
}
}
v___jp_2371_:
{
size_t v___x_2373_; size_t v___x_2374_; 
v___x_2373_ = ((size_t)1ULL);
v___x_2374_ = lean_usize_add(v_i_2362_, v___x_2373_);
v_i_2362_ = v___x_2374_;
v_b_2363_ = v_a_2372_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__2___boxed(lean_object* v___y_2406_, lean_object* v_str_2407_, lean_object* v_as_2408_, lean_object* v_sz_2409_, lean_object* v_i_2410_, lean_object* v_b_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
size_t v_sz_boxed_2419_; size_t v_i_boxed_2420_; lean_object* v_res_2421_; 
v_sz_boxed_2419_ = lean_unbox_usize(v_sz_2409_);
lean_dec(v_sz_2409_);
v_i_boxed_2420_ = lean_unbox_usize(v_i_2410_);
lean_dec(v_i_2410_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__2(v___y_2406_, v_str_2407_, v_as_2408_, v_sz_boxed_2419_, v_i_boxed_2420_, v_b_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_);
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
lean_dec(v___y_2417_);
lean_dec_ref(v___y_2416_);
lean_dec(v___y_2415_);
lean_dec_ref(v___y_2414_);
lean_dec(v___y_2413_);
lean_dec_ref(v___y_2412_);
lean_dec_ref(v_as_2408_);
lean_dec_ref(v_str_2407_);
lean_dec(v___y_2406_);
return v_res_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0(lean_object* v_docstring_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_){
_start:
{
lean_object* v_str_2430_; lean_object* v___y_2432_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
v_str_2430_ = l_Lean_TSyntax_getDocString(v_docstring_2422_);
v___x_2441_ = lean_unsigned_to_nat(1u);
v___x_2442_ = l_Lean_Syntax_getArg(v_docstring_2422_, v___x_2441_);
v___x_2443_ = l_Lean_Syntax_getHeadInfo_x3f(v___x_2442_);
lean_dec(v___x_2442_);
if (!lean_is_scalar(v___x_2443_))
{
lean_object* v_val_2445_; uint8_t v___x_2446_; lean_object* v___x_2447_; 
v_val_2445_ = lean_ctor_get(v___x_2443_, 0);
lean_inc(v_val_2445_);
lean_dec_ref_known(v___x_2443_, 1);
v___x_2446_ = 0;
v___x_2447_ = l_Lean_SourceInfo_getPos_x3f(v_val_2445_, v___x_2446_);
lean_dec(v_val_2445_);
v___y_2432_ = v___x_2447_;
goto v___jp_2431_;
}
else
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_box(0);
v___y_2432_ = v___x_2444_;
goto v___jp_2431_;
}
v___jp_2431_:
{
lean_object* v___x_2433_; lean_object* v_fst_2434_; lean_object* v___x_2435_; size_t v_sz_2436_; size_t v___x_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; 
lean_inc_ref(v_str_2430_);
v___x_2433_ = l_Lean_rewriteManualLinksCore(v_str_2430_);
v_fst_2434_ = lean_ctor_get(v___x_2433_, 0);
lean_inc(v_fst_2434_);
lean_dec_ref(v___x_2433_);
v___x_2435_ = lean_box(0);
v_sz_2436_ = lean_array_size(v_fst_2434_);
v___x_2437_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__2(v___y_2432_, v_str_2430_, v_fst_2434_, v_sz_2436_, v___x_2437_, v___x_2435_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
lean_dec(v_fst_2434_);
lean_dec_ref(v_str_2430_);
lean_dec(v___y_2432_);
if (v___y_2439_ == 0)
{
uint8_t v_tag_2440_; 
lean_dec(v___y_2438_);
v_tag_2440_ = 0;
struct lean_results_1 _res = {v___x_2435_, v_tag_2440_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2438_, v___y_2439_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0___boxed(lean_object* v_docstring_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
lean_object* v_res_2456_; 
{
struct lean_results_1 _res = l_Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0(v_docstring_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_);
v_res_2456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2456_, 0, _res.v0);
}
lean_dec(v___y_2454_);
lean_dec_ref(v___y_2453_);
lean_dec(v___y_2452_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
lean_dec(v_docstring_2448_);
return v_res_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg(lean_object* v_ref_2457_, lean_object* v_msg_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_){
_start:
{
lean_object* v_toCold_2466_; lean_object* v_currRecDepth_2467_; lean_object* v_ref_2468_; uint16_t v_optionFlags_2469_; uint8_t v_suppressElabErrors_2470_; uint8_t v_checkDeprecated_2471_; uint8_t v_isRecordingDeps_2472_; lean_object* v_ref_2473_; lean_object* v___x_2474_; lean_object* v___y_2475_; uint8_t v___y_2476_; 
v_toCold_2466_ = lean_ctor_get(v___y_2463_, 0);
v_currRecDepth_2467_ = lean_ctor_get(v___y_2463_, 1);
v_ref_2468_ = lean_ctor_get(v___y_2463_, 2);
v_optionFlags_2469_ = lean_ctor_get_uint16(v___y_2463_, sizeof(void*)*3);
v_suppressElabErrors_2470_ = lean_ctor_get_uint8(v___y_2463_, sizeof(void*)*3 + 2);
v_checkDeprecated_2471_ = lean_ctor_get_uint8(v___y_2463_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2472_ = lean_ctor_get_uint8(v___y_2463_, sizeof(void*)*3 + 4);
v_ref_2473_ = l_Lean_replaceRef(v_ref_2457_, v_ref_2468_);
lean_inc(v_currRecDepth_2467_);
lean_inc_ref(v_toCold_2466_);
v___x_2474_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2474_, 0, v_toCold_2466_);
lean_ctor_set(v___x_2474_, 1, v_currRecDepth_2467_);
lean_ctor_set(v___x_2474_, 2, v_ref_2473_);
lean_ctor_set_uint16(v___x_2474_, sizeof(void*)*3, v_optionFlags_2469_);
lean_ctor_set_uint8(v___x_2474_, sizeof(void*)*3 + 2, v_suppressElabErrors_2470_);
lean_ctor_set_uint8(v___x_2474_, sizeof(void*)*3 + 3, v_checkDeprecated_2471_);
lean_ctor_set_uint8(v___x_2474_, sizeof(void*)*3 + 4, v_isRecordingDeps_2472_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v_msg_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___x_2474_, v___y_2464_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
lean_dec_ref_known(v___x_2474_, 3);
struct lean_results_1 _res = {v___y_2475_, v___y_2476_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_ref_2477_, lean_object* v_msg_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_){
_start:
{
lean_object* v_res_2486_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg(v_ref_2477_, v_msg_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
v_res_2486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2486_, 0, _res.v0);
}
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v_ref_2477_);
return v_res_2486_;
}
}
static lean_object* _init_l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__0));
v___x_2489_ = l_Lean_stringToMessageData(v___x_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1(lean_object* v_stx_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = lean_unsigned_to_nat(1u);
v___x_2507_ = l_Lean_Syntax_getArg(v_stx_2491_, v___x_2506_);
if (lean_obj_tag(v___x_2507_) == 1)
{
lean_object* v_kind_2508_; 
v_kind_2508_ = lean_ctor_get(v___x_2507_, 1);
lean_inc(v_kind_2508_);
if (lean_obj_tag(v_kind_2508_) == 1)
{
lean_object* v_pre_2509_; 
v_pre_2509_ = lean_ctor_get(v_kind_2508_, 0);
lean_inc(v_pre_2509_);
if (lean_obj_tag(v_pre_2509_) == 1)
{
lean_object* v_pre_2510_; 
v_pre_2510_ = lean_ctor_get(v_pre_2509_, 0);
lean_inc(v_pre_2510_);
if (lean_obj_tag(v_pre_2510_) == 1)
{
lean_object* v_pre_2511_; 
v_pre_2511_ = lean_ctor_get(v_pre_2510_, 0);
lean_inc(v_pre_2511_);
if (lean_obj_tag(v_pre_2511_) == 1)
{
lean_object* v_pre_2512_; 
v_pre_2512_ = lean_ctor_get(v_pre_2511_, 0);
if (lean_obj_tag(v_pre_2512_) == 0)
{
lean_object* v_args_2513_; lean_object* v_str_2514_; lean_object* v_str_2515_; lean_object* v_str_2516_; lean_object* v_str_2517_; lean_object* v___x_2518_; uint8_t v___x_2519_; 
v_args_2513_ = lean_ctor_get(v___x_2507_, 2);
lean_inc_ref(v_args_2513_);
lean_dec_ref_known(v___x_2507_, 3);
v_str_2514_ = lean_ctor_get(v_kind_2508_, 1);
lean_inc_ref(v_str_2514_);
lean_dec_ref_known(v_kind_2508_, 2);
v_str_2515_ = lean_ctor_get(v_pre_2509_, 1);
lean_inc_ref(v_str_2515_);
lean_dec_ref_known(v_pre_2509_, 2);
v_str_2516_ = lean_ctor_get(v_pre_2510_, 1);
lean_inc_ref(v_str_2516_);
lean_dec_ref_known(v_pre_2510_, 2);
v_str_2517_ = lean_ctor_get(v_pre_2511_, 1);
lean_inc_ref(v_str_2517_);
lean_dec_ref_known(v_pre_2511_, 2);
v___x_2518_ = ((lean_object*)(l_Lean_versoDocString___closed__0));
v___x_2519_ = lean_string_dec_eq(v_str_2517_, v___x_2518_);
lean_dec_ref(v_str_2517_);
if (v___x_2519_ == 0)
{
lean_dec_ref(v_str_2516_);
lean_dec_ref(v_str_2515_);
lean_dec_ref(v_str_2514_);
lean_dec_ref(v_args_2513_);
goto v___jp_2499_;
}
else
{
lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___x_2520_ = ((lean_object*)(l_Lean_versoDocString___closed__1));
v___x_2521_ = lean_string_dec_eq(v_str_2516_, v___x_2520_);
lean_dec_ref(v_str_2516_);
if (v___x_2521_ == 0)
{
lean_dec_ref(v_str_2515_);
lean_dec_ref(v_str_2514_);
lean_dec_ref(v_args_2513_);
goto v___jp_2499_;
}
else
{
lean_object* v___x_2522_; uint8_t v___x_2523_; 
v___x_2522_ = ((lean_object*)(l_Lean_versoDocString___closed__2));
v___x_2523_ = lean_string_dec_eq(v_str_2515_, v___x_2522_);
lean_dec_ref(v_str_2515_);
if (v___x_2523_ == 0)
{
lean_dec_ref(v_str_2514_);
lean_dec_ref(v_args_2513_);
goto v___jp_2499_;
}
else
{
lean_object* v___x_2524_; uint8_t v___x_2525_; 
v___x_2524_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__2));
v___x_2525_ = lean_string_dec_eq(v_str_2514_, v___x_2524_);
lean_dec_ref(v_str_2514_);
if (v___x_2525_ == 0)
{
lean_dec_ref(v_args_2513_);
goto v___jp_2499_;
}
else
{
lean_object* v___x_2526_; lean_object* v___x_2527_; uint8_t v___x_2528_; 
v___x_2526_ = lean_array_get_size(v_args_2513_);
v___x_2527_ = lean_unsigned_to_nat(2u);
v___x_2528_ = lean_nat_dec_eq(v___x_2526_, v___x_2527_);
if (v___x_2528_ == 0)
{
lean_dec_ref(v_args_2513_);
goto v___jp_2499_;
}
else
{
lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2529_ = lean_unsigned_to_nat(0u);
v___x_2530_ = lean_array_fget(v_args_2513_, v___x_2529_);
lean_dec_ref(v_args_2513_);
if (lean_obj_tag(v___x_2530_) == 2)
{
lean_object* v_val_2531_; uint8_t v_tag_2532_; 
lean_dec(v_stx_2491_);
v_val_2531_ = lean_ctor_get(v___x_2530_, 1);
lean_inc_ref(v_val_2531_);
lean_dec_ref_known(v___x_2530_, 2);
v_tag_2532_ = 0;
struct lean_results_1 _res = {v_val_2531_, v_tag_2532_};
return _res;
}
else
{
lean_dec(v___x_2530_);
goto v___jp_2499_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_2511_, 2);
lean_dec_ref_known(v_pre_2510_, 2);
lean_dec_ref_known(v_pre_2509_, 2);
lean_dec_ref_known(v_kind_2508_, 2);
lean_dec_ref_known(v___x_2507_, 3);
goto v___jp_2499_;
}
}
else
{
lean_dec_ref_known(v_pre_2510_, 2);
lean_dec(v_pre_2511_);
lean_dec_ref_known(v_pre_2509_, 2);
lean_dec_ref_known(v_kind_2508_, 2);
lean_dec_ref_known(v___x_2507_, 3);
goto v___jp_2499_;
}
}
else
{
lean_dec(v_pre_2510_);
lean_dec_ref_known(v_pre_2509_, 2);
lean_dec_ref_known(v_kind_2508_, 2);
lean_dec_ref_known(v___x_2507_, 3);
goto v___jp_2499_;
}
}
else
{
lean_dec_ref_known(v_kind_2508_, 2);
lean_dec(v_pre_2509_);
lean_dec_ref_known(v___x_2507_, 3);
goto v___jp_2499_;
}
}
else
{
lean_dec(v_kind_2508_);
lean_dec_ref_known(v___x_2507_, 3);
goto v___jp_2499_;
}
}
else
{
lean_dec(v___x_2507_);
goto v___jp_2499_;
}
v___jp_2499_:
{
lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___y_2504_; uint8_t v___y_2505_; 
v___x_2500_ = lean_obj_once(&l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__1, &l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__1_once, _init_l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___closed__1);
lean_inc(v_stx_2491_);
v___x_2501_ = l_Lean_MessageData_ofSyntax(v_stx_2491_);
v___x_2502_ = l_Lean_indentD(v___x_2501_);
v___x_2503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2500_);
lean_ctor_set(v___x_2503_, 1, v___x_2502_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg(v_stx_2491_, v___x_2503_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_);
v___y_2504_ = _res.v0;
v___y_2505_ = _res.v1;
}
lean_dec(v_stx_2491_);
struct lean_results_1 _res = {v___y_2504_, v___y_2505_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1___boxed(lean_object* v_stx_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
lean_object* v_res_2541_; 
{
struct lean_results_1 _res = l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1(v_stx_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
v_res_2541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2541_, 0, _res.v0);
}
lean_dec(v___y_2539_);
lean_dec_ref(v___y_2538_);
lean_dec(v___y_2537_);
lean_dec_ref(v___y_2536_);
lean_dec(v___y_2535_);
lean_dec_ref(v___y_2534_);
return v_res_2541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0(lean_object* v_declName_2542_, lean_object* v_docComment_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_){
_start:
{
uint8_t v___x_2551_; 
v___x_2551_ = l_Lean_Name_isAnonymous(v_declName_2542_);
if (v___x_2551_ == 0)
{
uint8_t v___x_2552_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___x_2605_; lean_object* v_env_2606_; lean_object* v___x_2607_; 
v___x_2552_ = 1;
v___x_2605_ = lean_st_ref_get(v___y_2549_);
v_env_2606_ = lean_ctor_get(v___x_2605_, 0);
lean_inc_ref(v_env_2606_);
lean_dec(v___x_2605_);
v___x_2607_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2606_, v_declName_2542_);
lean_dec_ref(v_env_2606_);
if (!lean_is_scalar(v___x_2607_))
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
lean_dec_ref_known(v___x_2607_, 1);
lean_dec(v_docComment_2543_);
v___x_2608_ = lean_obj_once(&l_Lean_addMarkdownDocString___redArg___lam__5___closed__1, &l_Lean_addMarkdownDocString___redArg___lam__5___closed__1_once, _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__1);
v___x_2609_ = l_Lean_MessageData_ofConstName(v_declName_2542_, v___x_2551_);
v___x_2610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2608_);
lean_ctor_set(v___x_2610_, 1, v___x_2609_);
v___x_2611_ = lean_obj_once(&l_Lean_addMarkdownDocString___redArg___lam__5___closed__3, &l_Lean_addMarkdownDocString___redArg___lam__5___closed__3_once, _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__3);
v___x_2612_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2610_);
lean_ctor_set(v___x_2612_, 1, v___x_2611_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_2612_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_, v___y_2548_, v___y_2549_);
}
else
{
v___y_2554_ = v___y_2544_;
v___y_2555_ = v___y_2545_;
v___y_2556_ = v___y_2546_;
v___y_2557_ = v___y_2547_;
v___y_2558_ = v___y_2548_;
v___y_2559_ = v___y_2549_;
goto v___jp_2553_;
}
v___jp_2553_:
{
lean_object* v___y_2560_; uint8_t v___y_2561_; 
{
struct lean_results_1 _res = l_Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0(v_docComment_2543_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
v___y_2560_ = _res.v0;
v___y_2561_ = _res.v1;
}
if (v___y_2561_ == 0)
{
lean_object* v___y_2562_; uint8_t v___y_2563_; 
lean_dec(v___y_2560_);
{
struct lean_results_1 _res = l_Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1(v_docComment_2543_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
v___y_2562_ = _res.v0;
v___y_2563_ = _res.v1;
}
if (v___y_2563_ == 0)
{
lean_object* v___x_2564_; lean_object* v_env_2565_; lean_object* v_nextMacroScope_2566_; lean_object* v_ngen_2567_; lean_object* v_auxDeclNGen_2568_; lean_object* v_traceState_2569_; lean_object* v_recordedDeps_2570_; lean_object* v_messages_2571_; lean_object* v_infoState_2572_; lean_object* v_snapshotTasks_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2602_; 
v___x_2564_ = lean_st_ref_take(v___y_2559_);
v_env_2565_ = lean_ctor_get(v___x_2564_, 0);
v_nextMacroScope_2566_ = lean_ctor_get(v___x_2564_, 1);
v_ngen_2567_ = lean_ctor_get(v___x_2564_, 2);
v_auxDeclNGen_2568_ = lean_ctor_get(v___x_2564_, 3);
v_traceState_2569_ = lean_ctor_get(v___x_2564_, 4);
v_recordedDeps_2570_ = lean_ctor_get(v___x_2564_, 6);
v_messages_2571_ = lean_ctor_get(v___x_2564_, 7);
v_infoState_2572_ = lean_ctor_get(v___x_2564_, 8);
v_snapshotTasks_2573_ = lean_ctor_get(v___x_2564_, 9);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___x_2564_);
if (v_isSharedCheck_2602_ == 0)
{
lean_object* v_unused_2603_; 
v_unused_2603_ = lean_ctor_get(v___x_2564_, 5);
lean_dec(v_unused_2603_);
v___x_2575_ = v___x_2564_;
v_isShared_2576_ = v_isSharedCheck_2602_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_snapshotTasks_2573_);
lean_inc(v_infoState_2572_);
lean_inc(v_messages_2571_);
lean_inc(v_recordedDeps_2570_);
lean_inc(v_traceState_2569_);
lean_inc(v_auxDeclNGen_2568_);
lean_inc(v_ngen_2567_);
lean_inc(v_nextMacroScope_2566_);
lean_inc(v_env_2565_);
lean_dec(v___x_2564_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2602_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2582_; 
v___x_2577_ = l_Lean_docStringExt;
v___x_2578_ = l_String_removeLeadingSpaces(v___y_2562_);
v___x_2579_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2577_, v_env_2565_, v_declName_2542_, v___x_2578_, v___x_2552_);
v___x_2580_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1);
if (v_isShared_2576_ == 0)
{
lean_ctor_set(v___x_2575_, 5, v___x_2580_);
lean_ctor_set(v___x_2575_, 0, v___x_2579_);
v___x_2582_ = v___x_2575_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v___x_2579_);
lean_ctor_set(v_reuseFailAlloc_2601_, 1, v_nextMacroScope_2566_);
lean_ctor_set(v_reuseFailAlloc_2601_, 2, v_ngen_2567_);
lean_ctor_set(v_reuseFailAlloc_2601_, 3, v_auxDeclNGen_2568_);
lean_ctor_set(v_reuseFailAlloc_2601_, 4, v_traceState_2569_);
lean_ctor_set(v_reuseFailAlloc_2601_, 5, v___x_2580_);
lean_ctor_set(v_reuseFailAlloc_2601_, 6, v_recordedDeps_2570_);
lean_ctor_set(v_reuseFailAlloc_2601_, 7, v_messages_2571_);
lean_ctor_set(v_reuseFailAlloc_2601_, 8, v_infoState_2572_);
lean_ctor_set(v_reuseFailAlloc_2601_, 9, v_snapshotTasks_2573_);
v___x_2582_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v_mctx_2585_; lean_object* v_zetaDeltaFVarIds_2586_; lean_object* v_postponed_2587_; lean_object* v_diag_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2599_; 
v___x_2583_ = lean_st_ref_put(v___y_2559_, v___x_2582_);
v___x_2584_ = lean_st_ref_take(v___y_2557_);
v_mctx_2585_ = lean_ctor_get(v___x_2584_, 0);
v_zetaDeltaFVarIds_2586_ = lean_ctor_get(v___x_2584_, 2);
v_postponed_2587_ = lean_ctor_get(v___x_2584_, 3);
v_diag_2588_ = lean_ctor_get(v___x_2584_, 4);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2584_);
if (v_isSharedCheck_2599_ == 0)
{
lean_object* v_unused_2600_; 
v_unused_2600_ = lean_ctor_get(v___x_2584_, 1);
lean_dec(v_unused_2600_);
v___x_2590_ = v___x_2584_;
v_isShared_2591_ = v_isSharedCheck_2599_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_diag_2588_);
lean_inc(v_postponed_2587_);
lean_inc(v_zetaDeltaFVarIds_2586_);
lean_inc(v_mctx_2585_);
lean_dec(v___x_2584_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2599_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2595_; 
v___x_2592_ = lean_box(0);
v___x_2593_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 1, v___x_2593_);
v___x_2595_ = v___x_2590_;
goto v_reusejp_2594_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v_mctx_2585_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v___x_2593_);
lean_ctor_set(v_reuseFailAlloc_2598_, 2, v_zetaDeltaFVarIds_2586_);
lean_ctor_set(v_reuseFailAlloc_2598_, 3, v_postponed_2587_);
lean_ctor_set(v_reuseFailAlloc_2598_, 4, v_diag_2588_);
v___x_2595_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2594_;
}
v_reusejp_2594_:
{
lean_object* v___x_2596_; uint8_t v_tag_2597_; 
v___x_2596_ = lean_st_ref_put(v___y_2557_, v___x_2595_);
v_tag_2597_ = 0;
struct lean_results_1 _res = {v___x_2592_, v_tag_2597_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2604_; 
lean_dec(v_declName_2542_);
v_tag_2604_ = 1;
struct lean_results_1 _res = {v___y_2562_, v_tag_2604_};
return _res;
}
}
else
{
lean_dec(v_docComment_2543_);
lean_dec(v_declName_2542_);
struct lean_results_1 _res = {v___y_2560_, v___y_2561_};
return _res;
}
}
}
else
{
lean_object* v___x_2615_; uint8_t v_tag_2616_; 
lean_dec(v_docComment_2543_);
lean_dec(v_declName_2542_);
v___x_2615_ = lean_box(0);
v_tag_2616_ = 0;
struct lean_results_1 _res = {v___x_2615_, v_tag_2616_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0___boxed(lean_object* v_declName_2617_, lean_object* v_docComment_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v_res_2626_; 
{
struct lean_results_1 _res = l_Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0(v_declName_2617_, v_docComment_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v_res_2626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2626_, 0, _res.v0);
}
lean_dec(v___y_2624_);
lean_dec_ref(v___y_2623_);
lean_dec(v___y_2622_);
lean_dec_ref(v___y_2621_);
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
return v_res_2626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addDocStringOf(uint8_t v_isVerso_2627_, lean_object* v_declName_2628_, lean_object* v_binders_2629_, lean_object* v_docComment_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_){
_start:
{
if (v_isVerso_2627_ == 0)
{
lean_dec(v_binders_2629_);
return l_Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0(v_declName_2628_, v_docComment_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
}
else
{
lean_object* v___y_2640_; uint8_t v___y_2641_; 
{
struct lean_results_1 _res = l_Lean_addVersoDocString(v_declName_2628_, v_binders_2629_, v_docComment_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
v___y_2640_ = _res.v0;
v___y_2641_ = _res.v1;
}
lean_dec(v_docComment_2630_);
struct lean_results_1 _res = {v___y_2640_, v___y_2641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringOf___boxed(lean_object* v_isVerso_2642_, lean_object* v_declName_2643_, lean_object* v_binders_2644_, lean_object* v_docComment_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_){
_start:
{
uint8_t v_isVerso_boxed_2653_; lean_object* v_res_2654_; 
v_isVerso_boxed_2653_ = lean_unbox(v_isVerso_2642_);
{
struct lean_results_1 _res = l_Lean_addDocStringOf(v_isVerso_boxed_2653_, v_declName_2643_, v_binders_2644_, v_docComment_2645_, v_a_2646_, v_a_2647_, v_a_2648_, v_a_2649_, v_a_2650_, v_a_2651_);
v_res_2654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2654_, 0, _res.v0);
}
lean_dec(v_a_2651_);
lean_dec_ref(v_a_2650_);
lean_dec(v_a_2649_);
lean_dec_ref(v_a_2648_);
lean_dec(v_a_2647_);
lean_dec_ref(v_a_2646_);
return v_res_2654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1(lean_object* v_ref_2655_, lean_object* v_msgData_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_){
_start:
{
return l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___redArg(v_ref_2655_, v_msgData_2656_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_2666_, lean_object* v_msgData_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
lean_object* v_res_2675_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_validateDocComment___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__0_spec__1(v_ref_2666_, v_msgData_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v_res_2675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2675_, 0, _res.v0);
}
lean_dec(v___y_2673_);
lean_dec_ref(v___y_2672_);
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
lean_dec(v___y_2669_);
lean_dec_ref(v___y_2668_);
lean_dec(v_ref_2666_);
return v_res_2675_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_2676_, lean_object* v_ref_2677_, lean_object* v_msg_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___redArg(v_ref_2677_, v_msg_2678_, v___y_2679_, v___y_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_2688_, lean_object* v_ref_2689_, lean_object* v_msg_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v_res_2698_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_addMarkdownDocString___at___00Lean_addDocStringOf_spec__0_spec__1_spec__4(v_00_u03b1_2688_, v_ref_2689_, v_msg_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_);
v_res_2698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2698_, 0, _res.v0);
}
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
lean_dec_ref(v___y_2691_);
lean_dec(v_ref_2689_);
return v_res_2698_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(lean_object* v_k_2699_, lean_object* v_t_2700_){
_start:
{
if (!lean_is_scalar(v_t_2700_))
{
lean_object* v_k_2701_; lean_object* v_v_2702_; lean_object* v_l_2703_; lean_object* v_r_2704_; lean_object* v___x_2706_; uint8_t v_isShared_2707_; uint8_t v_isSharedCheck_3331_; 
v_k_2701_ = lean_ctor_get(v_t_2700_, 1);
v_v_2702_ = lean_ctor_get(v_t_2700_, 2);
v_l_2703_ = lean_ctor_get(v_t_2700_, 3);
v_r_2704_ = lean_ctor_get(v_t_2700_, 4);
v_isSharedCheck_3331_ = !lean_is_exclusive(v_t_2700_);
if (v_isSharedCheck_3331_ == 0)
{
lean_object* v_unused_3332_; 
v_unused_3332_ = lean_ctor_get(v_t_2700_, 0);
lean_dec(v_unused_3332_);
v___x_2706_ = v_t_2700_;
v_isShared_2707_ = v_isSharedCheck_3331_;
goto v_resetjp_2705_;
}
else
{
lean_inc(v_r_2704_);
lean_inc(v_l_2703_);
lean_inc(v_v_2702_);
lean_inc(v_k_2701_);
lean_dec(v_t_2700_);
v___x_2706_ = lean_box(0);
v_isShared_2707_ = v_isSharedCheck_3331_;
goto v_resetjp_2705_;
}
v_resetjp_2705_:
{
uint8_t v___x_2708_; 
v___x_2708_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2699_, v_k_2701_);
switch(v___x_2708_)
{
case 0:
{
lean_object* v_impl_2709_; lean_object* v___x_2710_; 
v_impl_2709_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(v_k_2699_, v_l_2703_);
v___x_2710_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2709_))
{
if (!lean_is_scalar(v_r_2704_))
{
lean_object* v_size_2711_; lean_object* v_size_2712_; lean_object* v_k_2713_; lean_object* v_v_2714_; lean_object* v_l_2715_; lean_object* v_r_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; uint8_t v___x_2719_; 
v_size_2711_ = lean_ctor_get(v_impl_2709_, 0);
v_size_2712_ = lean_ctor_get(v_r_2704_, 0);
v_k_2713_ = lean_ctor_get(v_r_2704_, 1);
v_v_2714_ = lean_ctor_get(v_r_2704_, 2);
v_l_2715_ = lean_ctor_get(v_r_2704_, 3);
lean_inc(v_l_2715_);
v_r_2716_ = lean_ctor_get(v_r_2704_, 4);
v___x_2717_ = lean_unsigned_to_nat(3u);
v___x_2718_ = lean_nat_mul(v___x_2717_, v_size_2711_);
v___x_2719_ = lean_nat_dec_lt(v___x_2718_, v_size_2712_);
lean_dec(v___x_2718_);
if (v___x_2719_ == 0)
{
lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2723_; 
lean_dec(v_l_2715_);
v___x_2720_ = lean_nat_add(v___x_2710_, v_size_2711_);
v___x_2721_ = lean_nat_add(v___x_2720_, v_size_2712_);
lean_dec(v___x_2720_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 3, v_impl_2709_);
lean_ctor_set(v___x_2706_, 0, v___x_2721_);
v___x_2723_ = v___x_2706_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2721_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2724_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2724_, 3, v_impl_2709_);
lean_ctor_set(v_reuseFailAlloc_2724_, 4, v_r_2704_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
return v___x_2723_;
}
}
else
{
lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2779_; 
lean_inc(v_r_2716_);
lean_inc(v_v_2714_);
lean_inc(v_k_2713_);
lean_inc(v_size_2712_);
v_isSharedCheck_2779_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_2779_ == 0)
{
lean_object* v_unused_2780_; lean_object* v_unused_2781_; lean_object* v_unused_2782_; lean_object* v_unused_2783_; lean_object* v_unused_2784_; 
v_unused_2780_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_2780_);
v_unused_2781_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_2781_);
v_unused_2782_ = lean_ctor_get(v_r_2704_, 2);
lean_dec(v_unused_2782_);
v_unused_2783_ = lean_ctor_get(v_r_2704_, 1);
lean_dec(v_unused_2783_);
v_unused_2784_ = lean_ctor_get(v_r_2704_, 0);
lean_dec(v_unused_2784_);
v___x_2726_ = v_r_2704_;
v_isShared_2727_ = v_isSharedCheck_2779_;
goto v_resetjp_2725_;
}
else
{
lean_dec(v_r_2704_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2779_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v_size_2728_; lean_object* v_k_2729_; lean_object* v_v_2730_; lean_object* v_l_2731_; lean_object* v_r_2732_; lean_object* v_size_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; uint8_t v___x_2736_; 
v_size_2728_ = lean_ctor_get(v_l_2715_, 0);
v_k_2729_ = lean_ctor_get(v_l_2715_, 1);
v_v_2730_ = lean_ctor_get(v_l_2715_, 2);
v_l_2731_ = lean_ctor_get(v_l_2715_, 3);
v_r_2732_ = lean_ctor_get(v_l_2715_, 4);
v_size_2733_ = lean_ctor_get(v_r_2716_, 0);
v___x_2734_ = lean_unsigned_to_nat(2u);
v___x_2735_ = lean_nat_mul(v___x_2734_, v_size_2733_);
v___x_2736_ = lean_nat_dec_lt(v_size_2728_, v___x_2735_);
lean_dec(v___x_2735_);
if (v___x_2736_ == 0)
{
lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2764_; 
lean_inc(v_r_2732_);
lean_inc(v_l_2731_);
lean_inc(v_v_2730_);
lean_inc(v_k_2729_);
v_isSharedCheck_2764_ = !lean_is_exclusive(v_l_2715_);
if (v_isSharedCheck_2764_ == 0)
{
lean_object* v_unused_2765_; lean_object* v_unused_2766_; lean_object* v_unused_2767_; lean_object* v_unused_2768_; lean_object* v_unused_2769_; 
v_unused_2765_ = lean_ctor_get(v_l_2715_, 4);
lean_dec(v_unused_2765_);
v_unused_2766_ = lean_ctor_get(v_l_2715_, 3);
lean_dec(v_unused_2766_);
v_unused_2767_ = lean_ctor_get(v_l_2715_, 2);
lean_dec(v_unused_2767_);
v_unused_2768_ = lean_ctor_get(v_l_2715_, 1);
lean_dec(v_unused_2768_);
v_unused_2769_ = lean_ctor_get(v_l_2715_, 0);
lean_dec(v_unused_2769_);
v___x_2738_ = v_l_2715_;
v_isShared_2739_ = v_isSharedCheck_2764_;
goto v_resetjp_2737_;
}
else
{
lean_dec(v_l_2715_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2764_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2754_; 
v___x_2740_ = lean_nat_add(v___x_2710_, v_size_2711_);
v___x_2741_ = lean_nat_add(v___x_2740_, v_size_2712_);
lean_dec(v_size_2712_);
if (!lean_is_scalar(v_l_2731_))
{
lean_object* v_size_2762_; 
v_size_2762_ = lean_ctor_get(v_l_2731_, 0);
lean_inc(v_size_2762_);
v___y_2754_ = v_size_2762_;
goto v___jp_2753_;
}
else
{
lean_object* v___x_2763_; 
v___x_2763_ = lean_unsigned_to_nat(0u);
v___y_2754_ = v___x_2763_;
goto v___jp_2753_;
}
v___jp_2742_:
{
lean_object* v___x_2746_; lean_object* v___x_2748_; 
v___x_2746_ = lean_nat_add(v___y_2743_, v___y_2745_);
lean_dec(v___y_2745_);
lean_dec(v___y_2743_);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_r_2716_);
lean_ctor_set(v___x_2738_, 3, v_r_2732_);
lean_ctor_set(v___x_2738_, 2, v_v_2714_);
lean_ctor_set(v___x_2738_, 1, v_k_2713_);
lean_ctor_set(v___x_2738_, 0, v___x_2746_);
v___x_2748_ = v___x_2738_;
goto v_reusejp_2747_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v___x_2746_);
lean_ctor_set(v_reuseFailAlloc_2752_, 1, v_k_2713_);
lean_ctor_set(v_reuseFailAlloc_2752_, 2, v_v_2714_);
lean_ctor_set(v_reuseFailAlloc_2752_, 3, v_r_2732_);
lean_ctor_set(v_reuseFailAlloc_2752_, 4, v_r_2716_);
v___x_2748_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2747_;
}
v_reusejp_2747_:
{
lean_object* v___x_2750_; 
if (v_isShared_2727_ == 0)
{
lean_ctor_set(v___x_2726_, 4, v___x_2748_);
lean_ctor_set(v___x_2726_, 3, v___y_2744_);
lean_ctor_set(v___x_2726_, 2, v_v_2730_);
lean_ctor_set(v___x_2726_, 1, v_k_2729_);
lean_ctor_set(v___x_2726_, 0, v___x_2741_);
v___x_2750_ = v___x_2726_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v_k_2729_);
lean_ctor_set(v_reuseFailAlloc_2751_, 2, v_v_2730_);
lean_ctor_set(v_reuseFailAlloc_2751_, 3, v___y_2744_);
lean_ctor_set(v_reuseFailAlloc_2751_, 4, v___x_2748_);
v___x_2750_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
return v___x_2750_;
}
}
}
v___jp_2753_:
{
lean_object* v___x_2755_; lean_object* v___x_2757_; 
v___x_2755_ = lean_nat_add(v___x_2740_, v___y_2754_);
lean_dec(v___y_2754_);
lean_dec(v___x_2740_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_l_2731_);
lean_ctor_set(v___x_2706_, 3, v_impl_2709_);
lean_ctor_set(v___x_2706_, 0, v___x_2755_);
v___x_2757_ = v___x_2706_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v___x_2755_);
lean_ctor_set(v_reuseFailAlloc_2761_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2761_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2761_, 3, v_impl_2709_);
lean_ctor_set(v_reuseFailAlloc_2761_, 4, v_l_2731_);
v___x_2757_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
lean_object* v___x_2758_; 
v___x_2758_ = lean_nat_add(v___x_2710_, v_size_2733_);
if (!lean_is_scalar(v_r_2732_))
{
lean_object* v_size_2759_; 
v_size_2759_ = lean_ctor_get(v_r_2732_, 0);
lean_inc(v_size_2759_);
v___y_2743_ = v___x_2758_;
v___y_2744_ = v___x_2757_;
v___y_2745_ = v_size_2759_;
goto v___jp_2742_;
}
else
{
lean_object* v___x_2760_; 
v___x_2760_ = lean_unsigned_to_nat(0u);
v___y_2743_ = v___x_2758_;
v___y_2744_ = v___x_2757_;
v___y_2745_ = v___x_2760_;
goto v___jp_2742_;
}
}
}
}
}
else
{
lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2774_; 
v___x_2770_ = lean_nat_add(v___x_2710_, v_size_2711_);
v___x_2771_ = lean_nat_add(v___x_2770_, v_size_2712_);
lean_dec(v_size_2712_);
v___x_2772_ = lean_nat_add(v___x_2770_, v_size_2728_);
lean_dec(v___x_2770_);
if (v_isShared_2727_ == 0)
{
lean_ctor_set(v___x_2726_, 4, v_l_2715_);
lean_ctor_set(v___x_2726_, 3, v_impl_2709_);
lean_ctor_set(v___x_2726_, 2, v_v_2702_);
lean_ctor_set(v___x_2726_, 1, v_k_2701_);
lean_ctor_set(v___x_2726_, 0, v___x_2772_);
v___x_2774_ = v___x_2726_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2778_; 
v_reuseFailAlloc_2778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2778_, 0, v___x_2772_);
lean_ctor_set(v_reuseFailAlloc_2778_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2778_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2778_, 3, v_impl_2709_);
lean_ctor_set(v_reuseFailAlloc_2778_, 4, v_l_2715_);
v___x_2774_ = v_reuseFailAlloc_2778_;
goto v_reusejp_2773_;
}
v_reusejp_2773_:
{
lean_object* v___x_2776_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_r_2716_);
lean_ctor_set(v___x_2706_, 3, v___x_2774_);
lean_ctor_set(v___x_2706_, 2, v_v_2714_);
lean_ctor_set(v___x_2706_, 1, v_k_2713_);
lean_ctor_set(v___x_2706_, 0, v___x_2771_);
v___x_2776_ = v___x_2706_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v___x_2771_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v_k_2713_);
lean_ctor_set(v_reuseFailAlloc_2777_, 2, v_v_2714_);
lean_ctor_set(v_reuseFailAlloc_2777_, 3, v___x_2774_);
lean_ctor_set(v_reuseFailAlloc_2777_, 4, v_r_2716_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
}
}
}
}
else
{
lean_object* v_size_2785_; lean_object* v___x_2786_; lean_object* v___x_2788_; 
v_size_2785_ = lean_ctor_get(v_impl_2709_, 0);
v___x_2786_ = lean_nat_add(v___x_2710_, v_size_2785_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 3, v_impl_2709_);
lean_ctor_set(v___x_2706_, 0, v___x_2786_);
v___x_2788_ = v___x_2706_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___x_2786_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2789_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2789_, 3, v_impl_2709_);
lean_ctor_set(v_reuseFailAlloc_2789_, 4, v_r_2704_);
v___x_2788_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
return v___x_2788_;
}
}
}
else
{
if (!lean_is_scalar(v_r_2704_))
{
lean_object* v_l_2790_; 
v_l_2790_ = lean_ctor_get(v_r_2704_, 3);
lean_inc(v_l_2790_);
if (!lean_is_scalar(v_l_2790_))
{
lean_object* v_r_2791_; 
v_r_2791_ = lean_ctor_get(v_r_2704_, 4);
lean_inc(v_r_2791_);
if (!lean_is_scalar(v_r_2791_))
{
lean_object* v_size_2792_; lean_object* v_k_2793_; lean_object* v_v_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2807_; 
v_size_2792_ = lean_ctor_get(v_r_2704_, 0);
v_k_2793_ = lean_ctor_get(v_r_2704_, 1);
v_v_2794_ = lean_ctor_get(v_r_2704_, 2);
v_isSharedCheck_2807_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_2807_ == 0)
{
lean_object* v_unused_2808_; lean_object* v_unused_2809_; 
v_unused_2808_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_2808_);
v_unused_2809_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_2809_);
v___x_2796_ = v_r_2704_;
v_isShared_2797_ = v_isSharedCheck_2807_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_v_2794_);
lean_inc(v_k_2793_);
lean_inc(v_size_2792_);
lean_dec(v_r_2704_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2807_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v_size_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2802_; 
v_size_2798_ = lean_ctor_get(v_l_2790_, 0);
v___x_2799_ = lean_nat_add(v___x_2710_, v_size_2792_);
lean_dec(v_size_2792_);
v___x_2800_ = lean_nat_add(v___x_2710_, v_size_2798_);
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 4, v_l_2790_);
lean_ctor_set(v___x_2796_, 3, v_impl_2709_);
lean_ctor_set(v___x_2796_, 2, v_v_2702_);
lean_ctor_set(v___x_2796_, 1, v_k_2701_);
lean_ctor_set(v___x_2796_, 0, v___x_2800_);
v___x_2802_ = v___x_2796_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2800_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2806_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2806_, 3, v_impl_2709_);
lean_ctor_set(v_reuseFailAlloc_2806_, 4, v_l_2790_);
v___x_2802_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
lean_object* v___x_2804_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_r_2791_);
lean_ctor_set(v___x_2706_, 3, v___x_2802_);
lean_ctor_set(v___x_2706_, 2, v_v_2794_);
lean_ctor_set(v___x_2706_, 1, v_k_2793_);
lean_ctor_set(v___x_2706_, 0, v___x_2799_);
v___x_2804_ = v___x_2706_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v___x_2799_);
lean_ctor_set(v_reuseFailAlloc_2805_, 1, v_k_2793_);
lean_ctor_set(v_reuseFailAlloc_2805_, 2, v_v_2794_);
lean_ctor_set(v_reuseFailAlloc_2805_, 3, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2805_, 4, v_r_2791_);
v___x_2804_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
return v___x_2804_;
}
}
}
}
else
{
lean_object* v_k_2810_; lean_object* v_v_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2834_; 
v_k_2810_ = lean_ctor_get(v_r_2704_, 1);
v_v_2811_ = lean_ctor_get(v_r_2704_, 2);
v_isSharedCheck_2834_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_2834_ == 0)
{
lean_object* v_unused_2835_; lean_object* v_unused_2836_; lean_object* v_unused_2837_; 
v_unused_2835_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_2835_);
v_unused_2836_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_2836_);
v_unused_2837_ = lean_ctor_get(v_r_2704_, 0);
lean_dec(v_unused_2837_);
v___x_2813_ = v_r_2704_;
v_isShared_2814_ = v_isSharedCheck_2834_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_v_2811_);
lean_inc(v_k_2810_);
lean_dec(v_r_2704_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2834_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
lean_object* v_k_2815_; lean_object* v_v_2816_; lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2830_; 
v_k_2815_ = lean_ctor_get(v_l_2790_, 1);
v_v_2816_ = lean_ctor_get(v_l_2790_, 2);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_l_2790_);
if (v_isSharedCheck_2830_ == 0)
{
lean_object* v_unused_2831_; lean_object* v_unused_2832_; lean_object* v_unused_2833_; 
v_unused_2831_ = lean_ctor_get(v_l_2790_, 4);
lean_dec(v_unused_2831_);
v_unused_2832_ = lean_ctor_get(v_l_2790_, 3);
lean_dec(v_unused_2832_);
v_unused_2833_ = lean_ctor_get(v_l_2790_, 0);
lean_dec(v_unused_2833_);
v___x_2818_ = v_l_2790_;
v_isShared_2819_ = v_isSharedCheck_2830_;
goto v_resetjp_2817_;
}
else
{
lean_inc(v_v_2816_);
lean_inc(v_k_2815_);
lean_dec(v_l_2790_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2830_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
lean_object* v___x_2820_; lean_object* v___x_2822_; 
v___x_2820_ = lean_unsigned_to_nat(3u);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 4, v_r_2791_);
lean_ctor_set(v___x_2818_, 3, v_r_2791_);
lean_ctor_set(v___x_2818_, 2, v_v_2702_);
lean_ctor_set(v___x_2818_, 1, v_k_2701_);
lean_ctor_set(v___x_2818_, 0, v___x_2710_);
v___x_2822_ = v___x_2818_;
goto v_reusejp_2821_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2710_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2829_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2829_, 3, v_r_2791_);
lean_ctor_set(v_reuseFailAlloc_2829_, 4, v_r_2791_);
v___x_2822_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2821_;
}
v_reusejp_2821_:
{
lean_object* v___x_2824_; 
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 3, v_r_2791_);
lean_ctor_set(v___x_2813_, 0, v___x_2710_);
v___x_2824_ = v___x_2813_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v___x_2710_);
lean_ctor_set(v_reuseFailAlloc_2828_, 1, v_k_2810_);
lean_ctor_set(v_reuseFailAlloc_2828_, 2, v_v_2811_);
lean_ctor_set(v_reuseFailAlloc_2828_, 3, v_r_2791_);
lean_ctor_set(v_reuseFailAlloc_2828_, 4, v_r_2791_);
v___x_2824_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
lean_object* v___x_2826_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v___x_2824_);
lean_ctor_set(v___x_2706_, 3, v___x_2822_);
lean_ctor_set(v___x_2706_, 2, v_v_2816_);
lean_ctor_set(v___x_2706_, 1, v_k_2815_);
lean_ctor_set(v___x_2706_, 0, v___x_2820_);
v___x_2826_ = v___x_2706_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2827_, 1, v_k_2815_);
lean_ctor_set(v_reuseFailAlloc_2827_, 2, v_v_2816_);
lean_ctor_set(v_reuseFailAlloc_2827_, 3, v___x_2822_);
lean_ctor_set(v_reuseFailAlloc_2827_, 4, v___x_2824_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2838_; 
v_r_2838_ = lean_ctor_get(v_r_2704_, 4);
lean_inc(v_r_2838_);
if (!lean_is_scalar(v_r_2838_))
{
lean_object* v_k_2839_; lean_object* v_v_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2851_; 
v_k_2839_ = lean_ctor_get(v_r_2704_, 1);
v_v_2840_ = lean_ctor_get(v_r_2704_, 2);
v_isSharedCheck_2851_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_2851_ == 0)
{
lean_object* v_unused_2852_; lean_object* v_unused_2853_; lean_object* v_unused_2854_; 
v_unused_2852_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_2852_);
v_unused_2853_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_2853_);
v_unused_2854_ = lean_ctor_get(v_r_2704_, 0);
lean_dec(v_unused_2854_);
v___x_2842_ = v_r_2704_;
v_isShared_2843_ = v_isSharedCheck_2851_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_v_2840_);
lean_inc(v_k_2839_);
lean_dec(v_r_2704_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2851_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v___x_2844_; lean_object* v___x_2846_; 
v___x_2844_ = lean_unsigned_to_nat(3u);
if (v_isShared_2843_ == 0)
{
lean_ctor_set(v___x_2842_, 4, v_l_2790_);
lean_ctor_set(v___x_2842_, 2, v_v_2702_);
lean_ctor_set(v___x_2842_, 1, v_k_2701_);
lean_ctor_set(v___x_2842_, 0, v___x_2710_);
v___x_2846_ = v___x_2842_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2710_);
lean_ctor_set(v_reuseFailAlloc_2850_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2850_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2850_, 3, v_l_2790_);
lean_ctor_set(v_reuseFailAlloc_2850_, 4, v_l_2790_);
v___x_2846_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
lean_object* v___x_2848_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_r_2838_);
lean_ctor_set(v___x_2706_, 3, v___x_2846_);
lean_ctor_set(v___x_2706_, 2, v_v_2840_);
lean_ctor_set(v___x_2706_, 1, v_k_2839_);
lean_ctor_set(v___x_2706_, 0, v___x_2844_);
v___x_2848_ = v___x_2706_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v___x_2844_);
lean_ctor_set(v_reuseFailAlloc_2849_, 1, v_k_2839_);
lean_ctor_set(v_reuseFailAlloc_2849_, 2, v_v_2840_);
lean_ctor_set(v_reuseFailAlloc_2849_, 3, v___x_2846_);
lean_ctor_set(v_reuseFailAlloc_2849_, 4, v_r_2838_);
v___x_2848_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
return v___x_2848_;
}
}
}
}
else
{
lean_object* v_size_2855_; lean_object* v_k_2856_; lean_object* v_v_2857_; lean_object* v___x_2859_; uint8_t v_isShared_2860_; uint8_t v_isSharedCheck_2868_; 
v_size_2855_ = lean_ctor_get(v_r_2704_, 0);
v_k_2856_ = lean_ctor_get(v_r_2704_, 1);
v_v_2857_ = lean_ctor_get(v_r_2704_, 2);
v_isSharedCheck_2868_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_2868_ == 0)
{
lean_object* v_unused_2869_; lean_object* v_unused_2870_; 
v_unused_2869_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_2869_);
v_unused_2870_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_2870_);
v___x_2859_ = v_r_2704_;
v_isShared_2860_ = v_isSharedCheck_2868_;
goto v_resetjp_2858_;
}
else
{
lean_inc(v_v_2857_);
lean_inc(v_k_2856_);
lean_inc(v_size_2855_);
lean_dec(v_r_2704_);
v___x_2859_ = lean_box(0);
v_isShared_2860_ = v_isSharedCheck_2868_;
goto v_resetjp_2858_;
}
v_resetjp_2858_:
{
lean_object* v___x_2862_; 
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 3, v_r_2838_);
v___x_2862_ = v___x_2859_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v_size_2855_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_k_2856_);
lean_ctor_set(v_reuseFailAlloc_2867_, 2, v_v_2857_);
lean_ctor_set(v_reuseFailAlloc_2867_, 3, v_r_2838_);
lean_ctor_set(v_reuseFailAlloc_2867_, 4, v_r_2838_);
v___x_2862_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
lean_object* v___x_2863_; lean_object* v___x_2865_; 
v___x_2863_ = lean_unsigned_to_nat(2u);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v___x_2862_);
lean_ctor_set(v___x_2706_, 3, v_r_2838_);
lean_ctor_set(v___x_2706_, 0, v___x_2863_);
v___x_2865_ = v___x_2706_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v___x_2863_);
lean_ctor_set(v_reuseFailAlloc_2866_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2866_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2866_, 3, v_r_2838_);
lean_ctor_set(v_reuseFailAlloc_2866_, 4, v___x_2862_);
v___x_2865_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
return v___x_2865_;
}
}
}
}
}
}
else
{
lean_object* v___x_2872_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 3, v_r_2704_);
lean_ctor_set(v___x_2706_, 0, v___x_2710_);
v___x_2872_ = v___x_2706_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v___x_2710_);
lean_ctor_set(v_reuseFailAlloc_2873_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2873_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2873_, 3, v_r_2704_);
lean_ctor_set(v_reuseFailAlloc_2873_, 4, v_r_2704_);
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
case 1:
{
lean_del_object(v___x_2706_);
lean_dec(v_v_2702_);
lean_dec(v_k_2701_);
if (!lean_is_scalar(v_l_2703_))
{
if (!lean_is_scalar(v_r_2704_))
{
lean_object* v_size_2874_; lean_object* v_k_2875_; lean_object* v_v_2876_; lean_object* v_l_2877_; lean_object* v_r_2878_; lean_object* v_size_2879_; lean_object* v_k_2880_; lean_object* v_v_2881_; lean_object* v_l_2882_; lean_object* v_r_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; 
v_size_2874_ = lean_ctor_get(v_l_2703_, 0);
v_k_2875_ = lean_ctor_get(v_l_2703_, 1);
v_v_2876_ = lean_ctor_get(v_l_2703_, 2);
v_l_2877_ = lean_ctor_get(v_l_2703_, 3);
v_r_2878_ = lean_ctor_get(v_l_2703_, 4);
lean_inc(v_r_2878_);
v_size_2879_ = lean_ctor_get(v_r_2704_, 0);
v_k_2880_ = lean_ctor_get(v_r_2704_, 1);
v_v_2881_ = lean_ctor_get(v_r_2704_, 2);
v_l_2882_ = lean_ctor_get(v_r_2704_, 3);
lean_inc(v_l_2882_);
v_r_2883_ = lean_ctor_get(v_r_2704_, 4);
v___x_2884_ = lean_unsigned_to_nat(1u);
v___x_2885_ = lean_nat_dec_lt(v_size_2874_, v_size_2879_);
if (v___x_2885_ == 0)
{
lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_3021_; 
lean_inc(v_l_2877_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
v_isSharedCheck_3021_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3021_ == 0)
{
lean_object* v_unused_3022_; lean_object* v_unused_3023_; lean_object* v_unused_3024_; lean_object* v_unused_3025_; lean_object* v_unused_3026_; 
v_unused_3022_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3022_);
v_unused_3023_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3023_);
v_unused_3024_ = lean_ctor_get(v_l_2703_, 2);
lean_dec(v_unused_3024_);
v_unused_3025_ = lean_ctor_get(v_l_2703_, 1);
lean_dec(v_unused_3025_);
v_unused_3026_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3026_);
v___x_2887_ = v_l_2703_;
v_isShared_2888_ = v_isSharedCheck_3021_;
goto v_resetjp_2886_;
}
else
{
lean_dec(v_l_2703_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_3021_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v___x_2889_; lean_object* v_tree_2890_; 
v___x_2889_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2875_, v_v_2876_, v_l_2877_, v_r_2878_);
v_tree_2890_ = lean_ctor_get(v___x_2889_, 2);
if (!lean_is_scalar(v_tree_2890_))
{
lean_object* v_k_2891_; lean_object* v_v_2892_; lean_object* v_size_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; uint8_t v___x_2896_; 
lean_inc_ref(v_tree_2890_);
v_k_2891_ = lean_ctor_get(v___x_2889_, 0);
lean_inc(v_k_2891_);
v_v_2892_ = lean_ctor_get(v___x_2889_, 1);
lean_inc(v_v_2892_);
lean_dec_ref(v___x_2889_);
v_size_2893_ = lean_ctor_get(v_tree_2890_, 0);
v___x_2894_ = lean_unsigned_to_nat(3u);
v___x_2895_ = lean_nat_mul(v___x_2894_, v_size_2893_);
v___x_2896_ = lean_nat_dec_lt(v___x_2895_, v_size_2879_);
lean_dec(v___x_2895_);
if (v___x_2896_ == 0)
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2900_; 
lean_dec(v_l_2882_);
v___x_2897_ = lean_nat_add(v___x_2884_, v_size_2893_);
v___x_2898_ = lean_nat_add(v___x_2897_, v_size_2879_);
lean_dec(v___x_2897_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v_r_2704_);
lean_ctor_set(v___x_2887_, 3, v_tree_2890_);
lean_ctor_set(v___x_2887_, 2, v_v_2892_);
lean_ctor_set(v___x_2887_, 1, v_k_2891_);
lean_ctor_set(v___x_2887_, 0, v___x_2898_);
v___x_2900_ = v___x_2887_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v___x_2898_);
lean_ctor_set(v_reuseFailAlloc_2901_, 1, v_k_2891_);
lean_ctor_set(v_reuseFailAlloc_2901_, 2, v_v_2892_);
lean_ctor_set(v_reuseFailAlloc_2901_, 3, v_tree_2890_);
lean_ctor_set(v_reuseFailAlloc_2901_, 4, v_r_2704_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
return v___x_2900_;
}
}
else
{
lean_object* v___x_2903_; uint8_t v_isShared_2904_; uint8_t v_isSharedCheck_2956_; 
lean_inc(v_r_2883_);
lean_inc(v_v_2881_);
lean_inc(v_k_2880_);
lean_inc(v_size_2879_);
v_isSharedCheck_2956_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_2956_ == 0)
{
lean_object* v_unused_2957_; lean_object* v_unused_2958_; lean_object* v_unused_2959_; lean_object* v_unused_2960_; lean_object* v_unused_2961_; 
v_unused_2957_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_2957_);
v_unused_2958_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_2958_);
v_unused_2959_ = lean_ctor_get(v_r_2704_, 2);
lean_dec(v_unused_2959_);
v_unused_2960_ = lean_ctor_get(v_r_2704_, 1);
lean_dec(v_unused_2960_);
v_unused_2961_ = lean_ctor_get(v_r_2704_, 0);
lean_dec(v_unused_2961_);
v___x_2903_ = v_r_2704_;
v_isShared_2904_ = v_isSharedCheck_2956_;
goto v_resetjp_2902_;
}
else
{
lean_dec(v_r_2704_);
v___x_2903_ = lean_box(0);
v_isShared_2904_ = v_isSharedCheck_2956_;
goto v_resetjp_2902_;
}
v_resetjp_2902_:
{
lean_object* v_size_2905_; lean_object* v_k_2906_; lean_object* v_v_2907_; lean_object* v_l_2908_; lean_object* v_r_2909_; lean_object* v_size_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; uint8_t v___x_2913_; 
v_size_2905_ = lean_ctor_get(v_l_2882_, 0);
v_k_2906_ = lean_ctor_get(v_l_2882_, 1);
v_v_2907_ = lean_ctor_get(v_l_2882_, 2);
v_l_2908_ = lean_ctor_get(v_l_2882_, 3);
v_r_2909_ = lean_ctor_get(v_l_2882_, 4);
v_size_2910_ = lean_ctor_get(v_r_2883_, 0);
v___x_2911_ = lean_unsigned_to_nat(2u);
v___x_2912_ = lean_nat_mul(v___x_2911_, v_size_2910_);
v___x_2913_ = lean_nat_dec_lt(v_size_2905_, v___x_2912_);
lean_dec(v___x_2912_);
if (v___x_2913_ == 0)
{
lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_2941_; 
lean_inc(v_r_2909_);
lean_inc(v_l_2908_);
lean_inc(v_v_2907_);
lean_inc(v_k_2906_);
v_isSharedCheck_2941_ = !lean_is_exclusive(v_l_2882_);
if (v_isSharedCheck_2941_ == 0)
{
lean_object* v_unused_2942_; lean_object* v_unused_2943_; lean_object* v_unused_2944_; lean_object* v_unused_2945_; lean_object* v_unused_2946_; 
v_unused_2942_ = lean_ctor_get(v_l_2882_, 4);
lean_dec(v_unused_2942_);
v_unused_2943_ = lean_ctor_get(v_l_2882_, 3);
lean_dec(v_unused_2943_);
v_unused_2944_ = lean_ctor_get(v_l_2882_, 2);
lean_dec(v_unused_2944_);
v_unused_2945_ = lean_ctor_get(v_l_2882_, 1);
lean_dec(v_unused_2945_);
v_unused_2946_ = lean_ctor_get(v_l_2882_, 0);
lean_dec(v_unused_2946_);
v___x_2915_ = v_l_2882_;
v_isShared_2916_ = v_isSharedCheck_2941_;
goto v_resetjp_2914_;
}
else
{
lean_dec(v_l_2882_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_2941_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2931_; 
v___x_2917_ = lean_nat_add(v___x_2884_, v_size_2893_);
v___x_2918_ = lean_nat_add(v___x_2917_, v_size_2879_);
lean_dec(v_size_2879_);
if (!lean_is_scalar(v_l_2908_))
{
lean_object* v_size_2939_; 
v_size_2939_ = lean_ctor_get(v_l_2908_, 0);
lean_inc(v_size_2939_);
v___y_2931_ = v_size_2939_;
goto v___jp_2930_;
}
else
{
lean_object* v___x_2940_; 
v___x_2940_ = lean_unsigned_to_nat(0u);
v___y_2931_ = v___x_2940_;
goto v___jp_2930_;
}
v___jp_2919_:
{
lean_object* v___x_2923_; lean_object* v___x_2925_; 
v___x_2923_ = lean_nat_add(v___y_2921_, v___y_2922_);
lean_dec(v___y_2922_);
lean_dec(v___y_2921_);
if (v_isShared_2916_ == 0)
{
lean_ctor_set(v___x_2915_, 4, v_r_2883_);
lean_ctor_set(v___x_2915_, 3, v_r_2909_);
lean_ctor_set(v___x_2915_, 2, v_v_2881_);
lean_ctor_set(v___x_2915_, 1, v_k_2880_);
lean_ctor_set(v___x_2915_, 0, v___x_2923_);
v___x_2925_ = v___x_2915_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v___x_2923_);
lean_ctor_set(v_reuseFailAlloc_2929_, 1, v_k_2880_);
lean_ctor_set(v_reuseFailAlloc_2929_, 2, v_v_2881_);
lean_ctor_set(v_reuseFailAlloc_2929_, 3, v_r_2909_);
lean_ctor_set(v_reuseFailAlloc_2929_, 4, v_r_2883_);
v___x_2925_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
lean_object* v___x_2927_; 
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 4, v___x_2925_);
lean_ctor_set(v___x_2903_, 3, v___y_2920_);
lean_ctor_set(v___x_2903_, 2, v_v_2907_);
lean_ctor_set(v___x_2903_, 1, v_k_2906_);
lean_ctor_set(v___x_2903_, 0, v___x_2918_);
v___x_2927_ = v___x_2903_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v___x_2918_);
lean_ctor_set(v_reuseFailAlloc_2928_, 1, v_k_2906_);
lean_ctor_set(v_reuseFailAlloc_2928_, 2, v_v_2907_);
lean_ctor_set(v_reuseFailAlloc_2928_, 3, v___y_2920_);
lean_ctor_set(v_reuseFailAlloc_2928_, 4, v___x_2925_);
v___x_2927_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
return v___x_2927_;
}
}
}
v___jp_2930_:
{
lean_object* v___x_2932_; lean_object* v___x_2934_; 
v___x_2932_ = lean_nat_add(v___x_2917_, v___y_2931_);
lean_dec(v___y_2931_);
lean_dec(v___x_2917_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v_l_2908_);
lean_ctor_set(v___x_2887_, 3, v_tree_2890_);
lean_ctor_set(v___x_2887_, 2, v_v_2892_);
lean_ctor_set(v___x_2887_, 1, v_k_2891_);
lean_ctor_set(v___x_2887_, 0, v___x_2932_);
v___x_2934_ = v___x_2887_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v___x_2932_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_k_2891_);
lean_ctor_set(v_reuseFailAlloc_2938_, 2, v_v_2892_);
lean_ctor_set(v_reuseFailAlloc_2938_, 3, v_tree_2890_);
lean_ctor_set(v_reuseFailAlloc_2938_, 4, v_l_2908_);
v___x_2934_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_nat_add(v___x_2884_, v_size_2910_);
if (!lean_is_scalar(v_r_2909_))
{
lean_object* v_size_2936_; 
v_size_2936_ = lean_ctor_get(v_r_2909_, 0);
lean_inc(v_size_2936_);
v___y_2920_ = v___x_2934_;
v___y_2921_ = v___x_2935_;
v___y_2922_ = v_size_2936_;
goto v___jp_2919_;
}
else
{
lean_object* v___x_2937_; 
v___x_2937_ = lean_unsigned_to_nat(0u);
v___y_2920_ = v___x_2934_;
v___y_2921_ = v___x_2935_;
v___y_2922_ = v___x_2937_;
goto v___jp_2919_;
}
}
}
}
}
else
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2951_; 
v___x_2947_ = lean_nat_add(v___x_2884_, v_size_2893_);
v___x_2948_ = lean_nat_add(v___x_2947_, v_size_2879_);
lean_dec(v_size_2879_);
v___x_2949_ = lean_nat_add(v___x_2947_, v_size_2905_);
lean_dec(v___x_2947_);
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 4, v_l_2882_);
lean_ctor_set(v___x_2903_, 3, v_tree_2890_);
lean_ctor_set(v___x_2903_, 2, v_v_2892_);
lean_ctor_set(v___x_2903_, 1, v_k_2891_);
lean_ctor_set(v___x_2903_, 0, v___x_2949_);
v___x_2951_ = v___x_2903_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v___x_2949_);
lean_ctor_set(v_reuseFailAlloc_2955_, 1, v_k_2891_);
lean_ctor_set(v_reuseFailAlloc_2955_, 2, v_v_2892_);
lean_ctor_set(v_reuseFailAlloc_2955_, 3, v_tree_2890_);
lean_ctor_set(v_reuseFailAlloc_2955_, 4, v_l_2882_);
v___x_2951_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
lean_object* v___x_2953_; 
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v_r_2883_);
lean_ctor_set(v___x_2887_, 3, v___x_2951_);
lean_ctor_set(v___x_2887_, 2, v_v_2881_);
lean_ctor_set(v___x_2887_, 1, v_k_2880_);
lean_ctor_set(v___x_2887_, 0, v___x_2948_);
v___x_2953_ = v___x_2887_;
goto v_reusejp_2952_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v___x_2948_);
lean_ctor_set(v_reuseFailAlloc_2954_, 1, v_k_2880_);
lean_ctor_set(v_reuseFailAlloc_2954_, 2, v_v_2881_);
lean_ctor_set(v_reuseFailAlloc_2954_, 3, v___x_2951_);
lean_ctor_set(v_reuseFailAlloc_2954_, 4, v_r_2883_);
v___x_2953_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2952_;
}
v_reusejp_2952_:
{
return v___x_2953_;
}
}
}
}
}
}
else
{
lean_object* v___x_2963_; uint8_t v_isShared_2964_; uint8_t v_isSharedCheck_3015_; 
lean_inc(v_r_2883_);
lean_inc(v_v_2881_);
lean_inc(v_k_2880_);
lean_inc(v_size_2879_);
v_isSharedCheck_3015_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_3015_ == 0)
{
lean_object* v_unused_3016_; lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; lean_object* v_unused_3020_; 
v_unused_3016_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_r_2704_, 2);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_r_2704_, 1);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_r_2704_, 0);
lean_dec(v_unused_3020_);
v___x_2963_ = v_r_2704_;
v_isShared_2964_ = v_isSharedCheck_3015_;
goto v_resetjp_2962_;
}
else
{
lean_dec(v_r_2704_);
v___x_2963_ = lean_box(0);
v_isShared_2964_ = v_isSharedCheck_3015_;
goto v_resetjp_2962_;
}
v_resetjp_2962_:
{
if (!lean_is_scalar(v_l_2882_))
{
if (!lean_is_scalar(v_r_2883_))
{
lean_object* v_k_2965_; lean_object* v_v_2966_; lean_object* v_size_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2971_; 
lean_inc(v_tree_2890_);
v_k_2965_ = lean_ctor_get(v___x_2889_, 0);
lean_inc(v_k_2965_);
v_v_2966_ = lean_ctor_get(v___x_2889_, 1);
lean_inc(v_v_2966_);
lean_dec_ref(v___x_2889_);
v_size_2967_ = lean_ctor_get(v_l_2882_, 0);
v___x_2968_ = lean_nat_add(v___x_2884_, v_size_2879_);
lean_dec(v_size_2879_);
v___x_2969_ = lean_nat_add(v___x_2884_, v_size_2967_);
if (v_isShared_2964_ == 0)
{
lean_ctor_set(v___x_2963_, 4, v_l_2882_);
lean_ctor_set(v___x_2963_, 3, v_tree_2890_);
lean_ctor_set(v___x_2963_, 2, v_v_2966_);
lean_ctor_set(v___x_2963_, 1, v_k_2965_);
lean_ctor_set(v___x_2963_, 0, v___x_2969_);
v___x_2971_ = v___x_2963_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v___x_2969_);
lean_ctor_set(v_reuseFailAlloc_2975_, 1, v_k_2965_);
lean_ctor_set(v_reuseFailAlloc_2975_, 2, v_v_2966_);
lean_ctor_set(v_reuseFailAlloc_2975_, 3, v_tree_2890_);
lean_ctor_set(v_reuseFailAlloc_2975_, 4, v_l_2882_);
v___x_2971_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
lean_object* v___x_2973_; 
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v_r_2883_);
lean_ctor_set(v___x_2887_, 3, v___x_2971_);
lean_ctor_set(v___x_2887_, 2, v_v_2881_);
lean_ctor_set(v___x_2887_, 1, v_k_2880_);
lean_ctor_set(v___x_2887_, 0, v___x_2968_);
v___x_2973_ = v___x_2887_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2968_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v_k_2880_);
lean_ctor_set(v_reuseFailAlloc_2974_, 2, v_v_2881_);
lean_ctor_set(v_reuseFailAlloc_2974_, 3, v___x_2971_);
lean_ctor_set(v_reuseFailAlloc_2974_, 4, v_r_2883_);
v___x_2973_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
return v___x_2973_;
}
}
}
else
{
lean_object* v_k_2976_; lean_object* v_v_2977_; lean_object* v_k_2978_; lean_object* v_v_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_2993_; 
lean_dec(v_size_2879_);
v_k_2976_ = lean_ctor_get(v___x_2889_, 0);
lean_inc(v_k_2976_);
v_v_2977_ = lean_ctor_get(v___x_2889_, 1);
lean_inc(v_v_2977_);
lean_dec_ref(v___x_2889_);
v_k_2978_ = lean_ctor_get(v_l_2882_, 1);
v_v_2979_ = lean_ctor_get(v_l_2882_, 2);
v_isSharedCheck_2993_ = !lean_is_exclusive(v_l_2882_);
if (v_isSharedCheck_2993_ == 0)
{
lean_object* v_unused_2994_; lean_object* v_unused_2995_; lean_object* v_unused_2996_; 
v_unused_2994_ = lean_ctor_get(v_l_2882_, 4);
lean_dec(v_unused_2994_);
v_unused_2995_ = lean_ctor_get(v_l_2882_, 3);
lean_dec(v_unused_2995_);
v_unused_2996_ = lean_ctor_get(v_l_2882_, 0);
lean_dec(v_unused_2996_);
v___x_2981_ = v_l_2882_;
v_isShared_2982_ = v_isSharedCheck_2993_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_v_2979_);
lean_inc(v_k_2978_);
lean_dec(v_l_2882_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_2993_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v___x_2983_; lean_object* v___x_2985_; 
v___x_2983_ = lean_unsigned_to_nat(3u);
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 4, v_r_2883_);
lean_ctor_set(v___x_2981_, 3, v_r_2883_);
lean_ctor_set(v___x_2981_, 2, v_v_2977_);
lean_ctor_set(v___x_2981_, 1, v_k_2976_);
lean_ctor_set(v___x_2981_, 0, v___x_2884_);
v___x_2985_ = v___x_2981_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___x_2884_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v_k_2976_);
lean_ctor_set(v_reuseFailAlloc_2992_, 2, v_v_2977_);
lean_ctor_set(v_reuseFailAlloc_2992_, 3, v_r_2883_);
lean_ctor_set(v_reuseFailAlloc_2992_, 4, v_r_2883_);
v___x_2985_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
lean_object* v___x_2987_; 
if (v_isShared_2964_ == 0)
{
lean_ctor_set(v___x_2963_, 3, v_r_2883_);
lean_ctor_set(v___x_2963_, 0, v___x_2884_);
v___x_2987_ = v___x_2963_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2884_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_k_2880_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v_v_2881_);
lean_ctor_set(v_reuseFailAlloc_2991_, 3, v_r_2883_);
lean_ctor_set(v_reuseFailAlloc_2991_, 4, v_r_2883_);
v___x_2987_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
lean_object* v___x_2989_; 
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v___x_2987_);
lean_ctor_set(v___x_2887_, 3, v___x_2985_);
lean_ctor_set(v___x_2887_, 2, v_v_2979_);
lean_ctor_set(v___x_2887_, 1, v_k_2978_);
lean_ctor_set(v___x_2887_, 0, v___x_2983_);
v___x_2989_ = v___x_2887_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v___x_2983_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v_k_2978_);
lean_ctor_set(v_reuseFailAlloc_2990_, 2, v_v_2979_);
lean_ctor_set(v_reuseFailAlloc_2990_, 3, v___x_2985_);
lean_ctor_set(v_reuseFailAlloc_2990_, 4, v___x_2987_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2883_))
{
lean_object* v_k_2997_; lean_object* v_v_2998_; lean_object* v___x_2999_; lean_object* v___x_3001_; 
lean_dec(v_size_2879_);
v_k_2997_ = lean_ctor_get(v___x_2889_, 0);
lean_inc(v_k_2997_);
v_v_2998_ = lean_ctor_get(v___x_2889_, 1);
lean_inc(v_v_2998_);
lean_dec_ref(v___x_2889_);
v___x_2999_ = lean_unsigned_to_nat(3u);
if (v_isShared_2964_ == 0)
{
lean_ctor_set(v___x_2963_, 4, v_l_2882_);
lean_ctor_set(v___x_2963_, 2, v_v_2998_);
lean_ctor_set(v___x_2963_, 1, v_k_2997_);
lean_ctor_set(v___x_2963_, 0, v___x_2884_);
v___x_3001_ = v___x_2963_;
goto v_reusejp_3000_;
}
else
{
lean_object* v_reuseFailAlloc_3005_; 
v_reuseFailAlloc_3005_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3005_, 0, v___x_2884_);
lean_ctor_set(v_reuseFailAlloc_3005_, 1, v_k_2997_);
lean_ctor_set(v_reuseFailAlloc_3005_, 2, v_v_2998_);
lean_ctor_set(v_reuseFailAlloc_3005_, 3, v_l_2882_);
lean_ctor_set(v_reuseFailAlloc_3005_, 4, v_l_2882_);
v___x_3001_ = v_reuseFailAlloc_3005_;
goto v_reusejp_3000_;
}
v_reusejp_3000_:
{
lean_object* v___x_3003_; 
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v_r_2883_);
lean_ctor_set(v___x_2887_, 3, v___x_3001_);
lean_ctor_set(v___x_2887_, 2, v_v_2881_);
lean_ctor_set(v___x_2887_, 1, v_k_2880_);
lean_ctor_set(v___x_2887_, 0, v___x_2999_);
v___x_3003_ = v___x_2887_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3004_; 
v_reuseFailAlloc_3004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3004_, 0, v___x_2999_);
lean_ctor_set(v_reuseFailAlloc_3004_, 1, v_k_2880_);
lean_ctor_set(v_reuseFailAlloc_3004_, 2, v_v_2881_);
lean_ctor_set(v_reuseFailAlloc_3004_, 3, v___x_3001_);
lean_ctor_set(v_reuseFailAlloc_3004_, 4, v_r_2883_);
v___x_3003_ = v_reuseFailAlloc_3004_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
return v___x_3003_;
}
}
}
else
{
lean_object* v_k_3006_; lean_object* v_v_3007_; lean_object* v___x_3009_; 
v_k_3006_ = lean_ctor_get(v___x_2889_, 0);
lean_inc(v_k_3006_);
v_v_3007_ = lean_ctor_get(v___x_2889_, 1);
lean_inc(v_v_3007_);
lean_dec_ref(v___x_2889_);
if (v_isShared_2964_ == 0)
{
lean_ctor_set(v___x_2963_, 3, v_r_2883_);
v___x_3009_ = v___x_2963_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v_size_2879_);
lean_ctor_set(v_reuseFailAlloc_3014_, 1, v_k_2880_);
lean_ctor_set(v_reuseFailAlloc_3014_, 2, v_v_2881_);
lean_ctor_set(v_reuseFailAlloc_3014_, 3, v_r_2883_);
lean_ctor_set(v_reuseFailAlloc_3014_, 4, v_r_2883_);
v___x_3009_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
lean_object* v___x_3010_; lean_object* v___x_3012_; 
v___x_3010_ = lean_unsigned_to_nat(2u);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v___x_3009_);
lean_ctor_set(v___x_2887_, 3, v_r_2883_);
lean_ctor_set(v___x_2887_, 2, v_v_3007_);
lean_ctor_set(v___x_2887_, 1, v_k_3006_);
lean_ctor_set(v___x_2887_, 0, v___x_3010_);
v___x_3012_ = v___x_2887_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v___x_3010_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v_k_3006_);
lean_ctor_set(v_reuseFailAlloc_3013_, 2, v_v_3007_);
lean_ctor_set(v_reuseFailAlloc_3013_, 3, v_r_2883_);
lean_ctor_set(v_reuseFailAlloc_3013_, 4, v___x_3009_);
v___x_3012_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
return v___x_3012_;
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
lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3170_; 
lean_inc(v_r_2883_);
lean_inc(v_v_2881_);
lean_inc(v_k_2880_);
v_isSharedCheck_3170_ = !lean_is_exclusive(v_r_2704_);
if (v_isSharedCheck_3170_ == 0)
{
lean_object* v_unused_3171_; lean_object* v_unused_3172_; lean_object* v_unused_3173_; lean_object* v_unused_3174_; lean_object* v_unused_3175_; 
v_unused_3171_ = lean_ctor_get(v_r_2704_, 4);
lean_dec(v_unused_3171_);
v_unused_3172_ = lean_ctor_get(v_r_2704_, 3);
lean_dec(v_unused_3172_);
v_unused_3173_ = lean_ctor_get(v_r_2704_, 2);
lean_dec(v_unused_3173_);
v_unused_3174_ = lean_ctor_get(v_r_2704_, 1);
lean_dec(v_unused_3174_);
v_unused_3175_ = lean_ctor_get(v_r_2704_, 0);
lean_dec(v_unused_3175_);
v___x_3028_ = v_r_2704_;
v_isShared_3029_ = v_isSharedCheck_3170_;
goto v_resetjp_3027_;
}
else
{
lean_dec(v_r_2704_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3170_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v___x_3030_; lean_object* v_tree_3031_; 
v___x_3030_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2880_, v_v_2881_, v_l_2882_, v_r_2883_);
v_tree_3031_ = lean_ctor_get(v___x_3030_, 2);
if (!lean_is_scalar(v_tree_3031_))
{
lean_object* v_k_3032_; lean_object* v_v_3033_; lean_object* v_size_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; 
lean_inc_ref(v_tree_3031_);
v_k_3032_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_k_3032_);
v_v_3033_ = lean_ctor_get(v___x_3030_, 1);
lean_inc(v_v_3033_);
lean_dec_ref(v___x_3030_);
v_size_3034_ = lean_ctor_get(v_tree_3031_, 0);
v___x_3035_ = lean_unsigned_to_nat(3u);
v___x_3036_ = lean_nat_mul(v___x_3035_, v_size_3034_);
v___x_3037_ = lean_nat_dec_lt(v___x_3036_, v_size_2874_);
lean_dec(v___x_3036_);
if (v___x_3037_ == 0)
{
lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3041_; 
lean_dec(v_r_2878_);
v___x_3038_ = lean_nat_add(v___x_2884_, v_size_2874_);
v___x_3039_ = lean_nat_add(v___x_3038_, v_size_3034_);
lean_dec(v___x_3038_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v_tree_3031_);
lean_ctor_set(v___x_3028_, 3, v_l_2703_);
lean_ctor_set(v___x_3028_, 2, v_v_3033_);
lean_ctor_set(v___x_3028_, 1, v_k_3032_);
lean_ctor_set(v___x_3028_, 0, v___x_3039_);
v___x_3041_ = v___x_3028_;
goto v_reusejp_3040_;
}
else
{
lean_object* v_reuseFailAlloc_3042_; 
v_reuseFailAlloc_3042_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3042_, 0, v___x_3039_);
lean_ctor_set(v_reuseFailAlloc_3042_, 1, v_k_3032_);
lean_ctor_set(v_reuseFailAlloc_3042_, 2, v_v_3033_);
lean_ctor_set(v_reuseFailAlloc_3042_, 3, v_l_2703_);
lean_ctor_set(v_reuseFailAlloc_3042_, 4, v_tree_3031_);
v___x_3041_ = v_reuseFailAlloc_3042_;
goto v_reusejp_3040_;
}
v_reusejp_3040_:
{
return v___x_3041_;
}
}
else
{
lean_object* v___x_3044_; uint8_t v_isShared_3045_; uint8_t v_isSharedCheck_3099_; 
lean_inc(v_l_2877_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
lean_inc(v_size_2874_);
v_isSharedCheck_3099_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3099_ == 0)
{
lean_object* v_unused_3100_; lean_object* v_unused_3101_; lean_object* v_unused_3102_; lean_object* v_unused_3103_; lean_object* v_unused_3104_; 
v_unused_3100_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3101_);
v_unused_3102_ = lean_ctor_get(v_l_2703_, 2);
lean_dec(v_unused_3102_);
v_unused_3103_ = lean_ctor_get(v_l_2703_, 1);
lean_dec(v_unused_3103_);
v_unused_3104_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3104_);
v___x_3044_ = v_l_2703_;
v_isShared_3045_ = v_isSharedCheck_3099_;
goto v_resetjp_3043_;
}
else
{
lean_dec(v_l_2703_);
v___x_3044_ = lean_box(0);
v_isShared_3045_ = v_isSharedCheck_3099_;
goto v_resetjp_3043_;
}
v_resetjp_3043_:
{
lean_object* v_size_3046_; lean_object* v_size_3047_; lean_object* v_k_3048_; lean_object* v_v_3049_; lean_object* v_l_3050_; lean_object* v_r_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; uint8_t v___x_3054_; 
v_size_3046_ = lean_ctor_get(v_l_2877_, 0);
v_size_3047_ = lean_ctor_get(v_r_2878_, 0);
v_k_3048_ = lean_ctor_get(v_r_2878_, 1);
v_v_3049_ = lean_ctor_get(v_r_2878_, 2);
v_l_3050_ = lean_ctor_get(v_r_2878_, 3);
v_r_3051_ = lean_ctor_get(v_r_2878_, 4);
v___x_3052_ = lean_unsigned_to_nat(2u);
v___x_3053_ = lean_nat_mul(v___x_3052_, v_size_3046_);
v___x_3054_ = lean_nat_dec_lt(v_size_3047_, v___x_3053_);
lean_dec(v___x_3053_);
if (v___x_3054_ == 0)
{
lean_object* v___x_3056_; uint8_t v_isShared_3057_; uint8_t v_isSharedCheck_3083_; 
lean_inc(v_r_3051_);
lean_inc(v_l_3050_);
lean_inc(v_v_3049_);
lean_inc(v_k_3048_);
v_isSharedCheck_3083_ = !lean_is_exclusive(v_r_2878_);
if (v_isSharedCheck_3083_ == 0)
{
lean_object* v_unused_3084_; lean_object* v_unused_3085_; lean_object* v_unused_3086_; lean_object* v_unused_3087_; lean_object* v_unused_3088_; 
v_unused_3084_ = lean_ctor_get(v_r_2878_, 4);
lean_dec(v_unused_3084_);
v_unused_3085_ = lean_ctor_get(v_r_2878_, 3);
lean_dec(v_unused_3085_);
v_unused_3086_ = lean_ctor_get(v_r_2878_, 2);
lean_dec(v_unused_3086_);
v_unused_3087_ = lean_ctor_get(v_r_2878_, 1);
lean_dec(v_unused_3087_);
v_unused_3088_ = lean_ctor_get(v_r_2878_, 0);
lean_dec(v_unused_3088_);
v___x_3056_ = v_r_2878_;
v_isShared_3057_ = v_isSharedCheck_3083_;
goto v_resetjp_3055_;
}
else
{
lean_dec(v_r_2878_);
v___x_3056_ = lean_box(0);
v_isShared_3057_ = v_isSharedCheck_3083_;
goto v_resetjp_3055_;
}
v_resetjp_3055_:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___x_3071_; lean_object* v___y_3073_; 
v___x_3058_ = lean_nat_add(v___x_2884_, v_size_2874_);
lean_dec(v_size_2874_);
v___x_3059_ = lean_nat_add(v___x_3058_, v_size_3034_);
lean_dec(v___x_3058_);
v___x_3071_ = lean_nat_add(v___x_2884_, v_size_3046_);
if (!lean_is_scalar(v_l_3050_))
{
lean_object* v_size_3081_; 
v_size_3081_ = lean_ctor_get(v_l_3050_, 0);
lean_inc(v_size_3081_);
v___y_3073_ = v_size_3081_;
goto v___jp_3072_;
}
else
{
lean_object* v___x_3082_; 
v___x_3082_ = lean_unsigned_to_nat(0u);
v___y_3073_ = v___x_3082_;
goto v___jp_3072_;
}
v___jp_3060_:
{
lean_object* v___x_3064_; lean_object* v___x_3066_; 
v___x_3064_ = lean_nat_add(v___y_3061_, v___y_3063_);
lean_dec(v___y_3063_);
lean_dec(v___y_3061_);
if (v_isShared_3057_ == 0)
{
lean_ctor_set(v___x_3056_, 4, v_tree_3031_);
lean_ctor_set(v___x_3056_, 3, v_r_3051_);
lean_ctor_set(v___x_3056_, 2, v_v_3033_);
lean_ctor_set(v___x_3056_, 1, v_k_3032_);
lean_ctor_set(v___x_3056_, 0, v___x_3064_);
v___x_3066_ = v___x_3056_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v___x_3064_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v_k_3032_);
lean_ctor_set(v_reuseFailAlloc_3070_, 2, v_v_3033_);
lean_ctor_set(v_reuseFailAlloc_3070_, 3, v_r_3051_);
lean_ctor_set(v_reuseFailAlloc_3070_, 4, v_tree_3031_);
v___x_3066_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
lean_object* v___x_3068_; 
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v___x_3066_);
lean_ctor_set(v___x_3028_, 3, v___y_3062_);
lean_ctor_set(v___x_3028_, 2, v_v_3049_);
lean_ctor_set(v___x_3028_, 1, v_k_3048_);
lean_ctor_set(v___x_3028_, 0, v___x_3059_);
v___x_3068_ = v___x_3028_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v_k_3048_);
lean_ctor_set(v_reuseFailAlloc_3069_, 2, v_v_3049_);
lean_ctor_set(v_reuseFailAlloc_3069_, 3, v___y_3062_);
lean_ctor_set(v_reuseFailAlloc_3069_, 4, v___x_3066_);
v___x_3068_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
return v___x_3068_;
}
}
}
v___jp_3072_:
{
lean_object* v___x_3074_; lean_object* v___x_3076_; 
v___x_3074_ = lean_nat_add(v___x_3071_, v___y_3073_);
lean_dec(v___y_3073_);
lean_dec(v___x_3071_);
if (v_isShared_3045_ == 0)
{
lean_ctor_set(v___x_3044_, 4, v_l_3050_);
lean_ctor_set(v___x_3044_, 0, v___x_3074_);
v___x_3076_ = v___x_3044_;
goto v_reusejp_3075_;
}
else
{
lean_object* v_reuseFailAlloc_3080_; 
v_reuseFailAlloc_3080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3080_, 0, v___x_3074_);
lean_ctor_set(v_reuseFailAlloc_3080_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_3080_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_3080_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3080_, 4, v_l_3050_);
v___x_3076_ = v_reuseFailAlloc_3080_;
goto v_reusejp_3075_;
}
v_reusejp_3075_:
{
lean_object* v___x_3077_; 
v___x_3077_ = lean_nat_add(v___x_2884_, v_size_3034_);
if (!lean_is_scalar(v_r_3051_))
{
lean_object* v_size_3078_; 
v_size_3078_ = lean_ctor_get(v_r_3051_, 0);
lean_inc(v_size_3078_);
v___y_3061_ = v___x_3077_;
v___y_3062_ = v___x_3076_;
v___y_3063_ = v_size_3078_;
goto v___jp_3060_;
}
else
{
lean_object* v___x_3079_; 
v___x_3079_ = lean_unsigned_to_nat(0u);
v___y_3061_ = v___x_3077_;
v___y_3062_ = v___x_3076_;
v___y_3063_ = v___x_3079_;
goto v___jp_3060_;
}
}
}
}
}
else
{
lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3094_; 
v___x_3089_ = lean_nat_add(v___x_2884_, v_size_2874_);
lean_dec(v_size_2874_);
v___x_3090_ = lean_nat_add(v___x_3089_, v_size_3034_);
lean_dec(v___x_3089_);
v___x_3091_ = lean_nat_add(v___x_2884_, v_size_3034_);
v___x_3092_ = lean_nat_add(v___x_3091_, v_size_3047_);
lean_dec(v___x_3091_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v_tree_3031_);
lean_ctor_set(v___x_3028_, 3, v_r_2878_);
lean_ctor_set(v___x_3028_, 2, v_v_3033_);
lean_ctor_set(v___x_3028_, 1, v_k_3032_);
lean_ctor_set(v___x_3028_, 0, v___x_3092_);
v___x_3094_ = v___x_3028_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3098_; 
v_reuseFailAlloc_3098_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3098_, 0, v___x_3092_);
lean_ctor_set(v_reuseFailAlloc_3098_, 1, v_k_3032_);
lean_ctor_set(v_reuseFailAlloc_3098_, 2, v_v_3033_);
lean_ctor_set(v_reuseFailAlloc_3098_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_3098_, 4, v_tree_3031_);
v___x_3094_ = v_reuseFailAlloc_3098_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
lean_object* v___x_3096_; 
if (v_isShared_3045_ == 0)
{
lean_ctor_set(v___x_3044_, 4, v___x_3094_);
lean_ctor_set(v___x_3044_, 0, v___x_3090_);
v___x_3096_ = v___x_3044_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3097_; 
v_reuseFailAlloc_3097_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3097_, 0, v___x_3090_);
lean_ctor_set(v_reuseFailAlloc_3097_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_3097_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_3097_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3097_, 4, v___x_3094_);
v___x_3096_ = v_reuseFailAlloc_3097_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
return v___x_3096_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_2877_))
{
lean_object* v___x_3106_; uint8_t v_isShared_3107_; uint8_t v_isSharedCheck_3128_; 
lean_inc_ref(v_l_2877_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
lean_inc(v_size_2874_);
v_isSharedCheck_3128_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3128_ == 0)
{
lean_object* v_unused_3129_; lean_object* v_unused_3130_; lean_object* v_unused_3131_; lean_object* v_unused_3132_; lean_object* v_unused_3133_; 
v_unused_3129_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3129_);
v_unused_3130_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3130_);
v_unused_3131_ = lean_ctor_get(v_l_2703_, 2);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v_l_2703_, 1);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3133_);
v___x_3106_ = v_l_2703_;
v_isShared_3107_ = v_isSharedCheck_3128_;
goto v_resetjp_3105_;
}
else
{
lean_dec(v_l_2703_);
v___x_3106_ = lean_box(0);
v_isShared_3107_ = v_isSharedCheck_3128_;
goto v_resetjp_3105_;
}
v_resetjp_3105_:
{
if (!lean_is_scalar(v_r_2878_))
{
lean_object* v_k_3108_; lean_object* v_v_3109_; lean_object* v_size_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3114_; 
lean_inc(v_tree_3031_);
v_k_3108_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_k_3108_);
v_v_3109_ = lean_ctor_get(v___x_3030_, 1);
lean_inc(v_v_3109_);
lean_dec_ref(v___x_3030_);
v_size_3110_ = lean_ctor_get(v_r_2878_, 0);
v___x_3111_ = lean_nat_add(v___x_2884_, v_size_2874_);
lean_dec(v_size_2874_);
v___x_3112_ = lean_nat_add(v___x_2884_, v_size_3110_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v_tree_3031_);
lean_ctor_set(v___x_3028_, 3, v_r_2878_);
lean_ctor_set(v___x_3028_, 2, v_v_3109_);
lean_ctor_set(v___x_3028_, 1, v_k_3108_);
lean_ctor_set(v___x_3028_, 0, v___x_3112_);
v___x_3114_ = v___x_3028_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v___x_3112_);
lean_ctor_set(v_reuseFailAlloc_3118_, 1, v_k_3108_);
lean_ctor_set(v_reuseFailAlloc_3118_, 2, v_v_3109_);
lean_ctor_set(v_reuseFailAlloc_3118_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_3118_, 4, v_tree_3031_);
v___x_3114_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
lean_object* v___x_3116_; 
if (v_isShared_3107_ == 0)
{
lean_ctor_set(v___x_3106_, 4, v___x_3114_);
lean_ctor_set(v___x_3106_, 0, v___x_3111_);
v___x_3116_ = v___x_3106_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v___x_3111_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_3117_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_3117_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3117_, 4, v___x_3114_);
v___x_3116_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
return v___x_3116_;
}
}
}
else
{
lean_object* v_k_3119_; lean_object* v_v_3120_; lean_object* v___x_3121_; lean_object* v___x_3123_; 
lean_dec(v_size_2874_);
v_k_3119_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_k_3119_);
v_v_3120_ = lean_ctor_get(v___x_3030_, 1);
lean_inc(v_v_3120_);
lean_dec_ref(v___x_3030_);
v___x_3121_ = lean_unsigned_to_nat(3u);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v_r_2878_);
lean_ctor_set(v___x_3028_, 3, v_r_2878_);
lean_ctor_set(v___x_3028_, 2, v_v_3120_);
lean_ctor_set(v___x_3028_, 1, v_k_3119_);
lean_ctor_set(v___x_3028_, 0, v___x_2884_);
v___x_3123_ = v___x_3028_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___x_2884_);
lean_ctor_set(v_reuseFailAlloc_3127_, 1, v_k_3119_);
lean_ctor_set(v_reuseFailAlloc_3127_, 2, v_v_3120_);
lean_ctor_set(v_reuseFailAlloc_3127_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_3127_, 4, v_r_2878_);
v___x_3123_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
lean_object* v___x_3125_; 
if (v_isShared_3107_ == 0)
{
lean_ctor_set(v___x_3106_, 4, v___x_3123_);
lean_ctor_set(v___x_3106_, 0, v___x_3121_);
v___x_3125_ = v___x_3106_;
goto v_reusejp_3124_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v___x_3121_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3126_, 4, v___x_3123_);
v___x_3125_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3124_;
}
v_reusejp_3124_:
{
return v___x_3125_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2878_))
{
lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3158_; 
lean_inc(v_l_2877_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
v_isSharedCheck_3158_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3158_ == 0)
{
lean_object* v_unused_3159_; lean_object* v_unused_3160_; lean_object* v_unused_3161_; lean_object* v_unused_3162_; lean_object* v_unused_3163_; 
v_unused_3159_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3159_);
v_unused_3160_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3160_);
v_unused_3161_ = lean_ctor_get(v_l_2703_, 2);
lean_dec(v_unused_3161_);
v_unused_3162_ = lean_ctor_get(v_l_2703_, 1);
lean_dec(v_unused_3162_);
v_unused_3163_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3163_);
v___x_3135_ = v_l_2703_;
v_isShared_3136_ = v_isSharedCheck_3158_;
goto v_resetjp_3134_;
}
else
{
lean_dec(v_l_2703_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3158_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v_k_3137_; lean_object* v_v_3138_; lean_object* v_k_3139_; lean_object* v_v_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3154_; 
v_k_3137_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_k_3137_);
v_v_3138_ = lean_ctor_get(v___x_3030_, 1);
lean_inc(v_v_3138_);
lean_dec_ref(v___x_3030_);
v_k_3139_ = lean_ctor_get(v_r_2878_, 1);
v_v_3140_ = lean_ctor_get(v_r_2878_, 2);
v_isSharedCheck_3154_ = !lean_is_exclusive(v_r_2878_);
if (v_isSharedCheck_3154_ == 0)
{
lean_object* v_unused_3155_; lean_object* v_unused_3156_; lean_object* v_unused_3157_; 
v_unused_3155_ = lean_ctor_get(v_r_2878_, 4);
lean_dec(v_unused_3155_);
v_unused_3156_ = lean_ctor_get(v_r_2878_, 3);
lean_dec(v_unused_3156_);
v_unused_3157_ = lean_ctor_get(v_r_2878_, 0);
lean_dec(v_unused_3157_);
v___x_3142_ = v_r_2878_;
v_isShared_3143_ = v_isSharedCheck_3154_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_v_3140_);
lean_inc(v_k_3139_);
lean_dec(v_r_2878_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3154_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v___x_3144_; lean_object* v___x_3146_; 
v___x_3144_ = lean_unsigned_to_nat(3u);
if (v_isShared_3143_ == 0)
{
lean_ctor_set(v___x_3142_, 4, v_l_2877_);
lean_ctor_set(v___x_3142_, 3, v_l_2877_);
lean_ctor_set(v___x_3142_, 2, v_v_2876_);
lean_ctor_set(v___x_3142_, 1, v_k_2875_);
lean_ctor_set(v___x_3142_, 0, v___x_2884_);
v___x_3146_ = v___x_3142_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v___x_2884_);
lean_ctor_set(v_reuseFailAlloc_3153_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_3153_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_3153_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3153_, 4, v_l_2877_);
v___x_3146_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
lean_object* v___x_3148_; 
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v_l_2877_);
lean_ctor_set(v___x_3028_, 3, v_l_2877_);
lean_ctor_set(v___x_3028_, 2, v_v_3138_);
lean_ctor_set(v___x_3028_, 1, v_k_3137_);
lean_ctor_set(v___x_3028_, 0, v___x_2884_);
v___x_3148_ = v___x_3028_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v___x_2884_);
lean_ctor_set(v_reuseFailAlloc_3152_, 1, v_k_3137_);
lean_ctor_set(v_reuseFailAlloc_3152_, 2, v_v_3138_);
lean_ctor_set(v_reuseFailAlloc_3152_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3152_, 4, v_l_2877_);
v___x_3148_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
lean_object* v___x_3150_; 
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 4, v___x_3148_);
lean_ctor_set(v___x_3135_, 3, v___x_3146_);
lean_ctor_set(v___x_3135_, 2, v_v_3140_);
lean_ctor_set(v___x_3135_, 1, v_k_3139_);
lean_ctor_set(v___x_3135_, 0, v___x_3144_);
v___x_3150_ = v___x_3135_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3151_; 
v_reuseFailAlloc_3151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3151_, 0, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3151_, 1, v_k_3139_);
lean_ctor_set(v_reuseFailAlloc_3151_, 2, v_v_3140_);
lean_ctor_set(v_reuseFailAlloc_3151_, 3, v___x_3146_);
lean_ctor_set(v_reuseFailAlloc_3151_, 4, v___x_3148_);
v___x_3150_ = v_reuseFailAlloc_3151_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
return v___x_3150_;
}
}
}
}
}
}
else
{
lean_object* v_k_3164_; lean_object* v_v_3165_; lean_object* v___x_3166_; lean_object* v___x_3168_; 
v_k_3164_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_k_3164_);
v_v_3165_ = lean_ctor_get(v___x_3030_, 1);
lean_inc(v_v_3165_);
lean_dec_ref(v___x_3030_);
v___x_3166_ = lean_unsigned_to_nat(2u);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 4, v_r_2878_);
lean_ctor_set(v___x_3028_, 3, v_l_2703_);
lean_ctor_set(v___x_3028_, 2, v_v_3165_);
lean_ctor_set(v___x_3028_, 1, v_k_3164_);
lean_ctor_set(v___x_3028_, 0, v___x_3166_);
v___x_3168_ = v___x_3028_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v___x_3166_);
lean_ctor_set(v_reuseFailAlloc_3169_, 1, v_k_3164_);
lean_ctor_set(v_reuseFailAlloc_3169_, 2, v_v_3165_);
lean_ctor_set(v_reuseFailAlloc_3169_, 3, v_l_2703_);
lean_ctor_set(v_reuseFailAlloc_3169_, 4, v_r_2878_);
v___x_3168_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
return v___x_3168_;
}
}
}
}
}
}
}
else
{
return v_l_2703_;
}
}
else
{
return v_r_2704_;
}
}
case 2:
{
lean_object* v_impl_3176_; lean_object* v___x_3177_; 
v_impl_3176_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(v_k_2699_, v_r_2704_);
v___x_3177_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_3176_))
{
if (!lean_is_scalar(v_l_2703_))
{
lean_object* v_size_3178_; lean_object* v_size_3179_; lean_object* v_k_3180_; lean_object* v_v_3181_; lean_object* v_l_3182_; lean_object* v_r_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; uint8_t v___x_3186_; 
v_size_3178_ = lean_ctor_get(v_impl_3176_, 0);
v_size_3179_ = lean_ctor_get(v_l_2703_, 0);
v_k_3180_ = lean_ctor_get(v_l_2703_, 1);
v_v_3181_ = lean_ctor_get(v_l_2703_, 2);
v_l_3182_ = lean_ctor_get(v_l_2703_, 3);
v_r_3183_ = lean_ctor_get(v_l_2703_, 4);
lean_inc(v_r_3183_);
v___x_3184_ = lean_unsigned_to_nat(3u);
v___x_3185_ = lean_nat_mul(v___x_3184_, v_size_3178_);
v___x_3186_ = lean_nat_dec_lt(v___x_3185_, v_size_3179_);
lean_dec(v___x_3185_);
if (v___x_3186_ == 0)
{
lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3190_; 
lean_dec(v_r_3183_);
v___x_3187_ = lean_nat_add(v___x_3177_, v_size_3179_);
v___x_3188_ = lean_nat_add(v___x_3187_, v_size_3178_);
lean_dec(v___x_3187_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_impl_3176_);
lean_ctor_set(v___x_2706_, 0, v___x_3188_);
v___x_3190_ = v___x_2706_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v___x_3188_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3191_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3191_, 3, v_l_2703_);
lean_ctor_set(v_reuseFailAlloc_3191_, 4, v_impl_3176_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
return v___x_3190_;
}
}
else
{
lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3248_; 
lean_inc(v_l_3182_);
lean_inc(v_v_3181_);
lean_inc(v_k_3180_);
lean_inc(v_size_3179_);
v_isSharedCheck_3248_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3248_ == 0)
{
lean_object* v_unused_3249_; lean_object* v_unused_3250_; lean_object* v_unused_3251_; lean_object* v_unused_3252_; lean_object* v_unused_3253_; 
v_unused_3249_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3249_);
v_unused_3250_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3250_);
v_unused_3251_ = lean_ctor_get(v_l_2703_, 2);
lean_dec(v_unused_3251_);
v_unused_3252_ = lean_ctor_get(v_l_2703_, 1);
lean_dec(v_unused_3252_);
v_unused_3253_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3253_);
v___x_3193_ = v_l_2703_;
v_isShared_3194_ = v_isSharedCheck_3248_;
goto v_resetjp_3192_;
}
else
{
lean_dec(v_l_2703_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3248_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
lean_object* v_size_3195_; lean_object* v_size_3196_; lean_object* v_k_3197_; lean_object* v_v_3198_; lean_object* v_l_3199_; lean_object* v_r_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; uint8_t v___x_3203_; 
v_size_3195_ = lean_ctor_get(v_l_3182_, 0);
v_size_3196_ = lean_ctor_get(v_r_3183_, 0);
v_k_3197_ = lean_ctor_get(v_r_3183_, 1);
v_v_3198_ = lean_ctor_get(v_r_3183_, 2);
v_l_3199_ = lean_ctor_get(v_r_3183_, 3);
v_r_3200_ = lean_ctor_get(v_r_3183_, 4);
v___x_3201_ = lean_unsigned_to_nat(2u);
v___x_3202_ = lean_nat_mul(v___x_3201_, v_size_3195_);
v___x_3203_ = lean_nat_dec_lt(v_size_3196_, v___x_3202_);
lean_dec(v___x_3202_);
if (v___x_3203_ == 0)
{
lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3232_; 
lean_inc(v_r_3200_);
lean_inc(v_l_3199_);
lean_inc(v_v_3198_);
lean_inc(v_k_3197_);
v_isSharedCheck_3232_ = !lean_is_exclusive(v_r_3183_);
if (v_isSharedCheck_3232_ == 0)
{
lean_object* v_unused_3233_; lean_object* v_unused_3234_; lean_object* v_unused_3235_; lean_object* v_unused_3236_; lean_object* v_unused_3237_; 
v_unused_3233_ = lean_ctor_get(v_r_3183_, 4);
lean_dec(v_unused_3233_);
v_unused_3234_ = lean_ctor_get(v_r_3183_, 3);
lean_dec(v_unused_3234_);
v_unused_3235_ = lean_ctor_get(v_r_3183_, 2);
lean_dec(v_unused_3235_);
v_unused_3236_ = lean_ctor_get(v_r_3183_, 1);
lean_dec(v_unused_3236_);
v_unused_3237_ = lean_ctor_get(v_r_3183_, 0);
lean_dec(v_unused_3237_);
v___x_3205_ = v_r_3183_;
v_isShared_3206_ = v_isSharedCheck_3232_;
goto v_resetjp_3204_;
}
else
{
lean_dec(v_r_3183_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3232_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___x_3220_; lean_object* v___y_3222_; 
v___x_3207_ = lean_nat_add(v___x_3177_, v_size_3179_);
lean_dec(v_size_3179_);
v___x_3208_ = lean_nat_add(v___x_3207_, v_size_3178_);
lean_dec(v___x_3207_);
v___x_3220_ = lean_nat_add(v___x_3177_, v_size_3195_);
if (!lean_is_scalar(v_l_3199_))
{
lean_object* v_size_3230_; 
v_size_3230_ = lean_ctor_get(v_l_3199_, 0);
lean_inc(v_size_3230_);
v___y_3222_ = v_size_3230_;
goto v___jp_3221_;
}
else
{
lean_object* v___x_3231_; 
v___x_3231_ = lean_unsigned_to_nat(0u);
v___y_3222_ = v___x_3231_;
goto v___jp_3221_;
}
v___jp_3209_:
{
lean_object* v___x_3213_; lean_object* v___x_3215_; 
v___x_3213_ = lean_nat_add(v___y_3210_, v___y_3212_);
lean_dec(v___y_3212_);
lean_dec(v___y_3210_);
if (v_isShared_3206_ == 0)
{
lean_ctor_set(v___x_3205_, 4, v_impl_3176_);
lean_ctor_set(v___x_3205_, 3, v_r_3200_);
lean_ctor_set(v___x_3205_, 2, v_v_2702_);
lean_ctor_set(v___x_3205_, 1, v_k_2701_);
lean_ctor_set(v___x_3205_, 0, v___x_3213_);
v___x_3215_ = v___x_3205_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___x_3213_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3219_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3219_, 3, v_r_3200_);
lean_ctor_set(v_reuseFailAlloc_3219_, 4, v_impl_3176_);
v___x_3215_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
lean_object* v___x_3217_; 
if (v_isShared_3194_ == 0)
{
lean_ctor_set(v___x_3193_, 4, v___x_3215_);
lean_ctor_set(v___x_3193_, 3, v___y_3211_);
lean_ctor_set(v___x_3193_, 2, v_v_3198_);
lean_ctor_set(v___x_3193_, 1, v_k_3197_);
lean_ctor_set(v___x_3193_, 0, v___x_3208_);
v___x_3217_ = v___x_3193_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v___x_3208_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v_k_3197_);
lean_ctor_set(v_reuseFailAlloc_3218_, 2, v_v_3198_);
lean_ctor_set(v_reuseFailAlloc_3218_, 3, v___y_3211_);
lean_ctor_set(v_reuseFailAlloc_3218_, 4, v___x_3215_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
v___jp_3221_:
{
lean_object* v___x_3223_; lean_object* v___x_3225_; 
v___x_3223_ = lean_nat_add(v___x_3220_, v___y_3222_);
lean_dec(v___y_3222_);
lean_dec(v___x_3220_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_l_3199_);
lean_ctor_set(v___x_2706_, 3, v_l_3182_);
lean_ctor_set(v___x_2706_, 2, v_v_3181_);
lean_ctor_set(v___x_2706_, 1, v_k_3180_);
lean_ctor_set(v___x_2706_, 0, v___x_3223_);
v___x_3225_ = v___x_2706_;
goto v_reusejp_3224_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v___x_3223_);
lean_ctor_set(v_reuseFailAlloc_3229_, 1, v_k_3180_);
lean_ctor_set(v_reuseFailAlloc_3229_, 2, v_v_3181_);
lean_ctor_set(v_reuseFailAlloc_3229_, 3, v_l_3182_);
lean_ctor_set(v_reuseFailAlloc_3229_, 4, v_l_3199_);
v___x_3225_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3224_;
}
v_reusejp_3224_:
{
lean_object* v___x_3226_; 
v___x_3226_ = lean_nat_add(v___x_3177_, v_size_3178_);
if (!lean_is_scalar(v_r_3200_))
{
lean_object* v_size_3227_; 
v_size_3227_ = lean_ctor_get(v_r_3200_, 0);
lean_inc(v_size_3227_);
v___y_3210_ = v___x_3226_;
v___y_3211_ = v___x_3225_;
v___y_3212_ = v_size_3227_;
goto v___jp_3209_;
}
else
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_unsigned_to_nat(0u);
v___y_3210_ = v___x_3226_;
v___y_3211_ = v___x_3225_;
v___y_3212_ = v___x_3228_;
goto v___jp_3209_;
}
}
}
}
}
else
{
lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3243_; 
v___x_3238_ = lean_nat_add(v___x_3177_, v_size_3179_);
lean_dec(v_size_3179_);
v___x_3239_ = lean_nat_add(v___x_3238_, v_size_3178_);
lean_dec(v___x_3238_);
v___x_3240_ = lean_nat_add(v___x_3177_, v_size_3178_);
v___x_3241_ = lean_nat_add(v___x_3240_, v_size_3196_);
lean_dec(v___x_3240_);
if (v_isShared_3194_ == 0)
{
lean_ctor_set(v___x_3193_, 4, v_impl_3176_);
lean_ctor_set(v___x_3193_, 3, v_r_3183_);
lean_ctor_set(v___x_3193_, 2, v_v_2702_);
lean_ctor_set(v___x_3193_, 1, v_k_2701_);
lean_ctor_set(v___x_3193_, 0, v___x_3241_);
v___x_3243_ = v___x_3193_;
goto v_reusejp_3242_;
}
else
{
lean_object* v_reuseFailAlloc_3247_; 
v_reuseFailAlloc_3247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3247_, 0, v___x_3241_);
lean_ctor_set(v_reuseFailAlloc_3247_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3247_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3247_, 3, v_r_3183_);
lean_ctor_set(v_reuseFailAlloc_3247_, 4, v_impl_3176_);
v___x_3243_ = v_reuseFailAlloc_3247_;
goto v_reusejp_3242_;
}
v_reusejp_3242_:
{
lean_object* v___x_3245_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v___x_3243_);
lean_ctor_set(v___x_2706_, 3, v_l_3182_);
lean_ctor_set(v___x_2706_, 2, v_v_3181_);
lean_ctor_set(v___x_2706_, 1, v_k_3180_);
lean_ctor_set(v___x_2706_, 0, v___x_3239_);
v___x_3245_ = v___x_2706_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v___x_3239_);
lean_ctor_set(v_reuseFailAlloc_3246_, 1, v_k_3180_);
lean_ctor_set(v_reuseFailAlloc_3246_, 2, v_v_3181_);
lean_ctor_set(v_reuseFailAlloc_3246_, 3, v_l_3182_);
lean_ctor_set(v_reuseFailAlloc_3246_, 4, v___x_3243_);
v___x_3245_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
return v___x_3245_;
}
}
}
}
}
}
else
{
lean_object* v_size_3254_; lean_object* v___x_3255_; lean_object* v___x_3257_; 
v_size_3254_ = lean_ctor_get(v_impl_3176_, 0);
v___x_3255_ = lean_nat_add(v___x_3177_, v_size_3254_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_impl_3176_);
lean_ctor_set(v___x_2706_, 0, v___x_3255_);
v___x_3257_ = v___x_2706_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3255_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3258_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3258_, 3, v_l_2703_);
lean_ctor_set(v_reuseFailAlloc_3258_, 4, v_impl_3176_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
return v___x_3257_;
}
}
}
else
{
if (!lean_is_scalar(v_l_2703_))
{
lean_object* v_l_3259_; 
v_l_3259_ = lean_ctor_get(v_l_2703_, 3);
if (!lean_is_scalar(v_l_3259_))
{
lean_object* v_r_3260_; 
lean_inc_ref(v_l_3259_);
v_r_3260_ = lean_ctor_get(v_l_2703_, 4);
lean_inc(v_r_3260_);
if (!lean_is_scalar(v_r_3260_))
{
lean_object* v_size_3261_; lean_object* v_k_3262_; lean_object* v_v_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3276_; 
v_size_3261_ = lean_ctor_get(v_l_2703_, 0);
v_k_3262_ = lean_ctor_get(v_l_2703_, 1);
v_v_3263_ = lean_ctor_get(v_l_2703_, 2);
v_isSharedCheck_3276_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3276_ == 0)
{
lean_object* v_unused_3277_; lean_object* v_unused_3278_; 
v_unused_3277_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3277_);
v_unused_3278_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3278_);
v___x_3265_ = v_l_2703_;
v_isShared_3266_ = v_isSharedCheck_3276_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_v_3263_);
lean_inc(v_k_3262_);
lean_inc(v_size_3261_);
lean_dec(v_l_2703_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3276_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v_size_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3271_; 
v_size_3267_ = lean_ctor_get(v_r_3260_, 0);
v___x_3268_ = lean_nat_add(v___x_3177_, v_size_3261_);
lean_dec(v_size_3261_);
v___x_3269_ = lean_nat_add(v___x_3177_, v_size_3267_);
if (v_isShared_3266_ == 0)
{
lean_ctor_set(v___x_3265_, 4, v_impl_3176_);
lean_ctor_set(v___x_3265_, 3, v_r_3260_);
lean_ctor_set(v___x_3265_, 2, v_v_2702_);
lean_ctor_set(v___x_3265_, 1, v_k_2701_);
lean_ctor_set(v___x_3265_, 0, v___x_3269_);
v___x_3271_ = v___x_3265_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v___x_3269_);
lean_ctor_set(v_reuseFailAlloc_3275_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3275_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3275_, 3, v_r_3260_);
lean_ctor_set(v_reuseFailAlloc_3275_, 4, v_impl_3176_);
v___x_3271_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
lean_object* v___x_3273_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v___x_3271_);
lean_ctor_set(v___x_2706_, 3, v_l_3259_);
lean_ctor_set(v___x_2706_, 2, v_v_3263_);
lean_ctor_set(v___x_2706_, 1, v_k_3262_);
lean_ctor_set(v___x_2706_, 0, v___x_3268_);
v___x_3273_ = v___x_2706_;
goto v_reusejp_3272_;
}
else
{
lean_object* v_reuseFailAlloc_3274_; 
v_reuseFailAlloc_3274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3274_, 0, v___x_3268_);
lean_ctor_set(v_reuseFailAlloc_3274_, 1, v_k_3262_);
lean_ctor_set(v_reuseFailAlloc_3274_, 2, v_v_3263_);
lean_ctor_set(v_reuseFailAlloc_3274_, 3, v_l_3259_);
lean_ctor_set(v_reuseFailAlloc_3274_, 4, v___x_3271_);
v___x_3273_ = v_reuseFailAlloc_3274_;
goto v_reusejp_3272_;
}
v_reusejp_3272_:
{
return v___x_3273_;
}
}
}
}
else
{
lean_object* v_k_3279_; lean_object* v_v_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3291_; 
v_k_3279_ = lean_ctor_get(v_l_2703_, 1);
v_v_3280_ = lean_ctor_get(v_l_2703_, 2);
v_isSharedCheck_3291_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3291_ == 0)
{
lean_object* v_unused_3292_; lean_object* v_unused_3293_; lean_object* v_unused_3294_; 
v_unused_3292_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3292_);
v_unused_3293_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3293_);
v_unused_3294_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3294_);
v___x_3282_ = v_l_2703_;
v_isShared_3283_ = v_isSharedCheck_3291_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_v_3280_);
lean_inc(v_k_3279_);
lean_dec(v_l_2703_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3291_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v___x_3284_; lean_object* v___x_3286_; 
v___x_3284_ = lean_unsigned_to_nat(3u);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 3, v_r_3260_);
lean_ctor_set(v___x_3282_, 2, v_v_2702_);
lean_ctor_set(v___x_3282_, 1, v_k_2701_);
lean_ctor_set(v___x_3282_, 0, v___x_3177_);
v___x_3286_ = v___x_3282_;
goto v_reusejp_3285_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v___x_3177_);
lean_ctor_set(v_reuseFailAlloc_3290_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3290_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3290_, 3, v_r_3260_);
lean_ctor_set(v_reuseFailAlloc_3290_, 4, v_r_3260_);
v___x_3286_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3285_;
}
v_reusejp_3285_:
{
lean_object* v___x_3288_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v___x_3286_);
lean_ctor_set(v___x_2706_, 3, v_l_3259_);
lean_ctor_set(v___x_2706_, 2, v_v_3280_);
lean_ctor_set(v___x_2706_, 1, v_k_3279_);
lean_ctor_set(v___x_2706_, 0, v___x_3284_);
v___x_3288_ = v___x_2706_;
goto v_reusejp_3287_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v___x_3284_);
lean_ctor_set(v_reuseFailAlloc_3289_, 1, v_k_3279_);
lean_ctor_set(v_reuseFailAlloc_3289_, 2, v_v_3280_);
lean_ctor_set(v_reuseFailAlloc_3289_, 3, v_l_3259_);
lean_ctor_set(v_reuseFailAlloc_3289_, 4, v___x_3286_);
v___x_3288_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3287_;
}
v_reusejp_3287_:
{
return v___x_3288_;
}
}
}
}
}
else
{
lean_object* v_r_3295_; 
v_r_3295_ = lean_ctor_get(v_l_2703_, 4);
lean_inc(v_r_3295_);
if (!lean_is_scalar(v_r_3295_))
{
lean_object* v_k_3296_; lean_object* v_v_3297_; lean_object* v___x_3299_; uint8_t v_isShared_3300_; uint8_t v_isSharedCheck_3320_; 
lean_inc(v_l_3259_);
v_k_3296_ = lean_ctor_get(v_l_2703_, 1);
v_v_3297_ = lean_ctor_get(v_l_2703_, 2);
v_isSharedCheck_3320_ = !lean_is_exclusive(v_l_2703_);
if (v_isSharedCheck_3320_ == 0)
{
lean_object* v_unused_3321_; lean_object* v_unused_3322_; lean_object* v_unused_3323_; 
v_unused_3321_ = lean_ctor_get(v_l_2703_, 4);
lean_dec(v_unused_3321_);
v_unused_3322_ = lean_ctor_get(v_l_2703_, 3);
lean_dec(v_unused_3322_);
v_unused_3323_ = lean_ctor_get(v_l_2703_, 0);
lean_dec(v_unused_3323_);
v___x_3299_ = v_l_2703_;
v_isShared_3300_ = v_isSharedCheck_3320_;
goto v_resetjp_3298_;
}
else
{
lean_inc(v_v_3297_);
lean_inc(v_k_3296_);
lean_dec(v_l_2703_);
v___x_3299_ = lean_box(0);
v_isShared_3300_ = v_isSharedCheck_3320_;
goto v_resetjp_3298_;
}
v_resetjp_3298_:
{
lean_object* v_k_3301_; lean_object* v_v_3302_; lean_object* v___x_3304_; uint8_t v_isShared_3305_; uint8_t v_isSharedCheck_3316_; 
v_k_3301_ = lean_ctor_get(v_r_3295_, 1);
v_v_3302_ = lean_ctor_get(v_r_3295_, 2);
v_isSharedCheck_3316_ = !lean_is_exclusive(v_r_3295_);
if (v_isSharedCheck_3316_ == 0)
{
lean_object* v_unused_3317_; lean_object* v_unused_3318_; lean_object* v_unused_3319_; 
v_unused_3317_ = lean_ctor_get(v_r_3295_, 4);
lean_dec(v_unused_3317_);
v_unused_3318_ = lean_ctor_get(v_r_3295_, 3);
lean_dec(v_unused_3318_);
v_unused_3319_ = lean_ctor_get(v_r_3295_, 0);
lean_dec(v_unused_3319_);
v___x_3304_ = v_r_3295_;
v_isShared_3305_ = v_isSharedCheck_3316_;
goto v_resetjp_3303_;
}
else
{
lean_inc(v_v_3302_);
lean_inc(v_k_3301_);
lean_dec(v_r_3295_);
v___x_3304_ = lean_box(0);
v_isShared_3305_ = v_isSharedCheck_3316_;
goto v_resetjp_3303_;
}
v_resetjp_3303_:
{
lean_object* v___x_3306_; lean_object* v___x_3308_; 
v___x_3306_ = lean_unsigned_to_nat(3u);
if (v_isShared_3305_ == 0)
{
lean_ctor_set(v___x_3304_, 4, v_l_3259_);
lean_ctor_set(v___x_3304_, 3, v_l_3259_);
lean_ctor_set(v___x_3304_, 2, v_v_3297_);
lean_ctor_set(v___x_3304_, 1, v_k_3296_);
lean_ctor_set(v___x_3304_, 0, v___x_3177_);
v___x_3308_ = v___x_3304_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v___x_3177_);
lean_ctor_set(v_reuseFailAlloc_3315_, 1, v_k_3296_);
lean_ctor_set(v_reuseFailAlloc_3315_, 2, v_v_3297_);
lean_ctor_set(v_reuseFailAlloc_3315_, 3, v_l_3259_);
lean_ctor_set(v_reuseFailAlloc_3315_, 4, v_l_3259_);
v___x_3308_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
lean_object* v___x_3310_; 
if (v_isShared_3300_ == 0)
{
lean_ctor_set(v___x_3299_, 4, v_l_3259_);
lean_ctor_set(v___x_3299_, 2, v_v_2702_);
lean_ctor_set(v___x_3299_, 1, v_k_2701_);
lean_ctor_set(v___x_3299_, 0, v___x_3177_);
v___x_3310_ = v___x_3299_;
goto v_reusejp_3309_;
}
else
{
lean_object* v_reuseFailAlloc_3314_; 
v_reuseFailAlloc_3314_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3314_, 0, v___x_3177_);
lean_ctor_set(v_reuseFailAlloc_3314_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3314_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3314_, 3, v_l_3259_);
lean_ctor_set(v_reuseFailAlloc_3314_, 4, v_l_3259_);
v___x_3310_ = v_reuseFailAlloc_3314_;
goto v_reusejp_3309_;
}
v_reusejp_3309_:
{
lean_object* v___x_3312_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v___x_3310_);
lean_ctor_set(v___x_2706_, 3, v___x_3308_);
lean_ctor_set(v___x_2706_, 2, v_v_3302_);
lean_ctor_set(v___x_2706_, 1, v_k_3301_);
lean_ctor_set(v___x_2706_, 0, v___x_3306_);
v___x_3312_ = v___x_2706_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v___x_3306_);
lean_ctor_set(v_reuseFailAlloc_3313_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3313_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3313_, 3, v___x_3308_);
lean_ctor_set(v_reuseFailAlloc_3313_, 4, v___x_3310_);
v___x_3312_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
return v___x_3312_;
}
}
}
}
}
}
else
{
lean_object* v___x_3324_; lean_object* v___x_3326_; 
v___x_3324_ = lean_unsigned_to_nat(2u);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_r_3295_);
lean_ctor_set(v___x_2706_, 0, v___x_3324_);
v___x_3326_ = v___x_2706_;
goto v_reusejp_3325_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v___x_3324_);
lean_ctor_set(v_reuseFailAlloc_3327_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3327_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3327_, 3, v_l_2703_);
lean_ctor_set(v_reuseFailAlloc_3327_, 4, v_r_3295_);
v___x_3326_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3325_;
}
v_reusejp_3325_:
{
return v___x_3326_;
}
}
}
}
else
{
lean_object* v___x_3329_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_l_2703_);
lean_ctor_set(v___x_2706_, 0, v___x_3177_);
v___x_3329_ = v___x_2706_;
goto v_reusejp_3328_;
}
else
{
lean_object* v_reuseFailAlloc_3330_; 
v_reuseFailAlloc_3330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3330_, 0, v___x_3177_);
lean_ctor_set(v_reuseFailAlloc_3330_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_3330_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_3330_, 3, v_l_2703_);
lean_ctor_set(v_reuseFailAlloc_3330_, 4, v_l_2703_);
v___x_3329_ = v_reuseFailAlloc_3330_;
goto v_reusejp_3328_;
}
v_reusejp_3328_:
{
return v___x_3329_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_2700_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg___boxed(lean_object* v_k_3333_, lean_object* v_t_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(v_k_3333_, v_t_3334_);
lean_dec(v_k_3333_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___lam__0(lean_object* v_declName_3336_, lean_object* v_ps_3337_){
_start:
{
lean_object* v_importedEntries_3338_; lean_object* v_state_3339_; lean_object* v___x_3341_; uint8_t v_isShared_3342_; uint8_t v_isSharedCheck_3347_; 
v_importedEntries_3338_ = lean_ctor_get(v_ps_3337_, 0);
v_state_3339_ = lean_ctor_get(v_ps_3337_, 1);
v_isSharedCheck_3347_ = !lean_is_exclusive(v_ps_3337_);
if (v_isSharedCheck_3347_ == 0)
{
v___x_3341_ = v_ps_3337_;
v_isShared_3342_ = v_isSharedCheck_3347_;
goto v_resetjp_3340_;
}
else
{
lean_inc(v_state_3339_);
lean_inc(v_importedEntries_3338_);
lean_dec(v_ps_3337_);
v___x_3341_ = lean_box(0);
v_isShared_3342_ = v_isSharedCheck_3347_;
goto v_resetjp_3340_;
}
v_resetjp_3340_:
{
lean_object* v___x_3343_; lean_object* v___x_3345_; 
v___x_3343_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(v_declName_3336_, v_state_3339_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 1, v___x_3343_);
v___x_3345_ = v___x_3341_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3346_; 
v_reuseFailAlloc_3346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3346_, 0, v_importedEntries_3338_);
lean_ctor_set(v_reuseFailAlloc_3346_, 1, v___x_3343_);
v___x_3345_ = v_reuseFailAlloc_3346_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
return v___x_3345_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___lam__0___boxed(lean_object* v_declName_3348_, lean_object* v_ps_3349_){
_start:
{
lean_object* v_res_3350_; 
v_res_3350_ = l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___lam__0(v_declName_3348_, v_ps_3349_);
lean_dec(v_declName_3348_);
return v_res_3350_;
}
}
static lean_object* _init_l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3352_; lean_object* v___x_3353_; 
v___x_3352_ = ((lean_object*)(l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__0));
v___x_3353_ = l_Lean_stringToMessageData(v___x_3352_);
return v___x_3353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0(lean_object* v_declName_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_){
_start:
{
lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3369_; lean_object* v___y_3370_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___f_3394_; lean_object* v___y_3396_; lean_object* v___y_3397_; lean_object* v___x_3417_; lean_object* v_env_3418_; lean_object* v___x_3419_; 
lean_inc(v_declName_3354_);
v___f_3394_ = lean_alloc_closure((void*)(l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3394_, 0, v_declName_3354_);
v___x_3417_ = lean_st_ref_get(v___y_3360_);
v_env_3418_ = lean_ctor_get(v___x_3417_, 0);
lean_inc_ref(v_env_3418_);
lean_dec(v___x_3417_);
v___x_3419_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3418_, v_declName_3354_);
lean_dec_ref(v_env_3418_);
if (!lean_is_scalar(v___x_3419_))
{
uint8_t v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; 
lean_dec_ref_known(v___x_3419_, 1);
lean_dec_ref(v___f_3394_);
v___x_3420_ = 0;
v___x_3421_ = lean_obj_once(&l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__1, &l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__1_once, _init_l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___closed__1);
v___x_3422_ = l_Lean_MessageData_ofConstName(v_declName_3354_, v___x_3420_);
v___x_3423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3421_);
lean_ctor_set(v___x_3423_, 1, v___x_3422_);
v___x_3424_ = lean_obj_once(&l_Lean_addMarkdownDocString___redArg___lam__5___closed__3, &l_Lean_addMarkdownDocString___redArg___lam__5___closed__3_once, _init_l_Lean_addMarkdownDocString___redArg___lam__5___closed__3);
v___x_3425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3423_);
lean_ctor_set(v___x_3425_, 1, v___x_3424_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_3425_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_, v___y_3360_);
}
else
{
lean_dec(v_declName_3354_);
v___y_3396_ = v___y_3358_;
v___y_3397_ = v___y_3360_;
goto v___jp_3395_;
}
v___jp_3362_:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v_mctx_3378_; lean_object* v_zetaDeltaFVarIds_3379_; lean_object* v_postponed_3380_; lean_object* v_diag_3381_; lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3392_; 
v___x_3374_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1);
v___x_3375_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3375_, 0, v___y_3373_);
lean_ctor_set(v___x_3375_, 1, v___y_3370_);
lean_ctor_set(v___x_3375_, 2, v___y_3366_);
lean_ctor_set(v___x_3375_, 3, v___y_3369_);
lean_ctor_set(v___x_3375_, 4, v___y_3364_);
lean_ctor_set(v___x_3375_, 5, v___x_3374_);
lean_ctor_set(v___x_3375_, 6, v___y_3363_);
lean_ctor_set(v___x_3375_, 7, v___y_3372_);
lean_ctor_set(v___x_3375_, 8, v___y_3365_);
lean_ctor_set(v___x_3375_, 9, v___y_3368_);
v___x_3376_ = lean_st_ref_put(v___y_3367_, v___x_3375_);
v___x_3377_ = lean_st_ref_take(v___y_3371_);
v_mctx_3378_ = lean_ctor_get(v___x_3377_, 0);
v_zetaDeltaFVarIds_3379_ = lean_ctor_get(v___x_3377_, 2);
v_postponed_3380_ = lean_ctor_get(v___x_3377_, 3);
v_diag_3381_ = lean_ctor_get(v___x_3377_, 4);
v_isSharedCheck_3392_ = !lean_is_exclusive(v___x_3377_);
if (v_isSharedCheck_3392_ == 0)
{
lean_object* v_unused_3393_; 
v_unused_3393_ = lean_ctor_get(v___x_3377_, 1);
lean_dec(v_unused_3393_);
v___x_3383_ = v___x_3377_;
v_isShared_3384_ = v_isSharedCheck_3392_;
goto v_resetjp_3382_;
}
else
{
lean_inc(v_diag_3381_);
lean_inc(v_postponed_3380_);
lean_inc(v_zetaDeltaFVarIds_3379_);
lean_inc(v_mctx_3378_);
lean_dec(v___x_3377_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3392_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3388_; 
v___x_3385_ = lean_box(0);
v___x_3386_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7);
if (v_isShared_3384_ == 0)
{
lean_ctor_set(v___x_3383_, 1, v___x_3386_);
v___x_3388_ = v___x_3383_;
goto v_reusejp_3387_;
}
else
{
lean_object* v_reuseFailAlloc_3391_; 
v_reuseFailAlloc_3391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3391_, 0, v_mctx_3378_);
lean_ctor_set(v_reuseFailAlloc_3391_, 1, v___x_3386_);
lean_ctor_set(v_reuseFailAlloc_3391_, 2, v_zetaDeltaFVarIds_3379_);
lean_ctor_set(v_reuseFailAlloc_3391_, 3, v_postponed_3380_);
lean_ctor_set(v_reuseFailAlloc_3391_, 4, v_diag_3381_);
v___x_3388_ = v_reuseFailAlloc_3391_;
goto v_reusejp_3387_;
}
v_reusejp_3387_:
{
lean_object* v___x_3389_; uint8_t v_tag_3390_; 
v___x_3389_ = lean_st_ref_put(v___y_3371_, v___x_3388_);
v_tag_3390_ = 0;
struct lean_results_1 _res = {v___x_3385_, v_tag_3390_};
return _res;
}
}
}
v___jp_3395_:
{
lean_object* v___x_3398_; lean_object* v_env_3399_; lean_object* v_nextMacroScope_3400_; lean_object* v_ngen_3401_; lean_object* v_auxDeclNGen_3402_; lean_object* v_traceState_3403_; lean_object* v_recordedDeps_3404_; lean_object* v_messages_3405_; lean_object* v_infoState_3406_; lean_object* v_snapshotTasks_3407_; lean_object* v___x_3408_; lean_object* v_toEnvExtension_3409_; uint8_t v_logWrites_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; uint8_t v___x_3413_; 
v___x_3398_ = lean_st_ref_take(v___y_3397_);
v_env_3399_ = lean_ctor_get(v___x_3398_, 0);
lean_inc_ref(v_env_3399_);
v_nextMacroScope_3400_ = lean_ctor_get(v___x_3398_, 1);
lean_inc(v_nextMacroScope_3400_);
v_ngen_3401_ = lean_ctor_get(v___x_3398_, 2);
lean_inc_ref(v_ngen_3401_);
v_auxDeclNGen_3402_ = lean_ctor_get(v___x_3398_, 3);
lean_inc_ref(v_auxDeclNGen_3402_);
v_traceState_3403_ = lean_ctor_get(v___x_3398_, 4);
lean_inc_ref(v_traceState_3403_);
v_recordedDeps_3404_ = lean_ctor_get(v___x_3398_, 6);
lean_inc_ref(v_recordedDeps_3404_);
v_messages_3405_ = lean_ctor_get(v___x_3398_, 7);
lean_inc_ref(v_messages_3405_);
v_infoState_3406_ = lean_ctor_get(v___x_3398_, 8);
lean_inc_ref(v_infoState_3406_);
v_snapshotTasks_3407_ = lean_ctor_get(v___x_3398_, 9);
lean_inc_ref(v_snapshotTasks_3407_);
lean_dec(v___x_3398_);
v___x_3408_ = l_Lean_docStringExt;
v_toEnvExtension_3409_ = lean_ctor_get(v___x_3408_, 0);
v_logWrites_3410_ = lean_ctor_get_uint8(v_toEnvExtension_3409_, sizeof(void*)*6);
v___x_3411_ = lean_box(2);
v___x_3412_ = lean_box(0);
v___x_3413_ = 1;
if (v_logWrites_3410_ == 0)
{
lean_object* v___x_3414_; 
lean_inc_ref(v_toEnvExtension_3409_);
v___x_3414_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3409_, v_env_3399_, v___f_3394_, v___x_3411_, v___x_3412_, v___x_3413_);
v___y_3363_ = v_recordedDeps_3404_;
v___y_3364_ = v_traceState_3403_;
v___y_3365_ = v_infoState_3406_;
v___y_3366_ = v_ngen_3401_;
v___y_3367_ = v___y_3397_;
v___y_3368_ = v_snapshotTasks_3407_;
v___y_3369_ = v_auxDeclNGen_3402_;
v___y_3370_ = v_nextMacroScope_3400_;
v___y_3371_ = v___y_3396_;
v___y_3372_ = v_messages_3405_;
v___y_3373_ = v___x_3414_;
goto v___jp_3362_;
}
else
{
lean_object* v___x_3415_; lean_object* v___x_3416_; 
lean_inc_ref_n(v_toEnvExtension_3409_, 2);
v___x_3415_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3409_, v_env_3399_);
lean_dec_ref(v_env_3399_);
v___x_3416_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3409_, v___x_3415_, v___f_3394_, v___x_3411_, v___x_3412_, v___x_3413_);
v___y_3363_ = v_recordedDeps_3404_;
v___y_3364_ = v_traceState_3403_;
v___y_3365_ = v_infoState_3406_;
v___y_3366_ = v_ngen_3401_;
v___y_3367_ = v___y_3397_;
v___y_3368_ = v_snapshotTasks_3407_;
v___y_3369_ = v_auxDeclNGen_3402_;
v___y_3370_ = v_nextMacroScope_3400_;
v___y_3371_ = v___y_3396_;
v___y_3372_ = v_messages_3405_;
v___y_3373_ = v___x_3416_;
goto v___jp_3362_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0___boxed(lean_object* v_declName_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_){
_start:
{
lean_object* v_res_3436_; 
{
struct lean_results_1 _res = l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0(v_declName_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
v_res_3436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3436_, 0, _res.v0);
}
lean_dec(v___y_3434_);
lean_dec_ref(v___y_3433_);
lean_dec(v___y_3432_);
lean_dec_ref(v___y_3431_);
lean_dec(v___y_3430_);
lean_dec_ref(v___y_3429_);
return v_res_3436_;
}
}
static lean_object* _init_l_Lean_makeDocStringVerso___closed__1(void){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = ((lean_object*)(l_Lean_makeDocStringVerso___closed__0));
v___x_3439_ = l_Lean_stringToMessageData(v___x_3438_);
return v___x_3439_;
}
}
static lean_object* _init_l_Lean_makeDocStringVerso___closed__3(void){
_start:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; 
v___x_3441_ = ((lean_object*)(l_Lean_makeDocStringVerso___closed__2));
v___x_3442_ = l_Lean_stringToMessageData(v___x_3441_);
return v___x_3442_;
}
}
static lean_object* _init_l_Lean_makeDocStringVerso___closed__5(void){
_start:
{
lean_object* v___x_3444_; lean_object* v___x_3445_; 
v___x_3444_ = ((lean_object*)(l_Lean_makeDocStringVerso___closed__4));
v___x_3445_ = l_Lean_stringToMessageData(v___x_3444_);
return v___x_3445_;
}
}
static lean_object* _init_l_Lean_makeDocStringVerso___closed__7(void){
_start:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3447_ = ((lean_object*)(l_Lean_makeDocStringVerso___closed__6));
v___x_3448_ = l_Lean_stringToMessageData(v___x_3447_);
return v___x_3448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_makeDocStringVerso(lean_object* v_declName_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_, lean_object* v_a_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_){
_start:
{
lean_object* v___x_3457_; lean_object* v_env_3458_; lean_object* v_ref_3459_; uint8_t v___x_3460_; lean_object* v___y_3461_; uint8_t v___y_3462_; 
v___x_3457_ = lean_st_ref_get(v_a_3455_);
v_env_3458_ = lean_ctor_get(v___x_3457_, 0);
lean_inc_ref(v_env_3458_);
lean_dec(v___x_3457_);
v_ref_3459_ = lean_ctor_get(v_a_3454_, 2);
v___x_3460_ = 1;
lean_inc(v_declName_3449_);
{
struct lean_results_1 _res = l_Lean_findInternalDocString_x3f(v_env_3458_, v_declName_3449_, v___x_3460_);
v___y_3461_ = _res.v0;
v___y_3462_ = _res.v1;
}
lean_dec_ref(v_env_3458_);
if (v___y_3462_ == 0)
{
if (lean_obj_tag(v___y_3461_) == 1)
{
lean_object* v_val_3463_; lean_object* v___x_3465_; uint8_t v_isShared_3466_; uint8_t v_isSharedCheck_3495_; 
v_val_3463_ = lean_ctor_get(v___y_3461_, 0);
v_isSharedCheck_3495_ = !lean_is_exclusive(v___y_3461_);
if (v_isSharedCheck_3495_ == 0)
{
v___x_3465_ = v___y_3461_;
v_isShared_3466_ = v_isSharedCheck_3495_;
goto v_resetjp_3464_;
}
else
{
lean_inc(v_val_3463_);
lean_dec(v___y_3461_);
v___x_3465_ = lean_box(0);
v_isShared_3466_ = v_isSharedCheck_3495_;
goto v_resetjp_3464_;
}
v_resetjp_3464_:
{
if (lean_obj_tag(v_val_3463_) == 0)
{
lean_object* v_val_3467_; lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3486_; 
v_val_3467_ = lean_ctor_get(v_val_3463_, 0);
v_isSharedCheck_3486_ = !lean_is_exclusive(v_val_3463_);
if (v_isSharedCheck_3486_ == 0)
{
v___x_3469_ = v_val_3463_;
v_isShared_3470_ = v_isSharedCheck_3486_;
goto v_resetjp_3468_;
}
else
{
lean_inc(v_val_3467_);
lean_dec(v_val_3463_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3486_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___y_3471_; uint8_t v___y_3472_; 
{
struct lean_results_1 _res = l_Lean_removeBuiltinDocString(v_declName_3449_);
v___y_3471_ = _res.v0;
v___y_3472_ = _res.v1;
}
if (v___y_3472_ == 0)
{
lean_object* v___y_3473_; uint8_t v___y_3474_; 
lean_dec(v___y_3471_);
lean_del_object(v___x_3469_);
lean_del_object(v___x_3465_);
lean_inc(v_declName_3449_);
{
struct lean_results_1 _res = l_Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0(v_declName_3449_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_);
v___y_3473_ = _res.v0;
v___y_3474_ = _res.v1;
}
if (v___y_3474_ == 0)
{
lean_dec(v___y_3473_);
return l_Lean_addVersoDocStringFromString(v_declName_3449_, v_val_3467_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_);
}
else
{
lean_dec(v_val_3467_);
lean_dec(v_declName_3449_);
struct lean_results_1 _res = {v___y_3473_, v___y_3474_};
return _res;
}
}
else
{
lean_object* v___x_3477_; lean_object* v___x_3479_; 
lean_dec(v_val_3467_);
lean_dec(v_declName_3449_);
v___x_3477_ = lean_io_error_to_string(v___y_3471_);
if (v_isShared_3470_ == 0)
{
lean_ctor_set_tag(v___x_3469_, 3);
lean_ctor_set(v___x_3469_, 0, v___x_3477_);
v___x_3479_ = v___x_3469_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3485_; 
v_reuseFailAlloc_3485_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3485_, 0, v___x_3477_);
v___x_3479_ = v_reuseFailAlloc_3485_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
lean_object* v___x_3481_; 
if (v_isShared_3466_ == 0)
{
lean_ctor_set_tag(v___x_3465_, 0);
lean_ctor_set(v___x_3465_, 0, v___x_3479_);
v___x_3481_ = v___x_3465_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v___x_3479_);
v___x_3481_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
lean_object* v___x_3482_; uint8_t v_tag_3483_; 
lean_inc(v_ref_3459_);
v___x_3482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3482_, 0, v_ref_3459_);
lean_ctor_set(v___x_3482_, 1, v___x_3481_);
v_tag_3483_ = 1;
struct lean_results_1 _res = {v___x_3482_, v_tag_3483_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3487_; uint8_t v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; 
lean_del_object(v___x_3465_);
lean_dec(v_val_3463_);
v___x_3487_ = lean_obj_once(&l_Lean_makeDocStringVerso___closed__1, &l_Lean_makeDocStringVerso___closed__1_once, _init_l_Lean_makeDocStringVerso___closed__1);
v___x_3488_ = 0;
v___x_3489_ = l_Lean_MessageData_ofConstName(v_declName_3449_, v___x_3488_);
v___x_3490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3490_, 0, v___x_3487_);
lean_ctor_set(v___x_3490_, 1, v___x_3489_);
v___x_3491_ = lean_obj_once(&l_Lean_makeDocStringVerso___closed__3, &l_Lean_makeDocStringVerso___closed__3_once, _init_l_Lean_makeDocStringVerso___closed__3);
v___x_3492_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3492_, 0, v___x_3490_);
lean_ctor_set(v___x_3492_, 1, v___x_3491_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_3492_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_);
}
}
}
else
{
lean_object* v___x_3496_; uint8_t v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; 
lean_dec(v___y_3461_);
v___x_3496_ = lean_obj_once(&l_Lean_makeDocStringVerso___closed__5, &l_Lean_makeDocStringVerso___closed__5_once, _init_l_Lean_makeDocStringVerso___closed__5);
v___x_3497_ = 0;
v___x_3498_ = l_Lean_MessageData_ofConstName(v_declName_3449_, v___x_3497_);
v___x_3499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3499_, 0, v___x_3496_);
lean_ctor_set(v___x_3499_, 1, v___x_3498_);
v___x_3500_ = lean_obj_once(&l_Lean_makeDocStringVerso___closed__7, &l_Lean_makeDocStringVerso___closed__7_once, _init_l_Lean_makeDocStringVerso___closed__7);
v___x_3501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___x_3499_);
lean_ctor_set(v___x_3501_, 1, v___x_3500_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_3501_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_);
}
}
else
{
lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; uint8_t v_tag_3508_; 
lean_dec(v_declName_3449_);
v___x_3504_ = lean_io_error_to_string(v___y_3461_);
v___x_3505_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3505_, 0, v___x_3504_);
v___x_3506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
lean_inc(v_ref_3459_);
v___x_3507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3507_, 0, v_ref_3459_);
lean_ctor_set(v___x_3507_, 1, v___x_3506_);
v_tag_3508_ = 1;
struct lean_results_1 _res = {v___x_3507_, v_tag_3508_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_makeDocStringVerso___boxed(lean_object* v_declName_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_){
_start:
{
lean_object* v_res_3517_; 
{
struct lean_results_1 _res = l_Lean_makeDocStringVerso(v_declName_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_);
v_res_3517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3517_, 0, _res.v0);
}
lean_dec(v_a_3515_);
lean_dec_ref(v_a_3514_);
lean_dec(v_a_3513_);
lean_dec_ref(v_a_3512_);
lean_dec(v_a_3511_);
lean_dec_ref(v_a_3510_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0(lean_object* v_00_u03b2_3518_, lean_object* v_k_3519_, lean_object* v_t_3520_, lean_object* v_h_3521_){
_start:
{
lean_object* v___x_3522_; 
v___x_3522_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___redArg(v_k_3519_, v_t_3520_);
return v___x_3522_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3523_, lean_object* v_k_3524_, lean_object* v_t_3525_, lean_object* v_h_3526_){
_start:
{
lean_object* v_res_3527_; 
v_res_3527_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeDocStringCore___at___00Lean_makeDocStringVerso_spec__0_spec__0(v_00_u03b2_3523_, v_k_3524_, v_t_3525_, v_h_3526_);
lean_dec(v_k_3524_);
return v_res_3527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addDocString(lean_object* v_declName_3528_, lean_object* v_binders_3529_, lean_object* v_docComment_3530_, lean_object* v_a_3531_, lean_object* v_a_3532_, lean_object* v_a_3533_, lean_object* v_a_3534_, lean_object* v_a_3535_, lean_object* v_a_3536_){
_start:
{
uint8_t v___x_3538_; 
v___x_3538_ = l_Lean_isVersoDocComment(v_docComment_3530_);
return l_Lean_addDocStringOf(v___x_3538_, v_declName_3528_, v_binders_3529_, v_docComment_3530_, v_a_3531_, v_a_3532_, v_a_3533_, v_a_3534_, v_a_3535_, v_a_3536_);
}
}
LEAN_EXPORT lean_object* l_Lean_addDocString___boxed(lean_object* v_declName_3541_, lean_object* v_binders_3542_, lean_object* v_docComment_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_, lean_object* v_a_3549_, lean_object* v_a_3550_){
_start:
{
lean_object* v_res_3551_; 
{
struct lean_results_1 _res = l_Lean_addDocString(v_declName_3541_, v_binders_3542_, v_docComment_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_, v_a_3548_, v_a_3549_);
v_res_3551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3551_, 0, _res.v0);
}
lean_dec(v_a_3549_);
lean_dec_ref(v_a_3548_);
lean_dec(v_a_3547_);
lean_dec_ref(v_a_3546_);
lean_dec(v_a_3545_);
lean_dec_ref(v_a_3544_);
return v_res_3551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addDocString_x27(lean_object* v_declName_3552_, lean_object* v_binders_3553_, lean_object* v_docString_x3f_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_){
_start:
{
if (!lean_is_scalar(v_docString_x3f_3554_))
{
lean_object* v_val_3564_; 
v_val_3564_ = lean_ctor_get(v_docString_x3f_3554_, 0);
lean_inc(v_val_3564_);
lean_dec_ref_known(v_docString_x3f_3554_, 1);
return l_Lean_addDocString(v_declName_3552_, v_binders_3553_, v_val_3564_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_, v_a_3559_, v_a_3560_);
}
else
{
lean_object* v___x_3562_; uint8_t v_tag_3563_; 
lean_dec(v_binders_3553_);
lean_dec(v_declName_3552_);
v___x_3562_ = lean_box(0);
v_tag_3563_ = 0;
struct lean_results_1 _res = {v___x_3562_, v_tag_3563_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDocString_x27___boxed(lean_object* v_declName_3567_, lean_object* v_binders_3568_, lean_object* v_docString_x3f_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_, lean_object* v_a_3575_, lean_object* v_a_3576_){
_start:
{
lean_object* v_res_3577_; 
{
struct lean_results_1 _res = l_Lean_addDocString_x27(v_declName_3567_, v_binders_3568_, v_docString_x3f_3569_, v_a_3570_, v_a_3571_, v_a_3572_, v_a_3573_, v_a_3574_, v_a_3575_);
v_res_3577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3577_, 0, _res.v0);
}
lean_dec(v_a_3575_);
lean_dec_ref(v_a_3574_);
lean_dec(v_a_3573_);
lean_dec_ref(v_a_3572_);
lean_dec(v_a_3571_);
lean_dec_ref(v_a_3570_);
return v_res_3577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg(lean_object* v_env_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
lean_object* v___x_3582_; lean_object* v_nextMacroScope_3583_; lean_object* v_ngen_3584_; lean_object* v_auxDeclNGen_3585_; lean_object* v_traceState_3586_; lean_object* v_recordedDeps_3587_; lean_object* v_messages_3588_; lean_object* v_infoState_3589_; lean_object* v_snapshotTasks_3590_; lean_object* v___x_3592_; uint8_t v_isShared_3593_; uint8_t v_isSharedCheck_3616_; 
v___x_3582_ = lean_st_ref_take(v___y_3580_);
v_nextMacroScope_3583_ = lean_ctor_get(v___x_3582_, 1);
v_ngen_3584_ = lean_ctor_get(v___x_3582_, 2);
v_auxDeclNGen_3585_ = lean_ctor_get(v___x_3582_, 3);
v_traceState_3586_ = lean_ctor_get(v___x_3582_, 4);
v_recordedDeps_3587_ = lean_ctor_get(v___x_3582_, 6);
v_messages_3588_ = lean_ctor_get(v___x_3582_, 7);
v_infoState_3589_ = lean_ctor_get(v___x_3582_, 8);
v_snapshotTasks_3590_ = lean_ctor_get(v___x_3582_, 9);
v_isSharedCheck_3616_ = !lean_is_exclusive(v___x_3582_);
if (v_isSharedCheck_3616_ == 0)
{
lean_object* v_unused_3617_; lean_object* v_unused_3618_; 
v_unused_3617_ = lean_ctor_get(v___x_3582_, 5);
lean_dec(v_unused_3617_);
v_unused_3618_ = lean_ctor_get(v___x_3582_, 0);
lean_dec(v_unused_3618_);
v___x_3592_ = v___x_3582_;
v_isShared_3593_ = v_isSharedCheck_3616_;
goto v_resetjp_3591_;
}
else
{
lean_inc(v_snapshotTasks_3590_);
lean_inc(v_infoState_3589_);
lean_inc(v_messages_3588_);
lean_inc(v_recordedDeps_3587_);
lean_inc(v_traceState_3586_);
lean_inc(v_auxDeclNGen_3585_);
lean_inc(v_ngen_3584_);
lean_inc(v_nextMacroScope_3583_);
lean_dec(v___x_3582_);
v___x_3592_ = lean_box(0);
v_isShared_3593_ = v_isSharedCheck_3616_;
goto v_resetjp_3591_;
}
v_resetjp_3591_:
{
lean_object* v___x_3594_; lean_object* v___x_3596_; 
v___x_3594_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__1);
if (v_isShared_3593_ == 0)
{
lean_ctor_set(v___x_3592_, 5, v___x_3594_);
lean_ctor_set(v___x_3592_, 0, v_env_3578_);
v___x_3596_ = v___x_3592_;
goto v_reusejp_3595_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v_env_3578_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v_nextMacroScope_3583_);
lean_ctor_set(v_reuseFailAlloc_3615_, 2, v_ngen_3584_);
lean_ctor_set(v_reuseFailAlloc_3615_, 3, v_auxDeclNGen_3585_);
lean_ctor_set(v_reuseFailAlloc_3615_, 4, v_traceState_3586_);
lean_ctor_set(v_reuseFailAlloc_3615_, 5, v___x_3594_);
lean_ctor_set(v_reuseFailAlloc_3615_, 6, v_recordedDeps_3587_);
lean_ctor_set(v_reuseFailAlloc_3615_, 7, v_messages_3588_);
lean_ctor_set(v_reuseFailAlloc_3615_, 8, v_infoState_3589_);
lean_ctor_set(v_reuseFailAlloc_3615_, 9, v_snapshotTasks_3590_);
v___x_3596_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3595_;
}
v_reusejp_3595_:
{
lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v_mctx_3599_; lean_object* v_zetaDeltaFVarIds_3600_; lean_object* v_postponed_3601_; lean_object* v_diag_3602_; lean_object* v___x_3604_; uint8_t v_isShared_3605_; uint8_t v_isSharedCheck_3613_; 
v___x_3597_ = lean_st_ref_put(v___y_3580_, v___x_3596_);
v___x_3598_ = lean_st_ref_take(v___y_3579_);
v_mctx_3599_ = lean_ctor_get(v___x_3598_, 0);
v_zetaDeltaFVarIds_3600_ = lean_ctor_get(v___x_3598_, 2);
v_postponed_3601_ = lean_ctor_get(v___x_3598_, 3);
v_diag_3602_ = lean_ctor_get(v___x_3598_, 4);
v_isSharedCheck_3613_ = !lean_is_exclusive(v___x_3598_);
if (v_isSharedCheck_3613_ == 0)
{
lean_object* v_unused_3614_; 
v_unused_3614_ = lean_ctor_get(v___x_3598_, 1);
lean_dec(v_unused_3614_);
v___x_3604_ = v___x_3598_;
v_isShared_3605_ = v_isSharedCheck_3613_;
goto v_resetjp_3603_;
}
else
{
lean_inc(v_diag_3602_);
lean_inc(v_postponed_3601_);
lean_inc(v_zetaDeltaFVarIds_3600_);
lean_inc(v_mctx_3599_);
lean_dec(v___x_3598_);
v___x_3604_ = lean_box(0);
v_isShared_3605_ = v_isSharedCheck_3613_;
goto v_resetjp_3603_;
}
v_resetjp_3603_:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3609_; 
v___x_3606_ = lean_box(0);
v___x_3607_ = lean_obj_once(&l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7, &l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7_once, _init_l_Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0___closed__7);
if (v_isShared_3605_ == 0)
{
lean_ctor_set(v___x_3604_, 1, v___x_3607_);
v___x_3609_ = v___x_3604_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v_mctx_3599_);
lean_ctor_set(v_reuseFailAlloc_3612_, 1, v___x_3607_);
lean_ctor_set(v_reuseFailAlloc_3612_, 2, v_zetaDeltaFVarIds_3600_);
lean_ctor_set(v_reuseFailAlloc_3612_, 3, v_postponed_3601_);
lean_ctor_set(v_reuseFailAlloc_3612_, 4, v_diag_3602_);
v___x_3609_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
lean_object* v___x_3610_; uint8_t v_tag_3611_; 
v___x_3610_ = lean_st_ref_put(v___y_3579_, v___x_3609_);
v_tag_3611_ = 0;
struct lean_results_1 _res = {v___x_3606_, v_tag_3611_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg___boxed(lean_object* v_env_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
lean_object* v_res_3623_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg(v_env_3619_, v___y_3620_, v___y_3621_);
v_res_3623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3623_, 0, _res.v0);
}
lean_dec(v___y_3621_);
lean_dec(v___y_3620_);
return v_res_3623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__1(lean_object* v_n_3624_, uint8_t v___x_3625_, lean_object* v_as_3626_, size_t v_i_3627_, size_t v_stop_3628_, lean_object* v_b_3629_){
_start:
{
lean_object* v___y_3631_; uint8_t v___x_3635_; 
v___x_3635_ = lean_usize_dec_eq(v_i_3627_, v_stop_3628_);
if (v___x_3635_ == 0)
{
lean_object* v___x_3636_; lean_object* v_index_3637_; lean_object* v_sourceString_3638_; lean_object* v_imports_3639_; lean_object* v_currNamespace_3640_; lean_object* v_openDecls_3641_; lean_object* v_options_3642_; lean_object* v_check_3643_; lean_object* v___x_3645_; uint8_t v_isShared_3646_; uint8_t v_isSharedCheck_3661_; 
v___x_3636_ = lean_array_uget(v_as_3626_, v_i_3627_);
v_index_3637_ = lean_ctor_get(v___x_3636_, 1);
v_sourceString_3638_ = lean_ctor_get(v___x_3636_, 2);
v_imports_3639_ = lean_ctor_get(v___x_3636_, 3);
v_currNamespace_3640_ = lean_ctor_get(v___x_3636_, 4);
v_openDecls_3641_ = lean_ctor_get(v___x_3636_, 5);
v_options_3642_ = lean_ctor_get(v___x_3636_, 6);
v_check_3643_ = lean_ctor_get(v___x_3636_, 7);
v_isSharedCheck_3661_ = !lean_is_exclusive(v___x_3636_);
if (v_isSharedCheck_3661_ == 0)
{
lean_object* v_unused_3662_; 
v_unused_3662_ = lean_ctor_get(v___x_3636_, 0);
lean_dec(v_unused_3662_);
v___x_3645_ = v___x_3636_;
v_isShared_3646_ = v_isSharedCheck_3661_;
goto v_resetjp_3644_;
}
else
{
lean_inc(v_check_3643_);
lean_inc(v_options_3642_);
lean_inc(v_openDecls_3641_);
lean_inc(v_currNamespace_3640_);
lean_inc(v_imports_3639_);
lean_inc(v_sourceString_3638_);
lean_inc(v_index_3637_);
lean_dec(v___x_3636_);
v___x_3645_ = lean_box(0);
v_isShared_3646_ = v_isSharedCheck_3661_;
goto v_resetjp_3644_;
}
v_resetjp_3644_:
{
lean_object* v___x_3647_; lean_object* v_toEnvExtension_3648_; lean_object* v_addEntryFn_3649_; lean_object* v_asyncMode_3650_; uint8_t v_logWrites_3651_; lean_object* v___x_3652_; lean_object* v___x_3654_; 
v___x_3647_ = l_Lean_Doc_deferredCheckExt;
v_toEnvExtension_3648_ = lean_ctor_get(v___x_3647_, 0);
v_addEntryFn_3649_ = lean_ctor_get(v___x_3647_, 3);
v_asyncMode_3650_ = lean_ctor_get(v_toEnvExtension_3648_, 2);
v_logWrites_3651_ = lean_ctor_get_uint8(v_toEnvExtension_3648_, sizeof(void*)*6);
lean_inc(v_n_3624_);
v___x_3652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3652_, 0, v_n_3624_);
if (v_isShared_3646_ == 0)
{
lean_ctor_set(v___x_3645_, 0, v___x_3652_);
v___x_3654_ = v___x_3645_;
goto v_reusejp_3653_;
}
else
{
lean_object* v_reuseFailAlloc_3660_; 
v_reuseFailAlloc_3660_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3660_, 0, v___x_3652_);
lean_ctor_set(v_reuseFailAlloc_3660_, 1, v_index_3637_);
lean_ctor_set(v_reuseFailAlloc_3660_, 2, v_sourceString_3638_);
lean_ctor_set(v_reuseFailAlloc_3660_, 3, v_imports_3639_);
lean_ctor_set(v_reuseFailAlloc_3660_, 4, v_currNamespace_3640_);
lean_ctor_set(v_reuseFailAlloc_3660_, 5, v_openDecls_3641_);
lean_ctor_set(v_reuseFailAlloc_3660_, 6, v_options_3642_);
lean_ctor_set(v_reuseFailAlloc_3660_, 7, v_check_3643_);
v___x_3654_ = v_reuseFailAlloc_3660_;
goto v_reusejp_3653_;
}
v_reusejp_3653_:
{
lean_object* v___f_3655_; lean_object* v___x_3656_; 
lean_inc(v_addEntryFn_3649_);
v___f_3655_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoDocStringCore___at___00Lean_addVersoDocString_spec__0_spec__2___lam__0), 3, 2);
lean_closure_set(v___f_3655_, 0, v_addEntryFn_3649_);
lean_closure_set(v___f_3655_, 1, v___x_3654_);
v___x_3656_ = lean_box(0);
if (v_logWrites_3651_ == 0)
{
lean_object* v___x_3657_; 
lean_inc_ref(v_toEnvExtension_3648_);
v___x_3657_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3648_, v_b_3629_, v___f_3655_, v_asyncMode_3650_, v___x_3656_, v___x_3625_);
v___y_3631_ = v___x_3657_;
goto v___jp_3630_;
}
else
{
lean_object* v___x_3658_; lean_object* v___x_3659_; 
lean_inc_ref_n(v_toEnvExtension_3648_, 2);
v___x_3658_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3648_, v_b_3629_);
lean_dec_ref(v_b_3629_);
v___x_3659_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3648_, v___x_3658_, v___f_3655_, v_asyncMode_3650_, v___x_3656_, v___x_3625_);
v___y_3631_ = v___x_3659_;
goto v___jp_3630_;
}
}
}
}
else
{
lean_dec(v_n_3624_);
return v_b_3629_;
}
v___jp_3630_:
{
size_t v___x_3632_; size_t v___x_3633_; 
v___x_3632_ = ((size_t)1ULL);
v___x_3633_ = lean_usize_add(v_i_3627_, v___x_3632_);
v_i_3627_ = v___x_3633_;
v_b_3629_ = v___y_3631_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__1___boxed(lean_object* v_n_3663_, lean_object* v___x_3664_, lean_object* v_as_3665_, lean_object* v_i_3666_, lean_object* v_stop_3667_, lean_object* v_b_3668_){
_start:
{
uint8_t v___x_1226__boxed_3669_; size_t v_i_boxed_3670_; size_t v_stop_boxed_3671_; lean_object* v_res_3672_; 
v___x_1226__boxed_3669_ = lean_unbox(v___x_3664_);
v_i_boxed_3670_ = lean_unbox_usize(v_i_3666_);
lean_dec(v_i_3666_);
v_stop_boxed_3671_ = lean_unbox_usize(v_stop_3667_);
lean_dec(v_stop_3667_);
v_res_3672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__1(v_n_3663_, v___x_1226__boxed_3669_, v_as_3665_, v_i_boxed_3670_, v_stop_boxed_3671_, v_b_3668_);
lean_dec_ref(v_as_3665_);
return v_res_3672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0(lean_object* v_docs_3673_, lean_object* v_deferred_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_){
_start:
{
lean_object* v___x_3682_; lean_object* v_env_3683_; lean_object* v___x_3684_; uint8_t v___x_3685_; 
v___x_3682_ = lean_st_ref_get(v___y_3680_);
v_env_3683_ = lean_ctor_get(v___x_3682_, 0);
lean_inc_ref(v_env_3683_);
lean_dec(v___x_3682_);
v___x_3684_ = l_Lean_getMainModuleDoc(v_env_3683_);
lean_dec_ref(v_env_3683_);
v___x_3685_ = l_Lean_PersistentArray_isEmpty___redArg(v___x_3684_);
lean_dec_ref(v___x_3684_);
if (v___x_3685_ == 0)
{
lean_object* v___x_3686_; 
lean_dec_ref(v_docs_3673_);
v___x_3686_ = lean_obj_once(&l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1, &l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1_once, _init_l_Lean_addVersoModDocStringCore___redArg___lam__3___closed__1);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_3686_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
}
else
{
lean_object* v___x_3689_; lean_object* v_env_3690_; lean_object* v___x_3691_; lean_object* v_size_3692_; lean_object* v___x_3693_; lean_object* v_env_3694_; lean_object* v___y_3695_; uint8_t v___y_3696_; 
v___x_3689_ = lean_st_ref_get(v___y_3680_);
v_env_3690_ = lean_ctor_get(v___x_3689_, 0);
lean_inc_ref(v_env_3690_);
lean_dec(v___x_3689_);
v___x_3691_ = l_Lean_getMainVersoModuleDocs(v_env_3690_);
lean_dec_ref(v_env_3690_);
v_size_3692_ = lean_ctor_get(v___x_3691_, 2);
lean_inc(v_size_3692_);
lean_dec_ref(v___x_3691_);
v___x_3693_ = lean_st_ref_get(v___y_3680_);
v_env_3694_ = lean_ctor_get(v___x_3693_, 0);
lean_inc_ref(v_env_3694_);
lean_dec(v___x_3693_);
{
struct lean_results_1 _res = l_Lean_addVersoModuleDocSnippet(v_env_3694_, v_docs_3673_);
v___y_3695_ = _res.v0;
v___y_3696_ = _res.v1;
}
if (v___y_3696_ == 0)
{
lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; 
lean_dec(v_size_3692_);
v___x_3697_ = lean_obj_once(&l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1, &l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1_once, _init_l_Lean_addVersoModDocStringCore___redArg___lam__0___closed__1);
v___x_3698_ = l_Lean_stringToMessageData(v___y_3695_);
v___x_3699_ = l_Lean_indentD(v___x_3698_);
v___x_3700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3700_, 0, v___x_3697_);
lean_ctor_set(v___x_3700_, 1, v___x_3699_);
return l_Lean_throwError___at___00Lean_addVersoDocString_spec__1___redArg(v___x_3700_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
}
else
{
lean_object* v___x_3703_; lean_object* v___x_3704_; uint8_t v___x_3705_; 
v___x_3703_ = lean_unsigned_to_nat(0u);
v___x_3704_ = lean_array_get_size(v_deferred_3674_);
v___x_3705_ = lean_nat_dec_lt(v___x_3703_, v___x_3704_);
if (v___x_3705_ == 0)
{
lean_dec(v_size_3692_);
return l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg(v___y_3695_, v___y_3678_, v___y_3680_);
}
else
{
size_t v___x_3708_; size_t v___x_3709_; lean_object* v___x_3710_; 
v___x_3708_ = ((size_t)0ULL);
v___x_3709_ = lean_usize_of_nat(v___x_3704_);
v___x_3710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__1(v_size_3692_, v___x_3685_, v_deferred_3674_, v___x_3708_, v___x_3709_, v___y_3695_);
return l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg(v___x_3710_, v___y_3678_, v___y_3680_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0___boxed(lean_object* v_docs_3713_, lean_object* v_deferred_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
lean_object* v_res_3722_; 
{
struct lean_results_1 _res = l_Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0(v_docs_3713_, v_deferred_3714_, v___y_3715_, v___y_3716_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_);
v_res_3722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3722_, 0, _res.v0);
}
lean_dec(v___y_3720_);
lean_dec_ref(v___y_3719_);
lean_dec(v___y_3718_);
lean_dec_ref(v___y_3717_);
lean_dec(v___y_3716_);
lean_dec_ref(v___y_3715_);
lean_dec_ref(v_deferred_3714_);
return v_res_3722_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoModDocString(lean_object* v_range_3723_, lean_object* v_doc_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_){
_start:
{
lean_object* v___y_3732_; uint8_t v___y_3733_; 
{
struct lean_results_1 _res = l_Lean_versoModDocString(v_range_3723_, v_doc_3724_, v_a_3725_, v_a_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_);
v___y_3732_ = _res.v0;
v___y_3733_ = _res.v1;
}
if (v___y_3733_ == 0)
{
lean_object* v_fst_3734_; lean_object* v_snd_3735_; lean_object* v___y_3736_; uint8_t v___y_3737_; 
v_fst_3734_ = lean_ctor_get(v___y_3732_, 0);
lean_inc(v_fst_3734_);
v_snd_3735_ = lean_ctor_get(v___y_3732_, 1);
lean_inc(v_snd_3735_);
lean_dec(v___y_3732_);
{
struct lean_results_1 _res = l_Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0(v_fst_3734_, v_snd_3735_, v_a_3725_, v_a_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_);
v___y_3736_ = _res.v0;
v___y_3737_ = _res.v1;
}
lean_dec(v_snd_3735_);
struct lean_results_1 _res = {v___y_3736_, v___y_3737_};
return _res;
}
else
{
uint8_t v_tag_3738_; 
v_tag_3738_ = 1;
struct lean_results_1 _res = {v___y_3732_, v_tag_3738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModDocString___boxed(lean_object* v_range_3739_, lean_object* v_doc_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_){
_start:
{
lean_object* v_res_3748_; 
{
struct lean_results_1 _res = l_Lean_addVersoModDocString(v_range_3739_, v_doc_3740_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_);
v_res_3748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3748_, 0, _res.v0);
}
lean_dec(v_a_3746_);
lean_dec_ref(v_a_3745_);
lean_dec(v_a_3744_);
lean_dec_ref(v_a_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_a_3741_);
lean_dec(v_doc_3740_);
return v_res_3748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0(lean_object* v_env_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_){
_start:
{
return l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___redArg(v_env_3749_, v___y_3753_, v___y_3755_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0___boxed(lean_object* v_env_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_){
_start:
{
lean_object* v_res_3767_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_addVersoModDocStringCore___at___00Lean_addVersoModDocString_spec__0_spec__0(v_env_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_);
v_res_3767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3767_, 0, _res.v0);
}
lean_dec(v___y_3765_);
lean_dec_ref(v___y_3764_);
lean_dec(v___y_3763_);
lean_dec_ref(v___y_3762_);
lean_dec(v___y_3761_);
lean_dec_ref(v___y_3760_);
return v_res_3767_;
}
}
lean_object* runtime_initialize_Lean_Elab_DocString(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_DeferredCheck(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Parser(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Term_TermElabM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DocString_Add(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_DeferredCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Term_TermElabM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DocString_Add(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_DocString(uint8_t builtin);
lean_object* initialize_Lean_DocString_DeferredCheck(uint8_t builtin);
lean_object* initialize_Lean_DocString_Types(uint8_t builtin);
lean_object* initialize_Lean_DocString_Parser(uint8_t builtin);
lean_object* initialize_Lean_Elab_Term_TermElabM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DocString_Add(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_DeferredCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Term_TermElabM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DocString_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DocString_Add(builtin);
}
#ifdef __cplusplus
}
#endif
