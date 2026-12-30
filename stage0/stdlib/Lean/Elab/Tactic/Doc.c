// Lean compiler output
// Module: Lean.Elab.Tactic.Doc
// Imports: import Lean.DocString import Lean.DocString.Add import Lean.Elab.DocString public import Lean.Elab.Command public import Lean.Parser.Tactic.Doc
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
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isVersoDocComment(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_parseVersoDocString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftCoreM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getVersoBlocks(lean_object*);
lean_object* l_Lean_Doc_elabBlocks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Doc_DocM_execForModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Doc_joinInlines(lean_object*);
lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Doc_withRendererFallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Doc_codeBlockLines(lean_object*, lean_object*);
lean_object* l_Lean_Doc_joinBlocks(lean_object*);
lean_object* l_Lean_Doc_prefixListLines(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Doc_prefixLines(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Doc_MarkdownM_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
extern lean_object* l_Lean_Parser_Tactic_Doc_tacticDocExtExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_Tactic_Doc_isTactic(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Parser_Tactic_Doc_alternativeOfTactic(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
extern lean_object* l_Lean_Parser_Tactic_Doc_knownTacticTagExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_withExprHover(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_Parser_Tactic_Doc_tacticNameExt;
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_constants(lean_object*);
lean_object* l_Lean_ConstMap_find_x3f_x27(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_Tactic_Doc_customTacticName___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
extern lean_object* l_Lean_Parser_Tactic_Doc_tacticTagExt;
extern lean_object* l_Lean_Parser_ParserExtension_instInhabitedState_default;
extern lean_object* l_Lean_Parser_parserExtension;
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_nestD(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_findDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_Tactic_Doc_getTacticExtensions(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__0_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__1_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__2 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__2_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "**"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__3 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__3_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__3_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__4 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__4_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "$"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__5 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__5_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "$$"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__6 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__6_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7_value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__8 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__8_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]("};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__11 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__11_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__12 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__12_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__9 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__9_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__9_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__10 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__10_value;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__13;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__14 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__14_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[^"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__15 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__15_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__16 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__16_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "!["};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__17 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__17_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed__const__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__9(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "* "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "  "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ". "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__1_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__1_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "> "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__0_value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0_value)} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___lam__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__4(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected doc string"};
static const lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__0 = (const lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__1;
static const lean_string_object l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2 = (const lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value;
static const lean_string_object l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3 = (const lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3_value;
static const lean_string_object l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4 = (const lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4_value;
static const lean_string_object l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "commentBody"};
static const lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__5 = (const lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "tactic_extension"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value_aux_0),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value_aux_1),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 244, 145, 122, 23, 135, 199, 68)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Malformed tactic extension command"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value_aux_0),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value_aux_1),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__4_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "` is not a tactic"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__11;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "` is an alternative form of `"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__13;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Missing documentation comment"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__14_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabTacticExtension(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Doc"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "elabTacticExtension"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(197, 62, 21, 167, 211, 43, 164, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(128, 44, 144, 107, 80, 40, 109, 178)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(17) << 1) | 1)),((lean_object*)(((size_t)(43) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(30) << 1) | 1)),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__0_value),((lean_object*)(((size_t)(43) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__1_value),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(17) << 1) | 1)),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(17) << 1) | 1)),((lean_object*)(((size_t)(66) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__3_value),((lean_object*)(((size_t)(47) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__4_value),((lean_object*)(((size_t)(66) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "register_tactic_tag"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value_aux_0),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value_aux_1),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__0_value),LEAN_SCALAR_PTR_LITERAL(207, 55, 57, 11, 65, 76, 175, 2)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Malformed `register_tactic_tag` command"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "elabRegisterTacticTag"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(197, 62, 21, 167, 211, 43, 164, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 30, 89, 153, 147, 186, 30, 23)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(36) << 1) | 1)),((lean_object*)(((size_t)(61) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__0_value),((lean_object*)(((size_t)(46) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__1_value),((lean_object*)(((size_t)(61) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)(((size_t)(71) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__3_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__4_value),((lean_object*)(((size_t)(71) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__5_value),LEAN_SCALAR_PTR_LITERAL(158, 68, 185, 128, 48, 210, 24, 186)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__3_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__5_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__7_value),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__2_value),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__3_value),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__4_value),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__5_value)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__8_value),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__6_value)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__0_value)} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1;
static const lean_closure_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_param___override, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__14(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__0_value;
static const lean_string_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "• "};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__1_value;
static lean_once_cell_t l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__2;
static const lean_string_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 4, .m_data = " — \""};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__3 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__3_value;
static lean_once_cell_t l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__4;
static const lean_string_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__5 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__5_value;
static lean_once_cell_t l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__6;
static const lean_string_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__7 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__7_value;
static const lean_ctor_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__7_value)}};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__8 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__8_value;
static const lean_ctor_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__8_value)}};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__9 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__9_value;
static const lean_closure_object l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__10 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__18(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__0 = (const lean_object*)&l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__0_value;
static const lean_array_object l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__1 = (const lean_object*)&l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Available tags: "};
static const lean_object* l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabPrintTacTags(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabPrintTacTags___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "printTacTags"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value_aux_0),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value_aux_1),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 6, 105, 20, 120, 144, 238, 207)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "elabPrintTacTags"};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(197, 62, 21, 167, 211, 43, 164, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(202, 38, 126, 200, 28, 172, 117, 128)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "Displays all available tactic tags, with documentation."};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(98) << 1) | 1)),((lean_object*)(((size_t)(37) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(130) << 1) | 1)),((lean_object*)(((size_t)(17) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__0_value),((lean_object*)(((size_t)(37) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__1_value),((lean_object*)(((size_t)(17) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(98) << 1) | 1)),((lean_object*)(((size_t)(41) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(98) << 1) | 1)),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__3_value),((lean_object*)(((size_t)(41) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__4_value),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_allTacticDocs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_allTacticDocs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Doc_allTacticDocs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Doc_allTacticDocs___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Doc_allTacticDocs___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_allTacticDocs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_allTacticDocs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__13(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_28_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__10));
v___x_29_ = lean_unsigned_to_nat(3u);
v___x_30_ = lean_mk_empty_array_with_capacity(v___x_29_);
v___x_31_ = lean_array_push(v___x_30_, v___x_28_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed(lean_object* v_x_36_, lean_object* v_x_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v_x_36_, v_x_37_, v_a_38_, v_a_39_, v_a_40_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec(v_a_38_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___lam__0___boxed(lean_object* v_x_45_, lean_object* v_sz_46_, lean_object* v___x_47_, lean_object* v_content_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
size_t v_sz_boxed_53_; size_t v___x_5169__boxed_54_; lean_object* v_res_55_; 
v_sz_boxed_53_ = lean_unbox_usize(v_sz_46_);
lean_dec(v_sz_46_);
v___x_5169__boxed_54_ = lean_unbox_usize(v___x_47_);
lean_dec(v___x_47_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___lam__0(v_x_45_, v_sz_boxed_53_, v___x_5169__boxed_54_, v_content_48_, v___y_49_, v___y_50_, v___y_51_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
lean_dec(v___y_49_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(lean_object* v_x_56_, lean_object* v_x_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_pieces_63_; lean_object* v_pieces_67_; 
switch(lean_ptr_tag(v_x_57_))
{
case 0:
{
lean_object* v_string_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v_tag_75_; 
lean_dec_ref(v_x_56_);
v_string_70_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_string_70_);
lean_dec_ref_known(v_x_57_, 1);
v___x_71_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_string_70_);
lean_dec_ref(v_string_70_);
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = lean_mk_empty_array_with_capacity(v___x_72_);
v___x_74_ = lean_array_push(v___x_73_, v___x_71_);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
case 1:
{
lean_object* v_content_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_127_; 
v_content_76_ = lean_ctor_get(v_x_57_, 0);
v_isSharedCheck_127_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_127_ == 0)
{
v___x_78_ = v_x_57_;
v_isShared_79_ = v_isSharedCheck_127_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_content_76_);
lean_dec(v_x_57_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_127_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_81_; 
if (v_isShared_79_ == 0)
{
lean_ctor_set_tag(v___x_78_, 9);
v___x_81_ = v___x_78_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_content_76_);
v___x_81_ = v_reuseFailAlloc_126_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
lean_object* v___x_82_; lean_object* v_snd_83_; lean_object* v_fst_84_; lean_object* v_fst_85_; lean_object* v_snd_86_; lean_object* v_pieces_88_; uint8_t v_inEmph_96_; uint8_t v_inBold_97_; uint8_t v_inLink_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_125_; 
v___x_82_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim(lean_box(0), v___x_81_);
v_snd_83_ = lean_ctor_get(v___x_82_, 1);
lean_inc(v_snd_83_);
v_fst_84_ = lean_ctor_get(v___x_82_, 0);
lean_inc(v_fst_84_);
lean_dec_ref(v___x_82_);
v_fst_85_ = lean_ctor_get(v_snd_83_, 0);
lean_inc(v_fst_85_);
v_snd_86_ = lean_ctor_get(v_snd_83_, 1);
lean_inc(v_snd_86_);
lean_dec(v_snd_83_);
v_inEmph_96_ = lean_ctor_get_uint8(v_x_56_, 0);
v_inBold_97_ = lean_ctor_get_uint8(v_x_56_, 1);
v_inLink_98_ = lean_ctor_get_uint8(v_x_56_, 2);
v_isSharedCheck_125_ = !lean_is_exclusive(v_x_56_);
if (v_isSharedCheck_125_ == 0)
{
v___x_100_ = v_x_56_;
v_isShared_101_ = v_isSharedCheck_125_;
goto v_resetjp_99_;
}
else
{
lean_dec(v_x_56_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_125_;
goto v_resetjp_99_;
}
v___jp_87_:
{
lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_89_ = lean_string_utf8_byte_size(v_snd_86_);
v___x_90_ = lean_unsigned_to_nat(0u);
v___x_91_ = lean_nat_dec_eq(v___x_89_, v___x_90_);
if (v___x_91_ == 0)
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_92_ = lean_unsigned_to_nat(1u);
v___x_93_ = lean_mk_empty_array_with_capacity(v___x_92_);
v___x_94_ = lean_array_push(v___x_93_, v_snd_86_);
v___x_95_ = lean_array_push(v_pieces_88_, v___x_94_);
v_pieces_67_ = v___x_95_;
goto v___jp_66_;
}
else
{
lean_dec(v_snd_86_);
v_pieces_67_ = v_pieces_88_;
goto v___jp_66_;
}
}
v_resetjp_99_:
{
uint8_t v___x_102_; lean_object* v___x_104_; 
v___x_102_ = 1;
if (v_isShared_101_ == 0)
{
v___x_104_ = v___x_100_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_124_, 1, v_inBold_97_);
lean_ctor_set_uint8(v_reuseFailAlloc_124_, 2, v_inLink_98_);
v___x_104_ = v_reuseFailAlloc_124_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___y_105_; uint8_t v___y_106_; 
lean_ctor_set_uint8(v___x_104_, 0, v___x_102_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v___x_104_, v_fst_85_, v_a_58_, v_a_59_, v_a_60_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
if (v___y_106_ == 0)
{
lean_object* v_pieces_108_; lean_object* v_pieces_113_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__2));
v___x_118_ = lean_string_utf8_byte_size(v_fst_84_);
v___x_119_ = lean_nat_dec_eq(v___x_118_, v___x_116_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_120_ = lean_unsigned_to_nat(1u);
v___x_121_ = lean_mk_empty_array_with_capacity(v___x_120_);
v___x_122_ = lean_array_push(v___x_121_, v_fst_84_);
v___x_123_ = lean_array_push(v___x_117_, v___x_122_);
v_pieces_113_ = v___x_123_;
goto v___jp_112_;
}
else
{
lean_dec(v_fst_84_);
v_pieces_113_ = v___x_117_;
goto v___jp_112_;
}
v___jp_107_:
{
lean_object* v___x_109_; 
v___x_109_ = lean_array_push(v_pieces_108_, v___y_105_);
if (v_inEmph_96_ == 0)
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__1));
v___x_111_ = lean_array_push(v___x_109_, v___x_110_);
v_pieces_88_ = v___x_111_;
goto v___jp_87_;
}
else
{
v_pieces_88_ = v___x_109_;
goto v___jp_87_;
}
}
v___jp_112_:
{
if (v_inEmph_96_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__1));
v___x_115_ = lean_array_push(v_pieces_113_, v___x_114_);
v_pieces_108_ = v___x_115_;
goto v___jp_107_;
}
else
{
v_pieces_108_ = v_pieces_113_;
goto v___jp_107_;
}
}
}
else
{
lean_dec(v_snd_86_);
lean_dec(v_fst_84_);
struct lean_results_1 _res = {v___y_105_, v___y_106_};
return _res;
}
}
}
}
}
}
case 2:
{
lean_object* v_content_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_179_; 
v_content_128_ = lean_ctor_get(v_x_57_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_179_ == 0)
{
v___x_130_ = v_x_57_;
v_isShared_131_ = v_isSharedCheck_179_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_content_128_);
lean_dec(v_x_57_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_179_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_133_; 
if (v_isShared_131_ == 0)
{
lean_ctor_set_tag(v___x_130_, 9);
v___x_133_ = v___x_130_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_content_128_);
v___x_133_ = v_reuseFailAlloc_178_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v___x_134_; lean_object* v_snd_135_; lean_object* v_fst_136_; lean_object* v_fst_137_; lean_object* v_snd_138_; lean_object* v_pieces_140_; uint8_t v_inEmph_148_; uint8_t v_inBold_149_; uint8_t v_inLink_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_177_; 
v___x_134_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim(lean_box(0), v___x_133_);
v_snd_135_ = lean_ctor_get(v___x_134_, 1);
lean_inc(v_snd_135_);
v_fst_136_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_fst_136_);
lean_dec_ref(v___x_134_);
v_fst_137_ = lean_ctor_get(v_snd_135_, 0);
lean_inc(v_fst_137_);
v_snd_138_ = lean_ctor_get(v_snd_135_, 1);
lean_inc(v_snd_138_);
lean_dec(v_snd_135_);
v_inEmph_148_ = lean_ctor_get_uint8(v_x_56_, 0);
v_inBold_149_ = lean_ctor_get_uint8(v_x_56_, 1);
v_inLink_150_ = lean_ctor_get_uint8(v_x_56_, 2);
v_isSharedCheck_177_ = !lean_is_exclusive(v_x_56_);
if (v_isSharedCheck_177_ == 0)
{
v___x_152_ = v_x_56_;
v_isShared_153_ = v_isSharedCheck_177_;
goto v_resetjp_151_;
}
else
{
lean_dec(v_x_56_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_177_;
goto v_resetjp_151_;
}
v___jp_139_:
{
lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_141_ = lean_string_utf8_byte_size(v_snd_138_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_nat_dec_eq(v___x_141_, v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_mk_empty_array_with_capacity(v___x_144_);
v___x_146_ = lean_array_push(v___x_145_, v_snd_138_);
v___x_147_ = lean_array_push(v_pieces_140_, v___x_146_);
v_pieces_63_ = v___x_147_;
goto v___jp_62_;
}
else
{
lean_dec(v_snd_138_);
v_pieces_63_ = v_pieces_140_;
goto v___jp_62_;
}
}
v_resetjp_151_:
{
uint8_t v___x_154_; lean_object* v___x_156_; 
v___x_154_ = 1;
if (v_isShared_153_ == 0)
{
v___x_156_ = v___x_152_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_176_, 0, v_inEmph_148_);
lean_ctor_set_uint8(v_reuseFailAlloc_176_, 2, v_inLink_150_);
v___x_156_ = v_reuseFailAlloc_176_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
lean_object* v___y_157_; uint8_t v___y_158_; 
lean_ctor_set_uint8(v___x_156_, 1, v___x_154_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v___x_156_, v_fst_137_, v_a_58_, v_a_59_, v_a_60_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
lean_object* v_pieces_160_; lean_object* v_pieces_165_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_168_ = lean_unsigned_to_nat(0u);
v___x_169_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__2));
v___x_170_ = lean_string_utf8_byte_size(v_fst_136_);
v___x_171_ = lean_nat_dec_eq(v___x_170_, v___x_168_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_172_ = lean_unsigned_to_nat(1u);
v___x_173_ = lean_mk_empty_array_with_capacity(v___x_172_);
v___x_174_ = lean_array_push(v___x_173_, v_fst_136_);
v___x_175_ = lean_array_push(v___x_169_, v___x_174_);
v_pieces_165_ = v___x_175_;
goto v___jp_164_;
}
else
{
lean_dec(v_fst_136_);
v_pieces_165_ = v___x_169_;
goto v___jp_164_;
}
v___jp_159_:
{
lean_object* v___x_161_; 
v___x_161_ = lean_array_push(v_pieces_160_, v___y_157_);
if (v_inBold_149_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_162_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__4));
v___x_163_ = lean_array_push(v___x_161_, v___x_162_);
v_pieces_140_ = v___x_163_;
goto v___jp_139_;
}
else
{
v_pieces_140_ = v___x_161_;
goto v___jp_139_;
}
}
v___jp_164_:
{
if (v_inBold_149_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__4));
v___x_167_ = lean_array_push(v_pieces_165_, v___x_166_);
v_pieces_160_ = v___x_167_;
goto v___jp_159_;
}
else
{
v_pieces_160_ = v_pieces_165_;
goto v___jp_159_;
}
}
}
else
{
lean_dec(v_snd_138_);
lean_dec(v_fst_136_);
struct lean_results_1 _res = {v___y_157_, v___y_158_};
return _res;
}
}
}
}
}
}
case 3:
{
lean_object* v_string_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v_tag_185_; 
lean_dec_ref(v_x_56_);
v_string_180_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_string_180_);
lean_dec_ref_known(v_x_57_, 1);
v___x_181_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(v_string_180_);
v___x_182_ = lean_unsigned_to_nat(1u);
v___x_183_ = lean_mk_empty_array_with_capacity(v___x_182_);
v___x_184_ = lean_array_push(v___x_183_, v___x_181_);
v_tag_185_ = 0;
struct lean_results_1 _res = {v___x_184_, v_tag_185_};
return _res;
}
case 4:
{
uint8_t v_mode_186_; 
lean_dec_ref(v_x_56_);
v_mode_186_ = lean_ctor_get_uint8(v_x_57_, sizeof(void*)*1);
if (v_mode_186_ == 0)
{
lean_object* v_string_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v_tag_194_; 
v_string_187_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_string_187_);
lean_dec_ref_known(v_x_57_, 1);
v___x_188_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__5));
v___x_189_ = lean_string_append(v___x_188_, v_string_187_);
lean_dec_ref(v_string_187_);
v___x_190_ = lean_string_append(v___x_189_, v___x_188_);
v___x_191_ = lean_unsigned_to_nat(1u);
v___x_192_ = lean_mk_empty_array_with_capacity(v___x_191_);
v___x_193_ = lean_array_push(v___x_192_, v___x_190_);
v_tag_194_ = 0;
struct lean_results_1 _res = {v___x_193_, v_tag_194_};
return _res;
}
else
{
lean_object* v_string_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v_tag_202_; 
v_string_195_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_string_195_);
lean_dec_ref_known(v_x_57_, 1);
v___x_196_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__6));
v___x_197_ = lean_string_append(v___x_196_, v_string_195_);
lean_dec_ref(v_string_195_);
v___x_198_ = lean_string_append(v___x_197_, v___x_196_);
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = lean_mk_empty_array_with_capacity(v___x_199_);
v___x_201_ = lean_array_push(v___x_200_, v___x_198_);
v_tag_202_ = 0;
struct lean_results_1 _res = {v___x_201_, v_tag_202_};
return _res;
}
}
case 5:
{
lean_object* v___x_203_; uint8_t v_tag_204_; 
lean_dec_ref_known(v_x_57_, 1);
lean_dec_ref(v_x_56_);
v___x_203_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__8));
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
case 6:
{
uint8_t v_inLink_205_; 
v_inLink_205_ = lean_ctor_get_uint8(v_x_56_, 2);
if (v_inLink_205_ == 0)
{
lean_object* v_content_206_; lean_object* v_url_207_; uint8_t v_inEmph_208_; uint8_t v_inBold_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_232_; 
v_content_206_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_content_206_);
v_url_207_ = lean_ctor_get(v_x_57_, 1);
lean_inc_ref(v_url_207_);
lean_dec_ref_known(v_x_57_, 2);
v_inEmph_208_ = lean_ctor_get_uint8(v_x_56_, 0);
v_inBold_209_ = lean_ctor_get_uint8(v_x_56_, 1);
v_isSharedCheck_232_ = !lean_is_exclusive(v_x_56_);
if (v_isSharedCheck_232_ == 0)
{
v___x_211_ = v_x_56_;
v_isShared_212_ = v_isSharedCheck_232_;
goto v_resetjp_210_;
}
else
{
lean_dec(v_x_56_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_232_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
uint8_t v___x_213_; lean_object* v___x_215_; 
v___x_213_ = 1;
if (v_isShared_212_ == 0)
{
v___x_215_ = v___x_211_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_231_, 0, v_inEmph_208_);
lean_ctor_set_uint8(v_reuseFailAlloc_231_, 1, v_inBold_209_);
v___x_215_ = v_reuseFailAlloc_231_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
lean_ctor_set_uint8(v___x_215_, 2, v___x_213_);
v___x_216_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_216_, 0, v_content_206_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v___x_215_, v___x_216_, v_a_58_, v_a_59_, v_a_60_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v_tag_230_; 
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = lean_mk_empty_array_with_capacity(v___x_219_);
v___x_221_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__11));
v___x_222_ = lean_string_append(v___x_221_, v_url_207_);
lean_dec_ref(v_url_207_);
v___x_223_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__12));
v___x_224_ = lean_string_append(v___x_222_, v___x_223_);
v___x_225_ = lean_array_push(v___x_220_, v___x_224_);
v___x_226_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__13, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__13_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__13);
v___x_227_ = lean_array_push(v___x_226_, v___y_217_);
v___x_228_ = lean_array_push(v___x_227_, v___x_225_);
v___x_229_ = l_Lean_Doc_joinInlines(v___x_228_);
lean_dec_ref(v___x_228_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
else
{
lean_dec_ref(v_url_207_);
struct lean_results_1 _res = {v___y_217_, v___y_218_};
return _res;
}
}
}
}
else
{
lean_object* v_content_233_; size_t v_sz_234_; size_t v___x_235_; lean_object* v___y_236_; uint8_t v___y_237_; 
v_content_233_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_content_233_);
lean_dec_ref_known(v_x_57_, 2);
v_sz_234_ = lean_array_size(v_content_233_);
v___x_235_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_56_, v_sz_234_, v___x_235_, v_content_233_, v_a_58_, v_a_59_, v_a_60_);
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
if (v___y_237_ == 0)
{
lean_object* v___x_238_; uint8_t v_tag_239_; 
v___x_238_ = l_Lean_Doc_joinInlines(v___y_236_);
lean_dec(v___y_236_);
v_tag_239_ = 0;
struct lean_results_1 _res = {v___x_238_, v_tag_239_};
return _res;
}
else
{
uint8_t v_tag_240_; 
v_tag_240_ = 1;
struct lean_results_1 _res = {v___y_236_, v_tag_240_};
return _res;
}
}
}
case 7:
{
lean_object* v_name_241_; lean_object* v_content_242_; size_t v_sz_243_; size_t v___x_244_; lean_object* v___y_245_; uint8_t v___y_246_; 
v_name_241_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_name_241_);
v_content_242_ = lean_ctor_get(v_x_57_, 1);
lean_inc_ref(v_content_242_);
lean_dec_ref_known(v_x_57_, 2);
v_sz_243_ = lean_array_size(v_content_242_);
v___x_244_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_56_, v_sz_243_, v___x_244_, v_content_242_, v_a_58_, v_a_59_, v_a_60_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___y_251_; uint8_t v___y_252_; 
v___x_247_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__14));
v___x_248_ = l_Lean_Doc_joinInlines(v___y_245_);
lean_dec(v___y_245_);
v___x_249_ = lean_array_to_list(v___x_248_);
v___x_250_ = l_String_intercalate(v___x_247_, v___x_249_);
lean_inc_ref(v_name_241_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(v_name_241_, v___x_250_, v_a_58_, v_a_59_, v_a_60_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v_tag_260_; 
lean_dec(v___y_251_);
v___x_253_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__15));
v___x_254_ = lean_string_append(v___x_253_, v_name_241_);
lean_dec_ref(v_name_241_);
v___x_255_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__16));
v___x_256_ = lean_string_append(v___x_254_, v___x_255_);
v___x_257_ = lean_unsigned_to_nat(1u);
v___x_258_ = lean_mk_empty_array_with_capacity(v___x_257_);
v___x_259_ = lean_array_push(v___x_258_, v___x_256_);
v_tag_260_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_260_};
return _res;
}
else
{
uint8_t v_tag_261_; 
lean_dec_ref(v_name_241_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_261_};
return _res;
}
}
else
{
uint8_t v_tag_262_; 
lean_dec_ref(v_name_241_);
v_tag_262_ = 1;
struct lean_results_1 _res = {v___y_245_, v_tag_262_};
return _res;
}
}
case 8:
{
lean_object* v_alt_263_; lean_object* v_url_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; uint8_t v_tag_276_; 
lean_dec_ref(v_x_56_);
v_alt_263_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_alt_263_);
v_url_264_ = lean_ctor_get(v_x_57_, 1);
lean_inc_ref(v_url_264_);
lean_dec_ref_known(v_x_57_, 2);
v___x_265_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__17));
v___x_266_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_alt_263_);
lean_dec_ref(v_alt_263_);
v___x_267_ = lean_string_append(v___x_265_, v___x_266_);
lean_dec_ref(v___x_266_);
v___x_268_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__11));
v___x_269_ = lean_string_append(v___x_267_, v___x_268_);
v___x_270_ = lean_string_append(v___x_269_, v_url_264_);
lean_dec_ref(v_url_264_);
v___x_271_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__12));
v___x_272_ = lean_string_append(v___x_270_, v___x_271_);
v___x_273_ = lean_unsigned_to_nat(1u);
v___x_274_ = lean_mk_empty_array_with_capacity(v___x_273_);
v___x_275_ = lean_array_push(v___x_274_, v___x_272_);
v_tag_276_ = 0;
struct lean_results_1 _res = {v___x_275_, v_tag_276_};
return _res;
}
case 9:
{
lean_object* v_content_277_; size_t v_sz_278_; size_t v___x_279_; lean_object* v___y_280_; uint8_t v___y_281_; 
v_content_277_ = lean_ctor_get(v_x_57_, 0);
lean_inc_ref(v_content_277_);
lean_dec_ref_known(v_x_57_, 1);
v_sz_278_ = lean_array_size(v_content_277_);
v___x_279_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_56_, v_sz_278_, v___x_279_, v_content_277_, v_a_58_, v_a_59_, v_a_60_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
if (v___y_281_ == 0)
{
lean_object* v___x_282_; uint8_t v_tag_283_; 
v___x_282_ = l_Lean_Doc_joinInlines(v___y_280_);
lean_dec(v___y_280_);
v_tag_283_ = 0;
struct lean_results_1 _res = {v___x_282_, v_tag_283_};
return _res;
}
else
{
uint8_t v_tag_284_; 
v_tag_284_ = 1;
struct lean_results_1 _res = {v___y_280_, v_tag_284_};
return _res;
}
}
case 10:
{
lean_object* v_container_285_; 
v_container_285_ = lean_ctor_get(v_x_57_, 0);
if (lean_obj_tag(v_container_285_) == 0)
{
lean_object* v_content_286_; lean_object* v_val_287_; lean_object* v___x_288_; size_t v_sz_289_; size_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v_fallback_293_; lean_object* v___x_294_; lean_object* v___y_295_; uint8_t v___y_296_; 
lean_inc_ref(v_container_285_);
v_content_286_ = lean_ctor_get(v_x_57_, 1);
lean_inc_ref_n(v_content_286_, 2);
lean_dec_ref_known(v_x_57_, 2);
v_val_287_ = lean_ctor_get(v_container_285_, 0);
lean_inc(v_val_287_);
lean_dec_ref_known(v_container_285_, 1);
lean_inc_ref_n(v_x_56_, 2);
v___x_288_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed), 6, 1);
lean_closure_set(v___x_288_, 0, v_x_56_);
v_sz_289_ = lean_array_size(v_content_286_);
v___x_290_ = ((size_t)0ULL);
v___x_291_ = lean_box_usize(v_sz_289_);
v___x_292_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed__const__1));
v_fallback_293_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___lam__0___boxed), 8, 4);
lean_closure_set(v_fallback_293_, 0, v_x_56_);
lean_closure_set(v_fallback_293_, 1, v___x_291_);
lean_closure_set(v_fallback_293_, 2, v___x_292_);
lean_closure_set(v_fallback_293_, 3, v_content_286_);
v___x_294_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_287_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v___x_294_, v_a_59_, v_a_60_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
lean_dec(v___x_294_);
if (v___y_296_ == 0)
{
if (!lean_is_scalar(v___y_295_))
{
lean_object* v_val_302_; lean_object* v___x_303_; 
lean_dec_ref(v_x_56_);
v_val_302_ = lean_ctor_get(v___y_295_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v___y_295_, 1);
v___x_303_ = lean_apply_3(v_val_302_, v___x_288_, v_val_287_, v_content_286_);
return l_Lean_Doc_withRendererFallback(v_fallback_293_, v___x_303_, v_a_58_, v_a_59_, v_a_60_);
}
else
{
lean_object* v___y_297_; uint8_t v___y_298_; 
lean_dec_ref(v_fallback_293_);
lean_dec_ref(v___x_288_);
lean_dec(v_val_287_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_56_, v_sz_289_, v___x_290_, v_content_286_, v_a_58_, v_a_59_, v_a_60_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
if (v___y_298_ == 0)
{
lean_object* v___x_299_; uint8_t v_tag_300_; 
v___x_299_ = l_Lean_Doc_joinInlines(v___y_297_);
lean_dec(v___y_297_);
v_tag_300_ = 0;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
else
{
uint8_t v_tag_301_; 
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_297_, v_tag_301_};
return _res;
}
}
}
else
{
uint8_t v_tag_306_; 
lean_dec_ref(v_fallback_293_);
lean_dec_ref(v___x_288_);
lean_dec(v_val_287_);
lean_dec_ref(v_content_286_);
lean_dec_ref(v_x_56_);
v_tag_306_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_306_};
return _res;
}
}
else
{
lean_object* v_content_307_; size_t v_sz_308_; size_t v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v_content_307_ = lean_ctor_get(v_x_57_, 1);
lean_inc_ref(v_content_307_);
lean_dec_ref_known(v_x_57_, 2);
v_sz_308_ = lean_array_size(v_content_307_);
v___x_309_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_56_, v_sz_308_, v___x_309_, v_content_307_, v_a_58_, v_a_59_, v_a_60_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
lean_object* v___x_312_; uint8_t v_tag_313_; 
v___x_312_ = l_Lean_Doc_joinInlines(v___y_310_);
lean_dec(v___y_310_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_312_, v_tag_313_};
return _res;
}
else
{
uint8_t v_tag_314_; 
v_tag_314_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_314_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_62_:
{
lean_object* v___x_64_; uint8_t v_tag_65_; 
v___x_64_ = l_Lean_Doc_joinInlines(v_pieces_63_);
lean_dec_ref(v_pieces_63_);
v_tag_65_ = 0;
struct lean_results_1 _res = {v___x_64_, v_tag_65_};
return _res;
}
v___jp_66_:
{
lean_object* v___x_68_; uint8_t v_tag_69_; 
v___x_68_ = l_Lean_Doc_joinInlines(v_pieces_67_);
lean_dec_ref(v_pieces_67_);
v_tag_69_ = 0;
struct lean_results_1 _res = {v___x_68_, v_tag_69_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(lean_object* v_x_315_, size_t v_sz_316_, size_t v_i_317_, lean_object* v_bs_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
uint8_t v___x_323_; 
v___x_323_ = lean_usize_dec_lt(v_i_317_, v_sz_316_);
if (v___x_323_ == 0)
{
uint8_t v_tag_324_; 
lean_dec_ref(v_x_315_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v_bs_318_, v_tag_324_};
return _res;
}
else
{
lean_object* v_v_325_; lean_object* v___x_326_; lean_object* v_bs_x27_327_; lean_object* v___y_328_; uint8_t v___y_329_; 
v_v_325_ = lean_array_uget(v_bs_318_, v_i_317_);
v___x_326_ = lean_unsigned_to_nat(0u);
v_bs_x27_327_ = lean_array_uset(v_bs_318_, v_i_317_, v___x_326_);
lean_inc_ref(v_x_315_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v_x_315_, v_v_325_, v___y_319_, v___y_320_, v___y_321_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
if (v___y_329_ == 0)
{
size_t v___x_330_; size_t v___x_331_; lean_object* v___x_332_; 
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_317_, v___x_330_);
v___x_332_ = lean_array_uset(v_bs_x27_327_, v_i_317_, v___y_328_);
v_i_317_ = v___x_331_;
v_bs_318_ = v___x_332_;
goto _start;
}
else
{
uint8_t v_tag_335_; 
lean_dec_ref(v_bs_x27_327_);
lean_dec_ref(v_x_315_);
v_tag_335_ = 1;
struct lean_results_1 _res = {v___y_328_, v_tag_335_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___lam__0(lean_object* v_x_336_, size_t v_sz_337_, size_t v___x_338_, lean_object* v_content_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v___y_344_; uint8_t v___y_345_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_336_, v_sz_337_, v___x_338_, v_content_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_344_ = _res.v0;
v___y_345_ = _res.v1;
}
if (v___y_345_ == 0)
{
lean_object* v___x_346_; uint8_t v_tag_347_; 
v___x_346_ = l_Lean_Doc_joinInlines(v___y_344_);
lean_dec(v___y_344_);
v_tag_347_ = 0;
struct lean_results_1 _res = {v___x_346_, v_tag_347_};
return _res;
}
else
{
uint8_t v_tag_348_; 
v_tag_348_ = 1;
struct lean_results_1 _res = {v___y_344_, v_tag_348_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4___boxed(lean_object* v_x_349_, lean_object* v_sz_350_, lean_object* v_i_351_, lean_object* v_bs_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
size_t v_sz_boxed_357_; size_t v_i_boxed_358_; lean_object* v_res_359_; 
v_sz_boxed_357_ = lean_unbox_usize(v_sz_350_);
lean_dec(v_sz_350_);
v_i_boxed_358_ = lean_unbox_usize(v_i_351_);
lean_dec(v_i_351_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2_spec__4(v_x_349_, v_sz_boxed_357_, v_i_boxed_358_, v_bs_352_, v___y_353_, v___y_354_, v___y_355_);
v_res_359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_359_, 0, _res.v0);
}
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
lean_dec(v___y_353_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__9(lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
lean_object* v_zero_362_; uint8_t v_isZero_363_; 
v_zero_362_ = lean_unsigned_to_nat(0u);
v_isZero_363_ = lean_nat_dec_eq(v_x_360_, v_zero_362_);
if (v_isZero_363_ == 1)
{
lean_dec(v_x_360_);
return v_x_361_;
}
else
{
uint32_t v___x_364_; lean_object* v_one_365_; lean_object* v_n_366_; lean_object* v___x_367_; 
v___x_364_ = 32;
v_one_365_ = lean_unsigned_to_nat(1u);
v_n_366_ = lean_nat_sub(v_x_360_, v_one_365_);
lean_dec(v_x_360_);
v___x_367_ = lean_string_push(v_x_361_, v___x_364_);
v_x_360_ = v_n_366_;
v_x_361_ = v___x_367_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8(size_t v_sz_373_, size_t v_i_374_, lean_object* v_bs_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = lean_usize_dec_lt(v_i_374_, v_sz_373_);
if (v___x_380_ == 0)
{
uint8_t v_tag_381_; 
v_tag_381_ = 0;
struct lean_results_1 _res = {v_bs_375_, v_tag_381_};
return _res;
}
else
{
lean_object* v_v_382_; lean_object* v___x_383_; lean_object* v_bs_x27_384_; size_t v_sz_385_; size_t v___x_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v_v_382_ = lean_array_uget(v_bs_375_, v_i_374_);
v___x_383_ = lean_unsigned_to_nat(0u);
v_bs_x27_384_ = lean_array_uset(v_bs_375_, v_i_374_, v___x_383_);
v_sz_385_ = lean_array_size(v_v_382_);
v___x_386_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_385_, v___x_386_, v_v_382_, v___y_376_, v___y_377_, v___y_378_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; size_t v___x_393_; size_t v___x_394_; lean_object* v___x_395_; 
v___x_389_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__0));
v___x_390_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__1));
v___x_391_ = l_Lean_Doc_joinBlocks(v___y_387_);
lean_dec(v___y_387_);
v___x_392_ = l_Lean_Doc_prefixListLines(v___x_389_, v___x_390_, v___x_391_);
v___x_393_ = ((size_t)1ULL);
v___x_394_ = lean_usize_add(v_i_374_, v___x_393_);
v___x_395_ = lean_array_uset(v_bs_x27_384_, v_i_374_, v___x_392_);
v_i_374_ = v___x_394_;
v_bs_375_ = v___x_395_;
goto _start;
}
else
{
lean_dec_ref(v_bs_x27_384_);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10(lean_object* v_as_399_, size_t v_sz_400_, size_t v_i_401_, lean_object* v_b_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
uint8_t v___x_407_; 
v___x_407_ = lean_usize_dec_lt(v_i_401_, v_sz_400_);
if (v___x_407_ == 0)
{
uint8_t v_tag_408_; 
v_tag_408_ = 0;
struct lean_results_1 _res = {v_b_402_, v_tag_408_};
return _res;
}
else
{
lean_object* v_fst_409_; lean_object* v_snd_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_438_; 
v_fst_409_ = lean_ctor_get(v_b_402_, 0);
v_snd_410_ = lean_ctor_get(v_b_402_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v_b_402_);
if (v_isSharedCheck_438_ == 0)
{
v___x_412_ = v_b_402_;
v_isShared_413_ = v_isSharedCheck_438_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_snd_410_);
lean_inc(v_fst_409_);
lean_dec(v_b_402_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_438_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_414_; lean_object* v_a_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; size_t v_sz_422_; size_t v___x_423_; lean_object* v___y_424_; uint8_t v___y_425_; 
v___x_414_ = lean_unsigned_to_nat(1u);
v_a_415_ = lean_array_uget_borrowed(v_as_399_, v_i_401_);
v___x_416_ = l_Nat_reprFast(v_snd_410_);
v___x_417_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10___closed__0));
v___x_418_ = lean_string_append(v___x_416_, v___x_417_);
v___x_419_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7));
v___x_420_ = lean_string_utf8_byte_size(v___x_418_);
v___x_421_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__9(v___x_420_, v___x_419_);
v_sz_422_ = lean_array_size(v_a_415_);
v___x_423_ = ((size_t)0ULL);
lean_inc(v_a_415_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_422_, v___x_423_, v_a_415_, v___y_403_, v___y_404_, v___y_405_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
if (v___y_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_431_; 
v___x_426_ = l_Lean_Doc_joinBlocks(v___y_424_);
lean_dec(v___y_424_);
v___x_427_ = l_Lean_Doc_prefixListLines(v___x_418_, v___x_421_, v___x_426_);
v___x_428_ = lean_array_push(v_fst_409_, v___x_427_);
v___x_429_ = lean_nat_add(v_snd_410_, v___x_414_);
lean_dec(v_snd_410_);
if (v_isShared_413_ == 0)
{
lean_ctor_set(v___x_412_, 1, v___x_429_);
lean_ctor_set(v___x_412_, 0, v___x_428_);
v___x_431_ = v___x_412_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v___x_428_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v___x_429_);
v___x_431_ = v_reuseFailAlloc_436_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
size_t v___x_432_; size_t v___x_433_; 
v___x_432_ = ((size_t)1ULL);
v___x_433_ = lean_usize_add(v_i_401_, v___x_432_);
v_i_401_ = v___x_433_;
v_b_402_ = v___x_431_;
goto _start;
}
}
else
{
uint8_t v_tag_437_; 
lean_dec_ref(v___x_421_);
lean_dec_ref(v___x_418_);
lean_del_object(v___x_412_);
lean_dec(v_snd_410_);
lean_dec(v_fst_409_);
v_tag_437_ = 1;
struct lean_results_1 _res = {v___y_424_, v_tag_437_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11(size_t v_sz_444_, size_t v_i_445_, lean_object* v_bs_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
uint8_t v___x_451_; 
v___x_451_ = lean_usize_dec_lt(v_i_445_, v_sz_444_);
if (v___x_451_ == 0)
{
uint8_t v_tag_452_; 
v_tag_452_ = 0;
struct lean_results_1 _res = {v_bs_446_, v_tag_452_};
return _res;
}
else
{
lean_object* v_v_453_; lean_object* v___x_454_; lean_object* v_term_455_; lean_object* v_desc_456_; lean_object* v___x_457_; lean_object* v_bs_x27_458_; lean_object* v___x_459_; lean_object* v___y_460_; uint8_t v___y_461_; 
v_v_453_ = lean_array_uget_borrowed(v_bs_446_, v_i_445_);
v___x_454_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0));
v_term_455_ = lean_ctor_get(v_v_453_, 0);
lean_inc_ref(v_term_455_);
v_desc_456_ = lean_ctor_get(v_v_453_, 1);
lean_inc_ref(v_desc_456_);
v___x_457_ = lean_unsigned_to_nat(0u);
v_bs_x27_458_ = lean_array_uset(v_bs_446_, v_i_445_, v___x_457_);
v___x_459_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_459_, 0, v_term_455_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v___x_454_, v___x_459_, v___y_447_, v___y_448_, v___y_449_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
size_t v_sz_462_; size_t v___x_463_; lean_object* v___y_464_; uint8_t v___y_465_; 
v_sz_462_ = lean_array_size(v_desc_456_);
v___x_463_ = ((size_t)0ULL);
lean_inc_ref(v_desc_456_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_462_, v___x_463_, v_desc_456_, v___y_447_, v___y_448_, v___y_449_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v___y_467_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_mk_empty_array_with_capacity(v___x_476_);
v___x_478_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__2));
v___x_479_ = lean_unsigned_to_nat(2u);
v___x_480_ = lean_mk_empty_array_with_capacity(v___x_479_);
v___x_481_ = lean_array_push(v___x_480_, v___y_460_);
v___x_482_ = lean_array_push(v___x_481_, v___x_478_);
v___x_483_ = l_Lean_Doc_joinInlines(v___x_482_);
lean_dec_ref(v___x_482_);
v___x_484_ = lean_array_get_size(v_desc_456_);
lean_dec_ref(v_desc_456_);
v___x_485_ = lean_nat_dec_le(v___x_484_, v___x_476_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_486_ = lean_array_push(v___x_477_, v___x_483_);
v___x_487_ = l_Array_append___redArg(v___x_486_, v___y_464_);
lean_dec(v___y_464_);
v___x_488_ = l_Lean_Doc_joinBlocks(v___x_487_);
lean_dec_ref(v___x_487_);
v___y_467_ = v___x_488_;
goto v___jp_466_;
}
else
{
lean_object* v___x_489_; lean_object* v___x_490_; 
lean_dec_ref(v___x_477_);
v___x_489_ = l_Lean_Doc_joinBlocks(v___y_464_);
lean_dec(v___y_464_);
v___x_490_ = l_Array_append___redArg(v___x_483_, v___x_489_);
lean_dec_ref(v___x_489_);
v___y_467_ = v___x_490_;
goto v___jp_466_;
}
v___jp_466_:
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; size_t v___x_471_; size_t v___x_472_; lean_object* v___x_473_; 
v___x_468_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__0));
v___x_469_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___closed__1));
v___x_470_ = l_Lean_Doc_prefixListLines(v___x_468_, v___x_469_, v___y_467_);
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_445_, v___x_471_);
v___x_473_ = lean_array_uset(v_bs_x27_458_, v_i_445_, v___x_470_);
v_i_445_ = v___x_472_;
v_bs_446_ = v___x_473_;
goto _start;
}
}
else
{
lean_dec(v___y_460_);
lean_dec_ref(v_bs_x27_458_);
lean_dec_ref(v_desc_456_);
struct lean_results_1 _res = {v___y_464_, v___y_465_};
return _res;
}
}
else
{
uint8_t v_tag_491_; 
lean_dec_ref(v_bs_x27_458_);
lean_dec_ref(v_desc_456_);
v_tag_491_ = 1;
struct lean_results_1 _res = {v___y_460_, v_tag_491_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___boxed(lean_object* v_x_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
lean_object* v_res_500_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2(v_x_495_, v_a_496_, v_a_497_, v_a_498_);
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
lean_dec(v_a_498_);
lean_dec_ref(v_a_497_);
lean_dec(v_a_496_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___lam__0___boxed(lean_object* v_sz_501_, lean_object* v___x_502_, lean_object* v_content_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
size_t v_sz_boxed_508_; size_t v___x_5887__boxed_509_; lean_object* v_res_510_; 
v_sz_boxed_508_ = lean_unbox_usize(v_sz_501_);
lean_dec(v_sz_501_);
v___x_5887__boxed_509_ = lean_unbox_usize(v___x_502_);
lean_dec(v___x_502_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___lam__0(v_sz_boxed_508_, v___x_5887__boxed_509_, v_content_503_, v___y_504_, v___y_505_, v___y_506_);
v_res_510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_510_, 0, _res.v0);
}
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
lean_dec(v___y_504_);
return v_res_510_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2(lean_object* v_x_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_){
_start:
{
switch(lean_ptr_tag(v_x_511_))
{
case 0:
{
lean_object* v_contents_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_526_; 
v_contents_516_ = lean_ctor_get(v_x_511_, 0);
v_isSharedCheck_526_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_526_ == 0)
{
v___x_518_ = v_x_511_;
v_isShared_519_ = v_isSharedCheck_526_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_contents_516_);
lean_dec(v_x_511_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_526_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0));
if (v_isShared_519_ == 0)
{
lean_ctor_set_tag(v___x_518_, 9);
v___x_522_ = v___x_518_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v_contents_516_);
v___x_522_ = v_reuseFailAlloc_525_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v___x_520_, v___x_522_, v_a_512_, v_a_513_, v_a_514_);
}
}
}
case 1:
{
lean_object* v_content_527_; lean_object* v___x_528_; lean_object* v___x_529_; uint8_t v_tag_530_; 
v_content_527_ = lean_ctor_get(v_x_511_, 0);
lean_inc_ref(v_content_527_);
lean_dec_ref_known(v_x_511_, 1);
v___x_528_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7));
v___x_529_ = l_Lean_Doc_codeBlockLines(v_content_527_, v___x_528_);
v_tag_530_ = 0;
struct lean_results_1 _res = {v___x_529_, v_tag_530_};
return _res;
}
case 2:
{
lean_object* v_items_531_; size_t v_sz_532_; size_t v___x_533_; lean_object* v___y_534_; uint8_t v___y_535_; 
v_items_531_ = lean_ctor_get(v_x_511_, 0);
lean_inc_ref(v_items_531_);
lean_dec_ref_known(v_x_511_, 1);
v_sz_532_ = lean_array_size(v_items_531_);
v___x_533_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8(v_sz_532_, v___x_533_, v_items_531_, v_a_512_, v_a_513_, v_a_514_);
v___y_534_ = _res.v0;
v___y_535_ = _res.v1;
}
if (v___y_535_ == 0)
{
lean_object* v___x_536_; uint8_t v_tag_537_; 
v___x_536_ = l_Lean_Doc_joinBlocks(v___y_534_);
lean_dec(v___y_534_);
v_tag_537_ = 0;
struct lean_results_1 _res = {v___x_536_, v_tag_537_};
return _res;
}
else
{
uint8_t v_tag_538_; 
v_tag_538_ = 1;
struct lean_results_1 _res = {v___y_534_, v_tag_538_};
return _res;
}
}
case 3:
{
lean_object* v_start_539_; lean_object* v_items_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_561_; 
v_start_539_ = lean_ctor_get(v_x_511_, 0);
v_items_540_ = lean_ctor_get(v_x_511_, 1);
v_isSharedCheck_561_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_561_ == 0)
{
v___x_542_ = v_x_511_;
v_isShared_543_ = v_isSharedCheck_561_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_items_540_);
lean_inc(v_start_539_);
lean_dec(v_x_511_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_561_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v_out_544_; lean_object* v___y_546_; lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v_out_544_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__2));
v___x_558_ = lean_unsigned_to_nat(1u);
v___x_559_ = l_Int_toNat(v_start_539_);
lean_dec(v_start_539_);
v___x_560_ = lean_nat_dec_le(v___x_558_, v___x_559_);
if (v___x_560_ == 0)
{
lean_dec(v___x_559_);
v___y_546_ = v___x_558_;
goto v___jp_545_;
}
else
{
v___y_546_ = v___x_559_;
goto v___jp_545_;
}
v___jp_545_:
{
lean_object* v___x_548_; 
if (v_isShared_543_ == 0)
{
lean_ctor_set_tag(v___x_542_, 0);
lean_ctor_set(v___x_542_, 1, v___y_546_);
lean_ctor_set(v___x_542_, 0, v_out_544_);
v___x_548_ = v___x_542_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_out_544_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v___y_546_);
v___x_548_ = v_reuseFailAlloc_557_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
size_t v_sz_549_; size_t v___x_550_; lean_object* v___y_551_; uint8_t v___y_552_; 
v_sz_549_ = lean_array_size(v_items_540_);
v___x_550_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10(v_items_540_, v_sz_549_, v___x_550_, v___x_548_, v_a_512_, v_a_513_, v_a_514_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
lean_dec_ref(v_items_540_);
if (v___y_552_ == 0)
{
lean_object* v_fst_553_; lean_object* v___x_554_; uint8_t v_tag_555_; 
v_fst_553_ = lean_ctor_get(v___y_551_, 0);
lean_inc(v_fst_553_);
lean_dec(v___y_551_);
v___x_554_ = l_Lean_Doc_joinBlocks(v_fst_553_);
lean_dec(v_fst_553_);
v_tag_555_ = 0;
struct lean_results_1 _res = {v___x_554_, v_tag_555_};
return _res;
}
else
{
uint8_t v_tag_556_; 
v_tag_556_ = 1;
struct lean_results_1 _res = {v___y_551_, v_tag_556_};
return _res;
}
}
}
}
}
case 4:
{
lean_object* v_items_562_; size_t v_sz_563_; size_t v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
v_items_562_ = lean_ctor_get(v_x_511_, 0);
lean_inc_ref(v_items_562_);
lean_dec_ref_known(v_x_511_, 1);
v_sz_563_ = lean_array_size(v_items_562_);
v___x_564_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11(v_sz_563_, v___x_564_, v_items_562_, v_a_512_, v_a_513_, v_a_514_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v___x_567_; uint8_t v_tag_568_; 
v___x_567_ = l_Lean_Doc_joinBlocks(v___y_565_);
lean_dec(v___y_565_);
v_tag_568_ = 0;
struct lean_results_1 _res = {v___x_567_, v_tag_568_};
return _res;
}
else
{
uint8_t v_tag_569_; 
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_569_};
return _res;
}
}
case 5:
{
lean_object* v_items_570_; size_t v_sz_571_; size_t v___x_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
v_items_570_ = lean_ctor_get(v_x_511_, 0);
lean_inc_ref(v_items_570_);
lean_dec_ref_known(v_x_511_, 1);
v_sz_571_ = lean_array_size(v_items_570_);
v___x_572_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_571_, v___x_572_, v_items_570_, v_a_512_, v_a_513_, v_a_514_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v_tag_578_; 
v___x_575_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__0));
v___x_576_ = l_Lean_Doc_joinBlocks(v___y_573_);
lean_dec(v___y_573_);
v___x_577_ = l_Lean_Doc_prefixLines(v___x_575_, v___x_576_);
v_tag_578_ = 0;
struct lean_results_1 _res = {v___x_577_, v_tag_578_};
return _res;
}
else
{
uint8_t v_tag_579_; 
v_tag_579_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_579_};
return _res;
}
}
case 6:
{
lean_object* v_content_580_; size_t v_sz_581_; size_t v___x_582_; lean_object* v___y_583_; uint8_t v___y_584_; 
v_content_580_ = lean_ctor_get(v_x_511_, 0);
lean_inc_ref(v_content_580_);
lean_dec_ref_known(v_x_511_, 1);
v_sz_581_ = lean_array_size(v_content_580_);
v___x_582_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_581_, v___x_582_, v_content_580_, v_a_512_, v_a_513_, v_a_514_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_object* v___x_585_; uint8_t v_tag_586_; 
v___x_585_ = l_Lean_Doc_joinBlocks(v___y_583_);
lean_dec(v___y_583_);
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
else
{
uint8_t v_tag_587_; 
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_587_};
return _res;
}
}
case 7:
{
lean_object* v_container_588_; 
v_container_588_ = lean_ctor_get(v_x_511_, 0);
if (lean_obj_tag(v_container_588_) == 0)
{
lean_object* v_content_589_; lean_object* v_val_590_; lean_object* v___x_591_; lean_object* v___x_592_; size_t v_sz_593_; size_t v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v_fallback_597_; lean_object* v___x_598_; lean_object* v___y_599_; uint8_t v___y_600_; 
lean_inc_ref(v_container_588_);
v_content_589_ = lean_ctor_get(v_x_511_, 1);
lean_inc_ref_n(v_content_589_, 2);
lean_dec_ref_known(v_x_511_, 2);
v_val_590_ = lean_ctor_get(v_container_588_, 0);
lean_inc(v_val_590_);
lean_dec_ref_known(v_container_588_, 1);
v___x_591_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___closed__1));
v___x_592_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___boxed), 5, 0);
v_sz_593_ = lean_array_size(v_content_589_);
v___x_594_ = ((size_t)0ULL);
v___x_595_ = lean_box_usize(v_sz_593_);
v___x_596_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___boxed__const__1));
v_fallback_597_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___lam__0___boxed), 7, 3);
lean_closure_set(v_fallback_597_, 0, v___x_595_);
lean_closure_set(v_fallback_597_, 1, v___x_596_);
lean_closure_set(v_fallback_597_, 2, v_content_589_);
v___x_598_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_590_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v___x_598_, v_a_513_, v_a_514_);
v___y_599_ = _res.v0;
v___y_600_ = _res.v1;
}
lean_dec(v___x_598_);
if (v___y_600_ == 0)
{
if (!lean_is_scalar(v___y_599_))
{
lean_object* v_val_606_; lean_object* v___x_607_; 
v_val_606_ = lean_ctor_get(v___y_599_, 0);
lean_inc(v_val_606_);
lean_dec_ref_known(v___y_599_, 1);
v___x_607_ = lean_apply_4(v_val_606_, v___x_591_, v___x_592_, v_val_590_, v_content_589_);
return l_Lean_Doc_withRendererFallback(v_fallback_597_, v___x_607_, v_a_512_, v_a_513_, v_a_514_);
}
else
{
lean_object* v___y_601_; uint8_t v___y_602_; 
lean_dec_ref(v_fallback_597_);
lean_dec_ref(v___x_592_);
lean_dec(v_val_590_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_593_, v___x_594_, v_content_589_, v_a_512_, v_a_513_, v_a_514_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
lean_object* v___x_603_; uint8_t v_tag_604_; 
v___x_603_ = l_Lean_Doc_joinBlocks(v___y_601_);
lean_dec(v___y_601_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v___x_603_, v_tag_604_};
return _res;
}
else
{
uint8_t v_tag_605_; 
v_tag_605_ = 1;
struct lean_results_1 _res = {v___y_601_, v_tag_605_};
return _res;
}
}
}
else
{
uint8_t v_tag_610_; 
lean_dec_ref(v_fallback_597_);
lean_dec_ref(v___x_592_);
lean_dec(v_val_590_);
lean_dec_ref(v_content_589_);
v_tag_610_ = 1;
struct lean_results_1 _res = {v___y_599_, v_tag_610_};
return _res;
}
}
else
{
lean_object* v_content_611_; size_t v_sz_612_; size_t v___x_613_; lean_object* v___y_614_; uint8_t v___y_615_; 
v_content_611_ = lean_ctor_get(v_x_511_, 1);
lean_inc_ref(v_content_611_);
lean_dec_ref_known(v_x_511_, 2);
v_sz_612_ = lean_array_size(v_content_611_);
v___x_613_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_612_, v___x_613_, v_content_611_, v_a_512_, v_a_513_, v_a_514_);
v___y_614_ = _res.v0;
v___y_615_ = _res.v1;
}
if (v___y_615_ == 0)
{
lean_object* v___x_616_; uint8_t v_tag_617_; 
v___x_616_ = l_Lean_Doc_joinBlocks(v___y_614_);
lean_dec(v___y_614_);
v_tag_617_ = 0;
struct lean_results_1 _res = {v___x_616_, v_tag_617_};
return _res;
}
else
{
uint8_t v_tag_618_; 
v_tag_618_ = 1;
struct lean_results_1 _res = {v___y_614_, v_tag_618_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(size_t v_sz_619_, size_t v_i_620_, lean_object* v_bs_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
uint8_t v___x_626_; 
v___x_626_ = lean_usize_dec_lt(v_i_620_, v_sz_619_);
if (v___x_626_ == 0)
{
uint8_t v_tag_627_; 
v_tag_627_ = 0;
struct lean_results_1 _res = {v_bs_621_, v_tag_627_};
return _res;
}
else
{
lean_object* v_v_628_; lean_object* v___x_629_; lean_object* v_bs_x27_630_; lean_object* v___y_631_; uint8_t v___y_632_; 
v_v_628_ = lean_array_uget(v_bs_621_, v_i_620_);
v___x_629_ = lean_unsigned_to_nat(0u);
v_bs_x27_630_ = lean_array_uset(v_bs_621_, v_i_620_, v___x_629_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2(v_v_628_, v___y_622_, v___y_623_, v___y_624_);
v___y_631_ = _res.v0;
v___y_632_ = _res.v1;
}
if (v___y_632_ == 0)
{
size_t v___x_633_; size_t v___x_634_; lean_object* v___x_635_; 
v___x_633_ = ((size_t)1ULL);
v___x_634_ = lean_usize_add(v_i_620_, v___x_633_);
v___x_635_ = lean_array_uset(v_bs_x27_630_, v_i_620_, v___y_631_);
v_i_620_ = v___x_634_;
v_bs_621_ = v___x_635_;
goto _start;
}
else
{
uint8_t v_tag_638_; 
lean_dec_ref(v_bs_x27_630_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_631_, v_tag_638_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2___lam__0(size_t v_sz_639_, size_t v___x_640_, lean_object* v_content_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
lean_object* v___y_646_; uint8_t v___y_647_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_639_, v___x_640_, v_content_641_, v___y_642_, v___y_643_, v___y_644_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
if (v___y_647_ == 0)
{
lean_object* v___x_648_; uint8_t v_tag_649_; 
v___x_648_ = l_Lean_Doc_joinBlocks(v___y_646_);
lean_dec(v___y_646_);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_648_, v_tag_649_};
return _res;
}
else
{
uint8_t v_tag_650_; 
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_646_, v_tag_650_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7___boxed(lean_object* v_sz_651_, lean_object* v_i_652_, lean_object* v_bs_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
size_t v_sz_boxed_658_; size_t v_i_boxed_659_; lean_object* v_res_660_; 
v_sz_boxed_658_ = lean_unbox_usize(v_sz_651_);
lean_dec(v_sz_651_);
v_i_boxed_659_ = lean_unbox_usize(v_i_652_);
lean_dec(v_i_652_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__7(v_sz_boxed_658_, v_i_boxed_659_, v_bs_653_, v___y_654_, v___y_655_, v___y_656_);
v_res_660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_660_, 0, _res.v0);
}
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
lean_dec(v___y_654_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8___boxed(lean_object* v_sz_661_, lean_object* v_i_662_, lean_object* v_bs_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
size_t v_sz_boxed_668_; size_t v_i_boxed_669_; lean_object* v_res_670_; 
v_sz_boxed_668_ = lean_unbox_usize(v_sz_661_);
lean_dec(v_sz_661_);
v_i_boxed_669_ = lean_unbox_usize(v_i_662_);
lean_dec(v_i_662_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__8(v_sz_boxed_668_, v_i_boxed_669_, v_bs_663_, v___y_664_, v___y_665_, v___y_666_);
v_res_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_670_, 0, _res.v0);
}
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10___boxed(lean_object* v_as_671_, lean_object* v_sz_672_, lean_object* v_i_673_, lean_object* v_b_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
size_t v_sz_boxed_679_; size_t v_i_boxed_680_; lean_object* v_res_681_; 
v_sz_boxed_679_ = lean_unbox_usize(v_sz_672_);
lean_dec(v_sz_672_);
v_i_boxed_680_ = lean_unbox_usize(v_i_673_);
lean_dec(v_i_673_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__10(v_as_671_, v_sz_boxed_679_, v_i_boxed_680_, v_b_674_, v___y_675_, v___y_676_, v___y_677_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v_as_671_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___boxed(lean_object* v_sz_682_, lean_object* v_i_683_, lean_object* v_bs_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
size_t v_sz_boxed_689_; size_t v_i_boxed_690_; lean_object* v_res_691_; 
v_sz_boxed_689_ = lean_unbox_usize(v_sz_682_);
lean_dec(v_sz_682_);
v_i_boxed_690_ = lean_unbox_usize(v_i_683_);
lean_dec(v_i_683_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11(v_sz_boxed_689_, v_i_boxed_690_, v_bs_684_, v___y_685_, v___y_686_, v___y_687_);
v_res_691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_691_, 0, _res.v0);
}
lean_dec(v___y_687_);
lean_dec_ref(v___y_686_);
lean_dec(v___y_685_);
return v_res_691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3(size_t v_sz_692_, size_t v_i_693_, lean_object* v_bs_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
uint8_t v___x_699_; 
v___x_699_ = lean_usize_dec_lt(v_i_693_, v_sz_692_);
if (v___x_699_ == 0)
{
uint8_t v_tag_700_; 
v_tag_700_ = 0;
struct lean_results_1 _res = {v_bs_694_, v_tag_700_};
return _res;
}
else
{
lean_object* v_v_701_; lean_object* v___x_702_; lean_object* v_bs_x27_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v_v_701_ = lean_array_uget(v_bs_694_, v_i_693_);
v___x_702_ = lean_unsigned_to_nat(0u);
v_bs_x27_703_ = lean_array_uset(v_bs_694_, v_i_693_, v___x_702_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2(v_v_701_, v___y_695_, v___y_696_, v___y_697_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
size_t v___x_706_; size_t v___x_707_; lean_object* v___x_708_; 
v___x_706_ = ((size_t)1ULL);
v___x_707_ = lean_usize_add(v_i_693_, v___x_706_);
v___x_708_ = lean_array_uset(v_bs_x27_703_, v_i_693_, v___y_704_);
v_i_693_ = v___x_707_;
v_bs_694_ = v___x_708_;
goto _start;
}
else
{
uint8_t v_tag_711_; 
lean_dec_ref(v_bs_x27_703_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_711_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3___boxed(lean_object* v_sz_712_, lean_object* v_i_713_, lean_object* v_bs_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
size_t v_sz_boxed_719_; size_t v_i_boxed_720_; lean_object* v_res_721_; 
v_sz_boxed_719_ = lean_unbox_usize(v_sz_712_);
lean_dec(v_sz_712_);
v_i_boxed_720_ = lean_unbox_usize(v_i_713_);
lean_dec(v_i_713_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3(v_sz_boxed_719_, v_i_boxed_720_, v_bs_714_, v___y_715_, v___y_716_, v___y_717_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__4(lean_object* v_x_722_, lean_object* v_x_723_){
_start:
{
lean_object* v_zero_724_; uint8_t v_isZero_725_; 
v_zero_724_ = lean_unsigned_to_nat(0u);
v_isZero_725_ = lean_nat_dec_eq(v_x_722_, v_zero_724_);
if (v_isZero_725_ == 1)
{
lean_dec(v_x_722_);
return v_x_723_;
}
else
{
uint32_t v___x_726_; lean_object* v_one_727_; lean_object* v_n_728_; lean_object* v___x_729_; 
v___x_726_ = 35;
v_one_727_ = lean_unsigned_to_nat(1u);
v_n_728_ = lean_nat_sub(v_x_722_, v_one_727_);
lean_dec(v_x_722_);
v___x_729_ = lean_string_push(v_x_723_, v___x_726_);
v_x_722_ = v_n_728_;
v_x_723_ = v___x_729_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__3(size_t v_sz_731_, size_t v_i_732_, lean_object* v_bs_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
uint8_t v___x_738_; 
v___x_738_ = lean_usize_dec_lt(v_i_732_, v_sz_731_);
if (v___x_738_ == 0)
{
uint8_t v_tag_739_; 
v_tag_739_ = 0;
struct lean_results_1 _res = {v_bs_733_, v_tag_739_};
return _res;
}
else
{
lean_object* v_v_740_; lean_object* v___x_741_; lean_object* v_bs_x27_742_; lean_object* v___x_743_; lean_object* v___y_744_; uint8_t v___y_745_; 
v_v_740_ = lean_array_uget(v_bs_733_, v_i_732_);
v___x_741_ = lean_unsigned_to_nat(0u);
v_bs_x27_742_ = lean_array_uset(v_bs_733_, v_i_732_, v___x_741_);
v___x_743_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__2_spec__11___closed__0));
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2(v___x_743_, v_v_740_, v___y_734_, v___y_735_, v___y_736_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
size_t v___x_746_; size_t v___x_747_; lean_object* v___x_748_; 
v___x_746_ = ((size_t)1ULL);
v___x_747_ = lean_usize_add(v_i_732_, v___x_746_);
v___x_748_ = lean_array_uset(v_bs_x27_742_, v_i_732_, v___y_744_);
v_i_732_ = v___x_747_;
v_bs_733_ = v___x_748_;
goto _start;
}
else
{
uint8_t v_tag_751_; 
lean_dec_ref(v_bs_x27_742_);
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_751_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__3___boxed(lean_object* v_sz_752_, lean_object* v_i_753_, lean_object* v_bs_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_){
_start:
{
size_t v_sz_boxed_759_; size_t v_i_boxed_760_; lean_object* v_res_761_; 
v_sz_boxed_759_ = lean_unbox_usize(v_sz_752_);
lean_dec(v_sz_752_);
v_i_boxed_760_ = lean_unbox_usize(v_i_753_);
lean_dec(v_i_753_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__3(v_sz_boxed_759_, v_i_boxed_760_, v_bs_754_, v___y_755_, v___y_756_, v___y_757_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
return v_res_761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg(lean_object* v_level_763_, lean_object* v_part_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
lean_object* v_title_769_; lean_object* v_content_770_; lean_object* v_subParts_771_; size_t v_sz_772_; size_t v___x_773_; lean_object* v___y_774_; uint8_t v___y_775_; 
v_title_769_ = lean_ctor_get(v_part_764_, 0);
lean_inc_ref(v_title_769_);
v_content_770_ = lean_ctor_get(v_part_764_, 3);
lean_inc_ref(v_content_770_);
v_subParts_771_ = lean_ctor_get(v_part_764_, 4);
lean_inc_ref(v_subParts_771_);
lean_dec_ref(v_part_764_);
v_sz_772_ = lean_array_size(v_title_769_);
v___x_773_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__3(v_sz_772_, v___x_773_, v_title_769_, v_a_765_, v_a_766_, v_a_767_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
if (v___y_775_ == 0)
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; size_t v_sz_787_; lean_object* v___y_788_; uint8_t v___y_789_; 
v___x_776_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7));
v___x_777_ = lean_unsigned_to_nat(1u);
v___x_778_ = lean_nat_add(v_level_763_, v___x_777_);
lean_inc(v___x_778_);
v___x_779_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__4(v___x_778_, v___x_776_);
v___x_780_ = ((lean_object*)(l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg___closed__0));
v___x_781_ = lean_string_append(v___x_779_, v___x_780_);
v___x_782_ = lean_mk_empty_array_with_capacity(v___x_777_);
lean_inc_ref_n(v___x_782_, 2);
v___x_783_ = lean_array_push(v___x_782_, v___x_781_);
v___x_784_ = lean_array_push(v___x_782_, v___x_783_);
v___x_785_ = l_Array_append___redArg(v___x_784_, v___y_774_);
lean_dec(v___y_774_);
v___x_786_ = l_Lean_Doc_joinInlines(v___x_785_);
lean_dec_ref(v___x_785_);
v_sz_787_ = lean_array_size(v_content_770_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3(v_sz_787_, v___x_773_, v_content_770_, v_a_765_, v_a_766_, v_a_767_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
size_t v_sz_790_; lean_object* v___y_791_; uint8_t v___y_792_; 
v_sz_790_ = lean_array_size(v_subParts_771_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg(v___x_778_, v_sz_790_, v___x_773_, v_subParts_771_, v_a_765_, v_a_766_, v_a_767_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
lean_dec(v___x_778_);
if (v___y_792_ == 0)
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v_tag_797_; 
v___x_793_ = lean_array_push(v___x_782_, v___x_786_);
v___x_794_ = l_Array_append___redArg(v___x_793_, v___y_788_);
lean_dec(v___y_788_);
v___x_795_ = l_Array_append___redArg(v___x_794_, v___y_791_);
lean_dec(v___y_791_);
v___x_796_ = l_Lean_Doc_joinBlocks(v___x_795_);
lean_dec_ref(v___x_795_);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
else
{
uint8_t v_tag_798_; 
lean_dec(v___y_788_);
lean_dec_ref(v___x_786_);
lean_dec_ref(v___x_782_);
v_tag_798_ = 1;
struct lean_results_1 _res = {v___y_791_, v_tag_798_};
return _res;
}
}
else
{
uint8_t v_tag_799_; 
lean_dec_ref(v___x_786_);
lean_dec_ref(v___x_782_);
lean_dec(v___x_778_);
lean_dec_ref(v_subParts_771_);
v_tag_799_ = 1;
struct lean_results_1 _res = {v___y_788_, v_tag_799_};
return _res;
}
}
else
{
uint8_t v_tag_800_; 
lean_dec_ref(v_subParts_771_);
lean_dec_ref(v_content_770_);
v_tag_800_ = 1;
struct lean_results_1 _res = {v___y_774_, v_tag_800_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg(lean_object* v___x_801_, size_t v_sz_802_, size_t v_i_803_, lean_object* v_bs_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
uint8_t v___x_809_; 
v___x_809_ = lean_usize_dec_lt(v_i_803_, v_sz_802_);
if (v___x_809_ == 0)
{
uint8_t v_tag_810_; 
v_tag_810_ = 0;
struct lean_results_1 _res = {v_bs_804_, v_tag_810_};
return _res;
}
else
{
lean_object* v_v_811_; lean_object* v___x_812_; lean_object* v_bs_x27_813_; lean_object* v___y_814_; uint8_t v___y_815_; 
v_v_811_ = lean_array_uget(v_bs_804_, v_i_803_);
v___x_812_ = lean_unsigned_to_nat(0u);
v_bs_x27_813_ = lean_array_uset(v_bs_804_, v_i_803_, v___x_812_);
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg(v___x_801_, v_v_811_, v___y_805_, v___y_806_, v___y_807_);
v___y_814_ = _res.v0;
v___y_815_ = _res.v1;
}
if (v___y_815_ == 0)
{
size_t v___x_816_; size_t v___x_817_; lean_object* v___x_818_; 
v___x_816_ = ((size_t)1ULL);
v___x_817_ = lean_usize_add(v_i_803_, v___x_816_);
v___x_818_ = lean_array_uset(v_bs_x27_813_, v_i_803_, v___y_814_);
v_i_803_ = v___x_817_;
v_bs_804_ = v___x_818_;
goto _start;
}
else
{
uint8_t v_tag_821_; 
lean_dec_ref(v_bs_x27_813_);
v_tag_821_ = 1;
struct lean_results_1 _res = {v___y_814_, v_tag_821_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg___boxed(lean_object* v___x_822_, lean_object* v_sz_823_, lean_object* v_i_824_, lean_object* v_bs_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
size_t v_sz_boxed_830_; size_t v_i_boxed_831_; lean_object* v_res_832_; 
v_sz_boxed_830_ = lean_unbox_usize(v_sz_823_);
lean_dec(v_sz_823_);
v_i_boxed_831_ = lean_unbox_usize(v_i_824_);
lean_dec(v_i_824_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg(v___x_822_, v_sz_boxed_830_, v_i_boxed_831_, v_bs_825_, v___y_826_, v___y_827_, v___y_828_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec(v___x_822_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg___boxed(lean_object* v_level_833_, lean_object* v_part_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
lean_object* v_res_839_; 
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg(v_level_833_, v_part_834_, v_a_835_, v_a_836_, v_a_837_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v_a_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_a_835_);
lean_dec(v_level_833_);
return v_res_839_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__4(size_t v_sz_840_, size_t v_i_841_, lean_object* v_bs_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
uint8_t v___x_847_; 
v___x_847_ = lean_usize_dec_lt(v_i_841_, v_sz_840_);
if (v___x_847_ == 0)
{
uint8_t v_tag_848_; 
v_tag_848_ = 0;
struct lean_results_1 _res = {v_bs_842_, v_tag_848_};
return _res;
}
else
{
lean_object* v_v_849_; lean_object* v___x_850_; lean_object* v_bs_x27_851_; lean_object* v___y_852_; uint8_t v___y_853_; 
v_v_849_ = lean_array_uget(v_bs_842_, v_i_841_);
v___x_850_ = lean_unsigned_to_nat(0u);
v_bs_x27_851_ = lean_array_uset(v_bs_842_, v_i_841_, v___x_850_);
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg(v___x_850_, v_v_849_, v___y_843_, v___y_844_, v___y_845_);
v___y_852_ = _res.v0;
v___y_853_ = _res.v1;
}
if (v___y_853_ == 0)
{
size_t v___x_854_; size_t v___x_855_; lean_object* v___x_856_; 
v___x_854_ = ((size_t)1ULL);
v___x_855_ = lean_usize_add(v_i_841_, v___x_854_);
v___x_856_ = lean_array_uset(v_bs_x27_851_, v_i_841_, v___y_852_);
v_i_841_ = v___x_855_;
v_bs_842_ = v___x_856_;
goto _start;
}
else
{
uint8_t v_tag_859_; 
lean_dec_ref(v_bs_x27_851_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_852_, v_tag_859_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__4___boxed(lean_object* v_sz_860_, lean_object* v_i_861_, lean_object* v_bs_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
size_t v_sz_boxed_867_; size_t v_i_boxed_868_; lean_object* v_res_869_; 
v_sz_boxed_867_ = lean_unbox_usize(v_sz_860_);
lean_dec(v_sz_860_);
v_i_boxed_868_ = lean_unbox_usize(v_i_861_);
lean_dec(v_i_861_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__4(v_sz_boxed_867_, v_i_boxed_868_, v_bs_862_, v___y_863_, v___y_864_, v___y_865_);
v_res_869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_869_, 0, _res.v0);
}
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
return v_res_869_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___lam__0(lean_object* v_fst_870_, lean_object* v_snd_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_){
_start:
{
size_t v_sz_876_; size_t v___x_877_; lean_object* v___y_878_; uint8_t v___y_879_; 
v_sz_876_ = lean_array_size(v_fst_870_);
v___x_877_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__3(v_sz_876_, v___x_877_, v_fst_870_, v___y_872_, v___y_873_, v___y_874_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
size_t v_sz_880_; lean_object* v___y_881_; uint8_t v___y_882_; 
v_sz_880_ = lean_array_size(v_snd_871_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__4(v_sz_880_, v___x_877_, v_snd_871_, v___y_872_, v___y_873_, v___y_874_);
v___y_881_ = _res.v0;
v___y_882_ = _res.v1;
}
if (v___y_882_ == 0)
{
lean_object* v___x_883_; lean_object* v___x_884_; uint8_t v_tag_885_; 
v___x_883_ = l_Array_append___redArg(v___y_878_, v___y_881_);
lean_dec(v___y_881_);
v___x_884_ = l_Lean_Doc_joinBlocks(v___x_883_);
lean_dec_ref(v___x_883_);
v_tag_885_ = 0;
struct lean_results_1 _res = {v___x_884_, v_tag_885_};
return _res;
}
else
{
uint8_t v_tag_886_; 
lean_dec(v___y_878_);
v_tag_886_ = 1;
struct lean_results_1 _res = {v___y_881_, v_tag_886_};
return _res;
}
}
else
{
uint8_t v_tag_887_; 
lean_dec_ref(v_snd_871_);
v_tag_887_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_887_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___lam__0___boxed(lean_object* v_fst_888_, lean_object* v_snd_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
lean_object* v_res_894_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___lam__0(v_fst_888_, v_snd_889_, v___y_890_, v___y_891_, v___y_892_);
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec(v___y_890_);
return v_res_894_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_895_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_896_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0);
v___x_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
return v___x_897_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_898_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1);
v___x_899_ = lean_unsigned_to_nat(0u);
v___x_900_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
lean_ctor_set(v___x_900_, 2, v___x_899_);
lean_ctor_set(v___x_900_, 3, v___x_899_);
lean_ctor_set(v___x_900_, 4, v___x_898_);
lean_ctor_set(v___x_900_, 5, v___x_898_);
lean_ctor_set(v___x_900_, 6, v___x_898_);
lean_ctor_set(v___x_900_, 7, v___x_898_);
lean_ctor_set(v___x_900_, 8, v___x_898_);
lean_ctor_set(v___x_900_, 9, v___x_898_);
lean_ctor_set(v___x_900_, 10, v___x_898_);
return v___x_900_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_901_ = lean_unsigned_to_nat(32u);
v___x_902_ = lean_mk_empty_array_with_capacity(v___x_901_);
v___x_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4(void){
_start:
{
size_t v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_904_ = ((size_t)5ULL);
v___x_905_ = lean_unsigned_to_nat(0u);
v___x_906_ = lean_unsigned_to_nat(32u);
v___x_907_ = lean_mk_empty_array_with_capacity(v___x_906_);
v___x_908_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__3);
v___x_909_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_909_, 0, v___x_908_);
lean_ctor_set(v___x_909_, 1, v___x_907_);
lean_ctor_set(v___x_909_, 2, v___x_905_);
lean_ctor_set(v___x_909_, 3, v___x_905_);
lean_ctor_set_usize(v___x_909_, 4, v___x_904_);
return v___x_909_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_910_ = lean_box(1);
v___x_911_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4);
v___x_912_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__1);
v___x_913_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
lean_ctor_set(v___x_913_, 1, v___x_911_);
lean_ctor_set(v___x_913_, 2, v___x_910_);
return v___x_913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg(lean_object* v_msgData_914_, lean_object* v___y_915_){
_start:
{
lean_object* v___x_917_; lean_object* v_env_918_; uint8_t v___x_919_; lean_object* v_env_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v_scopes_923_; lean_object* v___x_924_; lean_object* v_opts_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; uint8_t v_tag_930_; 
v___x_917_ = lean_st_ref_get(v___y_915_);
v_env_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc_ref(v_env_918_);
lean_dec(v___x_917_);
v___x_919_ = 0;
v_env_920_ = l_Lean_Environment_setRecordingDeps(v_env_918_, v___x_919_);
v___x_921_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_922_ = lean_st_ref_get(v___y_915_);
v_scopes_923_ = lean_ctor_get(v___x_922_, 2);
lean_inc(v_scopes_923_);
lean_dec(v___x_922_);
v___x_924_ = l_List_head_x21___redArg(v___x_921_, v_scopes_923_);
lean_dec(v_scopes_923_);
v_opts_925_ = lean_ctor_get(v___x_924_, 1);
lean_inc_ref(v_opts_925_);
lean_dec(v___x_924_);
v___x_926_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__2);
v___x_927_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__5);
v___x_928_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_928_, 0, v_env_920_);
lean_ctor_set(v___x_928_, 1, v___x_926_);
lean_ctor_set(v___x_928_, 2, v___x_927_);
lean_ctor_set(v___x_928_, 3, v_opts_925_);
v___x_929_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
lean_ctor_set(v___x_929_, 1, v_msgData_914_);
v_tag_930_ = 0;
struct lean_results_1 _res = {v___x_929_, v_tag_930_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___boxed(lean_object* v_msgData_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg(v_msgData_931_, v___y_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
lean_dec(v___y_932_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18(lean_object* v_x_942_, lean_object* v_x_943_){
_start:
{
if (!lean_is_scalar(v_x_943_))
{
lean_object* v_head_944_; lean_object* v_tail_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_967_; 
v_head_944_ = lean_ctor_get(v_x_943_, 0);
v_tail_945_ = lean_ctor_get(v_x_943_, 1);
v_isSharedCheck_967_ = !lean_is_exclusive(v_x_943_);
if (v_isSharedCheck_967_ == 0)
{
v___x_947_ = v_x_943_;
v_isShared_948_ = v_isSharedCheck_967_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_tail_945_);
lean_inc(v_head_944_);
lean_dec(v_x_943_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_967_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v_before_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_965_; 
v_before_949_ = lean_ctor_get(v_head_944_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v_head_944_);
if (v_isSharedCheck_965_ == 0)
{
lean_object* v_unused_966_; 
v_unused_966_ = lean_ctor_get(v_head_944_, 1);
lean_dec(v_unused_966_);
v___x_951_ = v_head_944_;
v_isShared_952_ = v_isSharedCheck_965_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_before_949_);
lean_dec(v_head_944_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_965_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_953_; lean_object* v___x_955_; 
v___x_953_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0));
if (v_isShared_952_ == 0)
{
lean_ctor_set_tag(v___x_951_, 8);
lean_ctor_set(v___x_951_, 1, v___x_953_);
lean_ctor_set(v___x_951_, 0, v_x_942_);
v___x_955_ = v___x_951_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_x_942_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v___x_953_);
v___x_955_ = v_reuseFailAlloc_964_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_956_; lean_object* v___x_958_; 
v___x_956_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__3));
if (v_isShared_948_ == 0)
{
lean_ctor_set_tag(v___x_947_, 8);
lean_ctor_set(v___x_947_, 1, v___x_956_);
lean_ctor_set(v___x_947_, 0, v___x_955_);
v___x_958_ = v___x_947_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v___x_955_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v___x_956_);
v___x_958_ = v_reuseFailAlloc_963_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = l_Lean_MessageData_ofSyntax(v_before_949_);
v___x_960_ = l_Lean_indentD(v___x_959_);
v___x_961_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_958_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
v_x_942_ = v___x_961_;
v_x_943_ = v_tail_945_;
goto _start;
}
}
}
}
}
else
{
return v_x_942_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17(lean_object* v_opts_968_, lean_object* v_opt_969_){
_start:
{
lean_object* v_name_970_; lean_object* v_defValue_971_; lean_object* v_map_972_; lean_object* v___x_973_; 
v_name_970_ = lean_ctor_get(v_opt_969_, 0);
v_defValue_971_ = lean_ctor_get(v_opt_969_, 1);
v_map_972_ = lean_ctor_get(v_opts_968_, 0);
v___x_973_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_972_, v_name_970_);
if (!lean_is_scalar(v___x_973_))
{
lean_object* v_val_975_; 
v_val_975_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v___x_973_, 1);
if (lean_obj_tag(v_val_975_) == 1)
{
uint8_t v_v_976_; 
v_v_976_ = lean_ctor_get_uint8(v_val_975_, 0);
lean_dec_ref_known(v_val_975_, 0);
return v_v_976_;
}
else
{
uint8_t v___x_977_; 
lean_dec(v_val_975_);
v___x_977_ = lean_unbox(v_defValue_971_);
return v___x_977_;
}
}
else
{
uint8_t v___x_974_; 
v___x_974_ = lean_unbox(v_defValue_971_);
return v___x_974_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17___boxed(lean_object* v_opts_978_, lean_object* v_opt_979_){
_start:
{
uint8_t v_res_980_; lean_object* v_r_981_; 
v_res_980_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17(v_opts_978_, v_opt_979_);
lean_dec_ref(v_opt_979_);
lean_dec_ref(v_opts_978_);
v_r_981_ = lean_box(v_res_980_);
return v_r_981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg(lean_object* v_msgData_987_, lean_object* v_macroStack_988_, lean_object* v___y_989_){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v_scopes_993_; lean_object* v___x_994_; lean_object* v_opts_995_; lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_991_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_992_ = lean_st_ref_get(v___y_989_);
v_scopes_993_ = lean_ctor_get(v___x_992_, 2);
lean_inc(v_scopes_993_);
lean_dec(v___x_992_);
v___x_994_ = l_List_head_x21___redArg(v___x_991_, v_scopes_993_);
lean_dec(v_scopes_993_);
v_opts_995_ = lean_ctor_get(v___x_994_, 1);
lean_inc_ref(v_opts_995_);
lean_dec(v___x_994_);
v___x_996_ = l_Lean_Elab_pp_macroStack;
v___x_997_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17(v_opts_995_, v___x_996_);
lean_dec_ref(v_opts_995_);
if (v___x_997_ == 0)
{
uint8_t v_tag_998_; 
lean_dec(v_macroStack_988_);
v_tag_998_ = 0;
struct lean_results_1 _res = {v_msgData_987_, v_tag_998_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_988_))
{
lean_object* v_head_1000_; lean_object* v_after_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1016_; 
v_head_1000_ = lean_ctor_get(v_macroStack_988_, 0);
lean_inc(v_head_1000_);
v_after_1001_ = lean_ctor_get(v_head_1000_, 1);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_head_1000_);
if (v_isSharedCheck_1016_ == 0)
{
lean_object* v_unused_1017_; 
v_unused_1017_ = lean_ctor_get(v_head_1000_, 0);
lean_dec(v_unused_1017_);
v___x_1003_ = v_head_1000_;
v_isShared_1004_ = v_isSharedCheck_1016_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_after_1001_);
lean_dec(v_head_1000_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1016_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v___x_1005_; lean_object* v___x_1007_; 
v___x_1005_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0));
if (v_isShared_1004_ == 0)
{
lean_ctor_set_tag(v___x_1003_, 8);
lean_ctor_set(v___x_1003_, 1, v___x_1005_);
lean_ctor_set(v___x_1003_, 0, v_msgData_987_);
v___x_1007_ = v___x_1003_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_msgData_987_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v_msgData_1012_; lean_object* v___x_1013_; uint8_t v_tag_1014_; 
v___x_1008_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___closed__2));
v___x_1009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1007_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = l_Lean_MessageData_ofSyntax(v_after_1001_);
v___x_1011_ = l_Lean_indentD(v___x_1010_);
v_msgData_1012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1012_, 0, v___x_1009_);
lean_ctor_set(v_msgData_1012_, 1, v___x_1011_);
v___x_1013_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18(v_msgData_1012_, v_macroStack_988_);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
}
}
else
{
uint8_t v_tag_999_; 
v_tag_999_ = 0;
struct lean_results_1 _res = {v_msgData_987_, v_tag_999_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object* v_msgData_1018_, lean_object* v_macroStack_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg(v_msgData_1018_, v_macroStack_1019_, v___y_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v___y_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v___y_1027_; uint8_t v___y_1028_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1024_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
lean_object* v_macroStack_1029_; lean_object* v___x_1030_; lean_object* v___y_1031_; uint8_t v___y_1032_; lean_object* v___y_1033_; uint8_t v___y_1034_; lean_object* v___x_1035_; uint8_t v_tag_1036_; 
v_macroStack_1029_ = lean_ctor_get(v___y_1024_, 4);
v___x_1030_ = l_Lean_Elab_getBetterRef(v___y_1027_, v_macroStack_1029_);
lean_dec(v___y_1027_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg(v_msg_1023_, v___y_1025_);
v___y_1031_ = _res.v0;
v___y_1032_ = _res.v1;
}
lean_inc(v_macroStack_1029_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg(v___y_1031_, v_macroStack_1029_, v___y_1025_);
v___y_1033_ = _res.v0;
v___y_1034_ = _res.v1;
}
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1030_);
lean_ctor_set(v___x_1035_, 1, v___y_1033_);
v_tag_1036_ = 1;
struct lean_results_1 _res = {v___x_1035_, v_tag_1036_};
return _res;
}
else
{
uint8_t v_tag_1037_; 
lean_dec_ref(v_msg_1023_);
v_tag_1037_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1037_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v_msg_1038_, v___y_1039_, v___y_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
return v_res_1042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(lean_object* v_ref_1043_, lean_object* v_msg_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___y_1048_; uint8_t v___y_1049_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1045_);
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
if (v___y_1049_ == 0)
{
lean_object* v_fileName_1050_; lean_object* v_fileMap_1051_; lean_object* v_currRecDepth_1052_; lean_object* v_cmdPos_1053_; lean_object* v_macroStack_1054_; lean_object* v_quotContext_x3f_1055_; lean_object* v_currMacroScope_1056_; lean_object* v_snap_x3f_1057_; lean_object* v_cancelTk_x3f_1058_; uint8_t v_suppressElabErrors_1059_; uint8_t v_checkDeprecated_1060_; lean_object* v_ref_1061_; lean_object* v___x_1062_; lean_object* v___y_1063_; uint8_t v___y_1064_; 
v_fileName_1050_ = lean_ctor_get(v___y_1045_, 0);
v_fileMap_1051_ = lean_ctor_get(v___y_1045_, 1);
v_currRecDepth_1052_ = lean_ctor_get(v___y_1045_, 2);
v_cmdPos_1053_ = lean_ctor_get(v___y_1045_, 3);
v_macroStack_1054_ = lean_ctor_get(v___y_1045_, 4);
v_quotContext_x3f_1055_ = lean_ctor_get(v___y_1045_, 5);
v_currMacroScope_1056_ = lean_ctor_get(v___y_1045_, 6);
v_snap_x3f_1057_ = lean_ctor_get(v___y_1045_, 8);
v_cancelTk_x3f_1058_ = lean_ctor_get(v___y_1045_, 9);
v_suppressElabErrors_1059_ = lean_ctor_get_uint8(v___y_1045_, sizeof(void*)*10);
v_checkDeprecated_1060_ = lean_ctor_get_uint8(v___y_1045_, sizeof(void*)*10 + 1);
v_ref_1061_ = l_Lean_replaceRef(v_ref_1043_, v___y_1048_);
lean_dec(v___y_1048_);
lean_inc(v_cancelTk_x3f_1058_);
lean_inc(v_snap_x3f_1057_);
lean_inc(v_currMacroScope_1056_);
lean_inc(v_quotContext_x3f_1055_);
lean_inc(v_macroStack_1054_);
lean_inc(v_cmdPos_1053_);
lean_inc(v_currRecDepth_1052_);
lean_inc_ref(v_fileMap_1051_);
lean_inc_ref(v_fileName_1050_);
v___x_1062_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1062_, 0, v_fileName_1050_);
lean_ctor_set(v___x_1062_, 1, v_fileMap_1051_);
lean_ctor_set(v___x_1062_, 2, v_currRecDepth_1052_);
lean_ctor_set(v___x_1062_, 3, v_cmdPos_1053_);
lean_ctor_set(v___x_1062_, 4, v_macroStack_1054_);
lean_ctor_set(v___x_1062_, 5, v_quotContext_x3f_1055_);
lean_ctor_set(v___x_1062_, 6, v_currMacroScope_1056_);
lean_ctor_set(v___x_1062_, 7, v_ref_1061_);
lean_ctor_set(v___x_1062_, 8, v_snap_x3f_1057_);
lean_ctor_set(v___x_1062_, 9, v_cancelTk_x3f_1058_);
lean_ctor_set_uint8(v___x_1062_, sizeof(void*)*10, v_suppressElabErrors_1059_);
lean_ctor_set_uint8(v___x_1062_, sizeof(void*)*10 + 1, v_checkDeprecated_1060_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v_msg_1044_, v___x_1062_, v___y_1046_);
v___y_1063_ = _res.v0;
v___y_1064_ = _res.v1;
}
lean_dec_ref_known(v___x_1062_, 10);
struct lean_results_1 _res = {v___y_1063_, v___y_1064_};
return _res;
}
else
{
uint8_t v_tag_1065_; 
lean_dec_ref(v_msg_1044_);
v_tag_1065_ = 1;
struct lean_results_1 _res = {v___y_1048_, v_tag_1065_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg___boxed(lean_object* v_ref_1066_, lean_object* v_msg_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(v_ref_1066_, v_msg_1067_, v___y_1068_, v___y_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v_ref_1066_);
return v_res_1071_;
}
}
static lean_object* _init_l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = ((lean_object*)(l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__0));
v___x_1074_ = l_Lean_stringToMessageData(v___x_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0(lean_object* v_stx_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = lean_unsigned_to_nat(1u);
v___x_1091_ = l_Lean_Syntax_getArg(v_stx_1079_, v___x_1090_);
if (lean_obj_tag(v___x_1091_) == 1)
{
lean_object* v_kind_1092_; 
v_kind_1092_ = lean_ctor_get(v___x_1091_, 1);
lean_inc(v_kind_1092_);
if (lean_obj_tag(v_kind_1092_) == 1)
{
lean_object* v_pre_1093_; 
v_pre_1093_ = lean_ctor_get(v_kind_1092_, 0);
lean_inc(v_pre_1093_);
if (lean_obj_tag(v_pre_1093_) == 1)
{
lean_object* v_pre_1094_; 
v_pre_1094_ = lean_ctor_get(v_pre_1093_, 0);
lean_inc(v_pre_1094_);
if (lean_obj_tag(v_pre_1094_) == 1)
{
lean_object* v_pre_1095_; 
v_pre_1095_ = lean_ctor_get(v_pre_1094_, 0);
lean_inc(v_pre_1095_);
if (lean_obj_tag(v_pre_1095_) == 1)
{
lean_object* v_pre_1096_; 
v_pre_1096_ = lean_ctor_get(v_pre_1095_, 0);
if (lean_obj_tag(v_pre_1096_) == 0)
{
lean_object* v_args_1097_; lean_object* v_str_1098_; lean_object* v_str_1099_; lean_object* v_str_1100_; lean_object* v_str_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_args_1097_ = lean_ctor_get(v___x_1091_, 2);
lean_inc_ref(v_args_1097_);
lean_dec_ref_known(v___x_1091_, 3);
v_str_1098_ = lean_ctor_get(v_kind_1092_, 1);
lean_inc_ref(v_str_1098_);
lean_dec_ref_known(v_kind_1092_, 2);
v_str_1099_ = lean_ctor_get(v_pre_1093_, 1);
lean_inc_ref(v_str_1099_);
lean_dec_ref_known(v_pre_1093_, 2);
v_str_1100_ = lean_ctor_get(v_pre_1094_, 1);
lean_inc_ref(v_str_1100_);
lean_dec_ref_known(v_pre_1094_, 2);
v_str_1101_ = lean_ctor_get(v_pre_1095_, 1);
lean_inc_ref(v_str_1101_);
lean_dec_ref_known(v_pre_1095_, 2);
v___x_1102_ = ((lean_object*)(l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__2));
v___x_1103_ = lean_string_dec_eq(v_str_1101_, v___x_1102_);
lean_dec_ref(v_str_1101_);
if (v___x_1103_ == 0)
{
lean_dec_ref(v_str_1100_);
lean_dec_ref(v_str_1099_);
lean_dec_ref(v_str_1098_);
lean_dec_ref(v_args_1097_);
goto v___jp_1083_;
}
else
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = ((lean_object*)(l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__3));
v___x_1105_ = lean_string_dec_eq(v_str_1100_, v___x_1104_);
lean_dec_ref(v_str_1100_);
if (v___x_1105_ == 0)
{
lean_dec_ref(v_str_1099_);
lean_dec_ref(v_str_1098_);
lean_dec_ref(v_args_1097_);
goto v___jp_1083_;
}
else
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = ((lean_object*)(l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__4));
v___x_1107_ = lean_string_dec_eq(v_str_1099_, v___x_1106_);
lean_dec_ref(v_str_1099_);
if (v___x_1107_ == 0)
{
lean_dec_ref(v_str_1098_);
lean_dec_ref(v_args_1097_);
goto v___jp_1083_;
}
else
{
lean_object* v___x_1108_; uint8_t v___x_1109_; 
v___x_1108_ = ((lean_object*)(l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__5));
v___x_1109_ = lean_string_dec_eq(v_str_1098_, v___x_1108_);
lean_dec_ref(v_str_1098_);
if (v___x_1109_ == 0)
{
lean_dec_ref(v_args_1097_);
goto v___jp_1083_;
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___x_1110_ = lean_array_get_size(v_args_1097_);
v___x_1111_ = lean_unsigned_to_nat(2u);
v___x_1112_ = lean_nat_dec_eq(v___x_1110_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_dec_ref(v_args_1097_);
goto v___jp_1083_;
}
else
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = lean_unsigned_to_nat(0u);
v___x_1114_ = lean_array_fget(v_args_1097_, v___x_1113_);
lean_dec_ref(v_args_1097_);
if (lean_obj_tag(v___x_1114_) == 2)
{
lean_object* v_val_1115_; uint8_t v_tag_1116_; 
lean_dec(v_stx_1079_);
v_val_1115_ = lean_ctor_get(v___x_1114_, 1);
lean_inc_ref(v_val_1115_);
lean_dec_ref_known(v___x_1114_, 2);
v_tag_1116_ = 0;
struct lean_results_1 _res = {v_val_1115_, v_tag_1116_};
return _res;
}
else
{
lean_dec(v___x_1114_);
goto v___jp_1083_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1095_, 2);
lean_dec_ref_known(v_pre_1094_, 2);
lean_dec_ref_known(v_pre_1093_, 2);
lean_dec_ref_known(v_kind_1092_, 2);
lean_dec_ref_known(v___x_1091_, 3);
goto v___jp_1083_;
}
}
else
{
lean_dec_ref_known(v_pre_1094_, 2);
lean_dec(v_pre_1095_);
lean_dec_ref_known(v_pre_1093_, 2);
lean_dec_ref_known(v_kind_1092_, 2);
lean_dec_ref_known(v___x_1091_, 3);
goto v___jp_1083_;
}
}
else
{
lean_dec(v_pre_1094_);
lean_dec_ref_known(v_pre_1093_, 2);
lean_dec_ref_known(v_kind_1092_, 2);
lean_dec_ref_known(v___x_1091_, 3);
goto v___jp_1083_;
}
}
else
{
lean_dec_ref_known(v_kind_1092_, 2);
lean_dec(v_pre_1093_);
lean_dec_ref_known(v___x_1091_, 3);
goto v___jp_1083_;
}
}
else
{
lean_dec(v_kind_1092_);
lean_dec_ref_known(v___x_1091_, 3);
goto v___jp_1083_;
}
}
else
{
lean_dec(v___x_1091_);
goto v___jp_1083_;
}
v___jp_1083_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___y_1088_; uint8_t v___y_1089_; 
v___x_1084_ = lean_obj_once(&l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__1, &l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__1_once, _init_l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___closed__1);
lean_inc(v_stx_1079_);
v___x_1085_ = l_Lean_MessageData_ofSyntax(v_stx_1079_);
v___x_1086_ = l_Lean_indentD(v___x_1085_);
v___x_1087_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1084_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(v_stx_1079_, v___x_1087_, v___y_1080_, v___y_1081_);
v___y_1088_ = _res.v0;
v___y_1089_ = _res.v1;
}
lean_dec(v_stx_1079_);
struct lean_results_1 _res = {v___y_1088_, v___y_1089_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0___boxed(lean_object* v_stx_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v_res_1121_; 
{
struct lean_results_1 _res = l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0(v_stx_1117_, v___y_1118_, v___y_1119_);
v_res_1121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1121_, 0, _res.v0);
}
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
return v_res_1121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown(lean_object* v_doc_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_){
_start:
{
uint8_t v___x_1126_; 
v___x_1126_ = l_Lean_isVersoDocComment(v_doc_1122_);
if (v___x_1126_ == 0)
{
return l_Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0(v_doc_1122_, v_a_1123_, v_a_1124_);
}
else
{
lean_object* v___x_1129_; lean_object* v___y_1130_; uint8_t v___y_1131_; 
v___x_1129_ = lean_alloc_closure((void*)(l_Lean_parseVersoDocString___boxed), 4, 1);
lean_closure_set(v___x_1129_, 0, v_doc_1122_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftCoreM___redArg(v___x_1129_, v_a_1123_, v_a_1124_);
v___y_1130_ = _res.v0;
v___y_1131_ = _res.v1;
}
if (v___y_1131_ == 0)
{
if (lean_obj_tag(v___y_1130_) == 1)
{
lean_object* v_val_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v_val_1132_ = lean_ctor_get(v___y_1130_, 0);
lean_inc(v_val_1132_);
lean_dec_ref_known(v___y_1130_, 1);
v___x_1133_ = l_Lean_TSyntax_getVersoBlocks(v_val_1132_);
lean_dec(v_val_1132_);
v___x_1134_ = lean_alloc_closure((void*)(l_Lean_Doc_elabBlocks___boxed), 11, 1);
lean_closure_set(v___x_1134_, 0, v___x_1133_);
v___x_1135_ = 0;
v___x_1136_ = lean_box(v___x_1135_);
v___x_1137_ = lean_alloc_closure((void*)(l_Lean_Doc_DocM_execForModule___boxed), 10, 3);
lean_closure_set(v___x_1137_, 0, lean_box(0));
lean_closure_set(v___x_1137_, 1, v___x_1134_);
lean_closure_set(v___x_1137_, 2, v___x_1136_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___x_1137_, v_a_1123_, v_a_1124_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
lean_object* v_fst_1140_; lean_object* v_fst_1141_; lean_object* v_snd_1142_; lean_object* v___f_1143_; lean_object* v___x_1144_; 
v_fst_1140_ = lean_ctor_get(v___y_1138_, 0);
lean_inc(v_fst_1140_);
lean_dec(v___y_1138_);
v_fst_1141_ = lean_ctor_get(v_fst_1140_, 0);
lean_inc(v_fst_1141_);
v_snd_1142_ = lean_ctor_get(v_fst_1140_, 1);
lean_inc(v_snd_1142_);
lean_dec(v_fst_1140_);
v___f_1143_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___lam__0___boxed), 6, 2);
lean_closure_set(v___f_1143_, 0, v_fst_1141_);
lean_closure_set(v___f_1143_, 1, v_snd_1142_);
v___x_1144_ = lean_alloc_closure((void*)(l_Lean_Doc_MarkdownM_run_x27___boxed), 4, 1);
lean_closure_set(v___x_1144_, 0, v___f_1143_);
return l_Lean_Elab_Command_liftCoreM___redArg(v___x_1144_, v_a_1123_, v_a_1124_);
}
else
{
uint8_t v_tag_1147_; 
v_tag_1147_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1147_};
return _res;
}
}
else
{
lean_object* v___x_1148_; uint8_t v_tag_1149_; 
lean_dec(v___y_1130_);
v___x_1148_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7));
v_tag_1149_ = 0;
struct lean_results_1 _res = {v___x_1148_, v_tag_1149_};
return _res;
}
}
else
{
uint8_t v_tag_1150_; 
v_tag_1150_ = 1;
struct lean_results_1 _res = {v___y_1130_, v_tag_1150_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown___boxed(lean_object* v_doc_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v_res_1155_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown(v_doc_1151_, v_a_1152_, v_a_1153_);
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
lean_dec(v_a_1153_);
lean_dec_ref(v_a_1152_);
return v_res_1155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1(lean_object* v_p_1156_, lean_object* v_level_1157_, lean_object* v_part_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_){
_start:
{
return l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___redArg(v_level_1157_, v_part_1158_, v_a_1159_, v_a_1160_, v_a_1161_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1___boxed(lean_object* v_p_1165_, lean_object* v_level_1166_, lean_object* v_part_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_){
_start:
{
lean_object* v_res_1172_; 
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1(v_p_1165_, v_level_1166_, v_part_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
v_res_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1172_, 0, _res.v0);
}
lean_dec(v_a_1170_);
lean_dec_ref(v_a_1169_);
lean_dec(v_a_1168_);
lean_dec(v_level_1166_);
return v_res_1172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0(lean_object* v_00_u03b1_1173_, lean_object* v_ref_1174_, lean_object* v_msg_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(v_ref_1174_, v_msg_1175_, v___y_1176_, v___y_1177_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1181_, lean_object* v_ref_1182_, lean_object* v_msg_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
lean_object* v_res_1187_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0(v_00_u03b1_1181_, v_ref_1182_, v_msg_1183_, v___y_1184_, v___y_1185_);
v_res_1187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1187_, 0, _res.v0);
}
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v_ref_1182_);
return v_res_1187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5(lean_object* v_p_1188_, lean_object* v___x_1189_, size_t v_sz_1190_, size_t v_i_1191_, lean_object* v_bs_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___redArg(v___x_1189_, v_sz_1190_, v_i_1191_, v_bs_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5___boxed(lean_object* v_p_1199_, lean_object* v___x_1200_, lean_object* v_sz_1201_, lean_object* v_i_1202_, lean_object* v_bs_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
size_t v_sz_boxed_1208_; size_t v_i_boxed_1209_; lean_object* v_res_1210_; 
v_sz_boxed_1208_ = lean_unbox_usize(v_sz_1201_);
lean_dec(v_sz_1201_);
v_i_boxed_1209_ = lean_unbox_usize(v_i_1202_);
lean_dec(v_i_1202_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__5(v_p_1199_, v___x_1200_, v_sz_boxed_1208_, v_i_boxed_1209_, v_bs_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
v_res_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1210_, 0, _res.v0);
}
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec(v___x_1200_);
return v_res_1210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6(lean_object* v_msgData_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg(v_msgData_1211_, v___y_1213_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___boxed(lean_object* v_msgData_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6(v_msgData_1217_, v___y_1218_, v___y_1219_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1222_, lean_object* v_msg_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v_msg_1223_, v___y_1224_, v___y_1225_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1229_, lean_object* v_msg_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v_res_1234_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1(v_00_u03b1_1229_, v_msg_1230_, v___y_1231_, v___y_1232_);
v_res_1234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1234_, 0, _res.v0);
}
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
return v_res_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7(lean_object* v_msgData_1235_, lean_object* v_macroStack_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___redArg(v_msgData_1235_, v_macroStack_1236_, v___y_1238_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7___boxed(lean_object* v_msgData_1242_, lean_object* v_macroStack_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v_res_1247_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7(v_msgData_1242_, v_macroStack_1243_, v___y_1244_, v___y_1245_);
v_res_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1247_, 0, _res.v0);
}
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
return v_res_1247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__0(lean_object* v___x_1248_, lean_object* v___x_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
return l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v___x_1248_, v___x_1249_, v___y_1254_, v___y_1255_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__0___boxed(lean_object* v___x_1259_, lean_object* v___x_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
lean_object* v_res_1268_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__0(v___x_1259_, v___x_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_);
v_res_1268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1268_, 0, _res.v0);
}
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
lean_dec(v___y_1262_);
lean_dec_ref(v___y_1261_);
return v_res_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__1(lean_object* v_addEntryFn_1269_, lean_object* v___x_1270_, lean_object* v_s_1271_){
_start:
{
lean_object* v_importedEntries_1272_; lean_object* v_state_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1281_; 
v_importedEntries_1272_ = lean_ctor_get(v_s_1271_, 0);
v_state_1273_ = lean_ctor_get(v_s_1271_, 1);
v_isSharedCheck_1281_ = !lean_is_exclusive(v_s_1271_);
if (v_isSharedCheck_1281_ == 0)
{
v___x_1275_ = v_s_1271_;
v_isShared_1276_ = v_isSharedCheck_1281_;
goto v_resetjp_1274_;
}
else
{
lean_inc(v_state_1273_);
lean_inc(v_importedEntries_1272_);
lean_dec(v_s_1271_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1281_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v_state_1277_; lean_object* v___x_1279_; 
v_state_1277_ = lean_apply_2(v_addEntryFn_1269_, v_state_1273_, v___x_1270_);
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 1, v_state_1277_);
v___x_1279_ = v___x_1275_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v_importedEntries_1272_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_state_1277_);
v___x_1279_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
return v___x_1279_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3(void){
_start:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1289_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__2));
v___x_1290_ = l_Lean_stringToMessageData(v___x_1289_);
return v___x_1290_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9(void){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1301_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__8));
v___x_1302_ = l_Lean_stringToMessageData(v___x_1301_);
return v___x_1302_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__11(void){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__10));
v___x_1305_ = l_Lean_stringToMessageData(v___x_1304_);
return v___x_1305_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__13(void){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; 
v___x_1307_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__12));
v___x_1308_ = l_Lean_stringToMessageData(v___x_1307_);
return v___x_1308_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__15(void){
_start:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1310_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__14));
v___x_1311_ = l_Lean_stringToMessageData(v___x_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabTacticExtension(lean_object* v_x_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v___y_1317_; lean_object* v_messages_1318_; lean_object* v_scopes_1319_; lean_object* v_usedQuotCtxts_1320_; lean_object* v_nextMacroScope_1321_; lean_object* v_maxRecDepth_1322_; lean_object* v_ngen_1323_; lean_object* v_auxDeclNGen_1324_; lean_object* v_infoState_1325_; lean_object* v_traceState_1326_; lean_object* v_snapshotTasks_1327_; lean_object* v_prevLinterStates_1328_; lean_object* v_codeQualityEntryTasks_1329_; lean_object* v___y_1330_; lean_object* v___x_1335_; uint8_t v___x_1336_; 
v___x_1335_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1));
lean_inc(v_x_1312_);
v___x_1336_ = l_Lean_Syntax_isOfKind(v_x_1312_, v___x_1335_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; 
lean_dec(v_x_1312_);
v___x_1337_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1337_, v_a_1313_, v_a_1314_);
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; uint8_t v___x_1342_; 
v___x_1340_ = lean_unsigned_to_nat(0u);
v___x_1341_ = l_Lean_Syntax_getArg(v_x_1312_, v___x_1340_);
lean_inc(v___x_1341_);
v___x_1342_ = l_Lean_Syntax_matchesNull(v___x_1341_, v___x_1340_);
if (v___x_1342_ == 0)
{
lean_object* v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1341_);
v___x_1344_ = l_Lean_Syntax_matchesNull(v___x_1341_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; 
lean_dec(v___x_1341_);
lean_dec(v_x_1312_);
v___x_1345_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1345_, v_a_1313_, v_a_1314_);
}
else
{
lean_object* v_docs_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; 
v_docs_1348_ = l_Lean_Syntax_getArg(v___x_1341_, v___x_1340_);
lean_dec(v___x_1341_);
v___x_1349_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5));
lean_inc(v_docs_1348_);
v___x_1350_ = l_Lean_Syntax_isOfKind(v_docs_1348_, v___x_1349_);
if (v___x_1350_ == 0)
{
lean_object* v___x_1351_; 
lean_dec(v_docs_1348_);
lean_dec(v_x_1312_);
v___x_1351_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1351_, v_a_1313_, v_a_1314_);
}
else
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; uint8_t v___x_1357_; 
v___x_1354_ = lean_unsigned_to_nat(2u);
v___x_1355_ = l_Lean_Syntax_getArg(v_x_1312_, v___x_1354_);
lean_dec(v_x_1312_);
v___x_1356_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__7));
lean_inc(v___x_1355_);
v___x_1357_ = l_Lean_Syntax_isOfKind(v___x_1355_, v___x_1356_);
if (v___x_1357_ == 0)
{
lean_object* v___x_1358_; 
lean_dec(v___x_1355_);
lean_dec(v_docs_1348_);
v___x_1358_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1358_, v_a_1313_, v_a_1314_);
}
else
{
lean_object* v___x_1361_; lean_object* v___f_1362_; lean_object* v___y_1363_; uint8_t v___y_1364_; 
v___x_1361_ = lean_box(0);
lean_inc(v___x_1355_);
v___f_1362_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1362_, 0, v___x_1355_);
lean_closure_set(v___f_1362_, 1, v___x_1361_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___f_1362_, v_a_1313_, v_a_1314_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1397_; lean_object* v___y_1398_; lean_object* v___x_1409_; lean_object* v_env_1410_; lean_object* v___x_1411_; 
v___x_1409_ = lean_st_ref_get(v_a_1314_);
v_env_1410_ = lean_ctor_get(v___x_1409_, 0);
lean_inc_ref(v_env_1410_);
lean_dec(v___x_1409_);
lean_inc(v___y_1363_);
v___x_1411_ = l_Lean_Parser_Tactic_Doc_alternativeOfTactic(v_env_1410_, v___y_1363_);
lean_dec_ref(v_env_1410_);
if (lean_obj_tag(v___x_1411_) == 1)
{
lean_object* v_val_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
lean_dec(v_docs_1348_);
v_val_1412_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_val_1412_);
lean_dec_ref_known(v___x_1411_, 1);
v___x_1413_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9);
v___x_1414_ = l_Lean_MessageData_ofConstName(v___y_1363_, v___x_1342_);
v___x_1415_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1413_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
v___x_1416_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__13, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__13_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__13);
v___x_1417_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1417_, 0, v___x_1415_);
lean_ctor_set(v___x_1417_, 1, v___x_1416_);
v___x_1418_ = l_Lean_MessageData_ofConstName(v_val_1412_, v___x_1342_);
v___x_1419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1417_);
lean_ctor_set(v___x_1419_, 1, v___x_1418_);
v___x_1420_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1419_);
lean_ctor_set(v___x_1420_, 1, v___x_1413_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(v___x_1355_, v___x_1420_, v_a_1313_, v_a_1314_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
lean_dec(v___x_1355_);
struct lean_results_1 _res = {v___y_1421_, v___y_1422_};
return _res;
}
else
{
lean_dec(v___x_1411_);
v___y_1397_ = v_a_1313_;
v___y_1398_ = v_a_1314_;
goto v___jp_1396_;
}
v___jp_1365_:
{
lean_object* v___y_1368_; uint8_t v___y_1369_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown(v_docs_1348_, v___y_1366_, v___y_1367_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
if (v___y_1369_ == 0)
{
lean_object* v___x_1370_; lean_object* v_env_1371_; lean_object* v_messages_1372_; lean_object* v_scopes_1373_; lean_object* v_usedQuotCtxts_1374_; lean_object* v_nextMacroScope_1375_; lean_object* v_maxRecDepth_1376_; lean_object* v_ngen_1377_; lean_object* v_auxDeclNGen_1378_; lean_object* v_infoState_1379_; lean_object* v_traceState_1380_; lean_object* v_snapshotTasks_1381_; lean_object* v_prevLinterStates_1382_; lean_object* v_codeQualityEntryTasks_1383_; lean_object* v___x_1384_; lean_object* v_toEnvExtension_1385_; lean_object* v_addEntryFn_1386_; lean_object* v_asyncMode_1387_; uint8_t v_logWrites_1388_; lean_object* v___x_1389_; lean_object* v___f_1390_; lean_object* v___x_1391_; 
v___x_1370_ = lean_st_ref_take(v___y_1367_);
v_env_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc_ref(v_env_1371_);
v_messages_1372_ = lean_ctor_get(v___x_1370_, 1);
lean_inc_ref(v_messages_1372_);
v_scopes_1373_ = lean_ctor_get(v___x_1370_, 2);
lean_inc(v_scopes_1373_);
v_usedQuotCtxts_1374_ = lean_ctor_get(v___x_1370_, 3);
lean_inc(v_usedQuotCtxts_1374_);
v_nextMacroScope_1375_ = lean_ctor_get(v___x_1370_, 4);
lean_inc(v_nextMacroScope_1375_);
v_maxRecDepth_1376_ = lean_ctor_get(v___x_1370_, 5);
lean_inc(v_maxRecDepth_1376_);
v_ngen_1377_ = lean_ctor_get(v___x_1370_, 6);
lean_inc_ref(v_ngen_1377_);
v_auxDeclNGen_1378_ = lean_ctor_get(v___x_1370_, 7);
lean_inc_ref(v_auxDeclNGen_1378_);
v_infoState_1379_ = lean_ctor_get(v___x_1370_, 8);
lean_inc_ref(v_infoState_1379_);
v_traceState_1380_ = lean_ctor_get(v___x_1370_, 9);
lean_inc_ref(v_traceState_1380_);
v_snapshotTasks_1381_ = lean_ctor_get(v___x_1370_, 10);
lean_inc_ref(v_snapshotTasks_1381_);
v_prevLinterStates_1382_ = lean_ctor_get(v___x_1370_, 11);
lean_inc(v_prevLinterStates_1382_);
v_codeQualityEntryTasks_1383_ = lean_ctor_get(v___x_1370_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1383_);
lean_dec(v___x_1370_);
v___x_1384_ = l_Lean_Parser_Tactic_Doc_tacticDocExtExt;
v_toEnvExtension_1385_ = lean_ctor_get(v___x_1384_, 0);
v_addEntryFn_1386_ = lean_ctor_get(v___x_1384_, 3);
v_asyncMode_1387_ = lean_ctor_get(v_toEnvExtension_1385_, 2);
v_logWrites_1388_ = lean_ctor_get_uint8(v_toEnvExtension_1385_, sizeof(void*)*6);
v___x_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___y_1363_);
lean_ctor_set(v___x_1389_, 1, v___y_1368_);
lean_inc(v_addEntryFn_1386_);
v___f_1390_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___lam__1), 3, 2);
lean_closure_set(v___f_1390_, 0, v_addEntryFn_1386_);
lean_closure_set(v___f_1390_, 1, v___x_1389_);
v___x_1391_ = lean_box(0);
if (v_logWrites_1388_ == 0)
{
lean_object* v___x_1392_; 
lean_inc_ref(v_toEnvExtension_1385_);
v___x_1392_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1385_, v_env_1371_, v___f_1390_, v_asyncMode_1387_, v___x_1391_, v___x_1344_);
v___y_1317_ = v___y_1367_;
v_messages_1318_ = v_messages_1372_;
v_scopes_1319_ = v_scopes_1373_;
v_usedQuotCtxts_1320_ = v_usedQuotCtxts_1374_;
v_nextMacroScope_1321_ = v_nextMacroScope_1375_;
v_maxRecDepth_1322_ = v_maxRecDepth_1376_;
v_ngen_1323_ = v_ngen_1377_;
v_auxDeclNGen_1324_ = v_auxDeclNGen_1378_;
v_infoState_1325_ = v_infoState_1379_;
v_traceState_1326_ = v_traceState_1380_;
v_snapshotTasks_1327_ = v_snapshotTasks_1381_;
v_prevLinterStates_1328_ = v_prevLinterStates_1382_;
v_codeQualityEntryTasks_1329_ = v_codeQualityEntryTasks_1383_;
v___y_1330_ = v___x_1392_;
goto v___jp_1316_;
}
else
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
lean_inc_ref_n(v_toEnvExtension_1385_, 2);
v___x_1393_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1385_, v_env_1371_);
lean_dec_ref(v_env_1371_);
v___x_1394_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1385_, v___x_1393_, v___f_1390_, v_asyncMode_1387_, v___x_1391_, v___x_1344_);
v___y_1317_ = v___y_1367_;
v_messages_1318_ = v_messages_1372_;
v_scopes_1319_ = v_scopes_1373_;
v_usedQuotCtxts_1320_ = v_usedQuotCtxts_1374_;
v_nextMacroScope_1321_ = v_nextMacroScope_1375_;
v_maxRecDepth_1322_ = v_maxRecDepth_1376_;
v_ngen_1323_ = v_ngen_1377_;
v_auxDeclNGen_1324_ = v_auxDeclNGen_1378_;
v_infoState_1325_ = v_infoState_1379_;
v_traceState_1326_ = v_traceState_1380_;
v_snapshotTasks_1327_ = v_snapshotTasks_1381_;
v_prevLinterStates_1328_ = v_prevLinterStates_1382_;
v_codeQualityEntryTasks_1329_ = v_codeQualityEntryTasks_1383_;
v___y_1330_ = v___x_1394_;
goto v___jp_1316_;
}
}
else
{
uint8_t v_tag_1395_; 
lean_dec(v___y_1363_);
v_tag_1395_ = 1;
struct lean_results_1 _res = {v___y_1368_, v_tag_1395_};
return _res;
}
}
v___jp_1396_:
{
lean_object* v___x_1399_; lean_object* v_env_1400_; uint8_t v___x_1401_; 
v___x_1399_ = lean_st_ref_get(v___y_1398_);
v_env_1400_ = lean_ctor_get(v___x_1399_, 0);
lean_inc_ref(v_env_1400_);
lean_dec(v___x_1399_);
v___x_1401_ = l_Lean_Parser_Tactic_Doc_isTactic(v_env_1400_, v___y_1363_);
lean_dec_ref(v_env_1400_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___y_1407_; uint8_t v___y_1408_; 
lean_dec(v_docs_1348_);
v___x_1402_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9);
v___x_1403_ = l_Lean_MessageData_ofConstName(v___y_1363_, v___x_1342_);
v___x_1404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1402_);
lean_ctor_set(v___x_1404_, 1, v___x_1403_);
v___x_1405_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__11, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__11_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__11);
v___x_1406_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1404_);
lean_ctor_set(v___x_1406_, 1, v___x_1405_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(v___x_1355_, v___x_1406_, v___y_1397_, v___y_1398_);
v___y_1407_ = _res.v0;
v___y_1408_ = _res.v1;
}
lean_dec(v___x_1355_);
struct lean_results_1 _res = {v___y_1407_, v___y_1408_};
return _res;
}
else
{
lean_dec(v___x_1355_);
v___y_1366_ = v___y_1397_;
v___y_1367_ = v___y_1398_;
goto v___jp_1365_;
}
}
}
else
{
uint8_t v_tag_1423_; 
lean_dec(v___x_1355_);
lean_dec(v_docs_1348_);
v_tag_1423_ = 1;
struct lean_results_1 _res = {v___y_1363_, v_tag_1423_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1424_; lean_object* v_cmd_1425_; lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; 
lean_dec(v___x_1341_);
v___x_1424_ = lean_unsigned_to_nat(1u);
v_cmd_1425_ = l_Lean_Syntax_getArg(v_x_1312_, v___x_1424_);
lean_dec(v_x_1312_);
v___x_1426_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__15, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__15_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__15);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0___redArg(v_cmd_1425_, v___x_1426_, v_a_1313_, v_a_1314_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
lean_dec(v_cmd_1425_);
struct lean_results_1 _res = {v___y_1427_, v___y_1428_};
return _res;
}
}
v___jp_1316_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; uint8_t v_tag_1334_; 
v___x_1331_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_1331_, 0, v___y_1330_);
lean_ctor_set(v___x_1331_, 1, v_messages_1318_);
lean_ctor_set(v___x_1331_, 2, v_scopes_1319_);
lean_ctor_set(v___x_1331_, 3, v_usedQuotCtxts_1320_);
lean_ctor_set(v___x_1331_, 4, v_nextMacroScope_1321_);
lean_ctor_set(v___x_1331_, 5, v_maxRecDepth_1322_);
lean_ctor_set(v___x_1331_, 6, v_ngen_1323_);
lean_ctor_set(v___x_1331_, 7, v_auxDeclNGen_1324_);
lean_ctor_set(v___x_1331_, 8, v_infoState_1325_);
lean_ctor_set(v___x_1331_, 9, v_traceState_1326_);
lean_ctor_set(v___x_1331_, 10, v_snapshotTasks_1327_);
lean_ctor_set(v___x_1331_, 11, v_prevLinterStates_1328_);
lean_ctor_set(v___x_1331_, 12, v_codeQualityEntryTasks_1329_);
v___x_1332_ = lean_st_ref_put(v___y_1317_, v___x_1331_);
v___x_1333_ = lean_box(0);
v_tag_1334_ = 0;
struct lean_results_1 _res = {v___x_1333_, v_tag_1334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabTacticExtension___boxed(lean_object* v_x_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_){
_start:
{
lean_object* v_res_1433_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_elabTacticExtension(v_x_1429_, v_a_1430_, v_a_1431_);
v_res_1433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1433_, 0, _res.v0);
}
lean_dec(v_a_1431_);
lean_dec_ref(v_a_1430_);
return v_res_1433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1(){
_start:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1445_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1446_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__1));
v___x_1447_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4));
v___x_1448_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1445_, v___x_1446_, v___x_1447_, v___x_1448_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___boxed(lean_object* v_a_1451_){
_start:
{
lean_object* v_res_1452_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1();
v_res_1452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1452_, 0, _res.v0);
}
return v_res_1452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3(){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___closed__4));
v___x_1480_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1479_, v___x_1480_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___boxed(lean_object* v_a_1483_){
_start:
{
lean_object* v_res_1484_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3();
v_res_1484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1484_, 0, _res.v0);
}
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___lam__0(lean_object* v_addEntryFn_1485_, lean_object* v___x_1486_, lean_object* v_s_1487_){
_start:
{
lean_object* v_importedEntries_1488_; lean_object* v_state_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1497_; 
v_importedEntries_1488_ = lean_ctor_get(v_s_1487_, 0);
v_state_1489_ = lean_ctor_get(v_s_1487_, 1);
v_isSharedCheck_1497_ = !lean_is_exclusive(v_s_1487_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1491_ = v_s_1487_;
v_isShared_1492_ = v_isSharedCheck_1497_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_state_1489_);
lean_inc(v_importedEntries_1488_);
lean_dec(v_s_1487_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1497_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v_state_1493_; lean_object* v___x_1495_; 
v_state_1493_ = lean_apply_2(v_addEntryFn_1485_, v_state_1489_, v___x_1486_);
if (v_isShared_1492_ == 0)
{
lean_ctor_set(v___x_1491_, 1, v_state_1493_);
v___x_1495_ = v___x_1491_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_importedEntries_1488_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_state_1493_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
v___x_1505_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__2));
v___x_1506_ = l_Lean_stringToMessageData(v___x_1505_);
return v___x_1506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag(lean_object* v_x_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_){
_start:
{
lean_object* v_messages_1515_; lean_object* v_scopes_1516_; lean_object* v_usedQuotCtxts_1517_; lean_object* v_nextMacroScope_1518_; lean_object* v_maxRecDepth_1519_; lean_object* v_ngen_1520_; lean_object* v_auxDeclNGen_1521_; lean_object* v_infoState_1522_; lean_object* v_traceState_1523_; lean_object* v_snapshotTasks_1524_; lean_object* v_prevLinterStates_1525_; lean_object* v_codeQualityEntryTasks_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___x_1533_; uint8_t v___x_1534_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v_a_1539_; lean_object* v_doc_1570_; lean_object* v___y_1571_; lean_object* v___y_1572_; 
v___x_1533_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1));
lean_inc(v_x_1510_);
v___x_1534_ = l_Lean_Syntax_isOfKind(v_x_1510_, v___x_1533_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1599_; 
lean_dec(v_x_1510_);
v___x_1599_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3, &l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1599_, v_a_1511_, v_a_1512_);
}
else
{
lean_object* v___x_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; 
v___x_1602_ = lean_unsigned_to_nat(0u);
v___x_1603_ = l_Lean_Syntax_getArg(v_x_1510_, v___x_1602_);
v___x_1604_ = l_Lean_Syntax_isNone(v___x_1603_);
if (v___x_1604_ == 0)
{
lean_object* v___x_1605_; uint8_t v___x_1606_; 
v___x_1605_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1603_);
v___x_1606_ = l_Lean_Syntax_matchesNull(v___x_1603_, v___x_1605_);
if (v___x_1606_ == 0)
{
lean_object* v___x_1607_; 
lean_dec(v___x_1603_);
lean_dec(v_x_1510_);
v___x_1607_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3, &l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1607_, v_a_1511_, v_a_1512_);
}
else
{
lean_object* v_doc_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
v_doc_1610_ = l_Lean_Syntax_getArg(v___x_1603_, v___x_1602_);
lean_dec(v___x_1603_);
v___x_1611_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__5));
lean_inc(v_doc_1610_);
v___x_1612_ = l_Lean_Syntax_isOfKind(v_doc_1610_, v___x_1611_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; 
lean_dec(v_doc_1610_);
lean_dec(v_x_1510_);
v___x_1613_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3, &l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1613_, v_a_1511_, v_a_1512_);
}
else
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1616_, 0, v_doc_1610_);
v_doc_1570_ = v___x_1616_;
v___y_1571_ = v_a_1511_;
v___y_1572_ = v_a_1512_;
goto v___jp_1569_;
}
}
}
else
{
lean_object* v___x_1617_; 
lean_dec(v___x_1603_);
v___x_1617_ = lean_box(0);
v_doc_1570_ = v___x_1617_;
v___y_1571_ = v_a_1511_;
v___y_1572_ = v_a_1512_;
goto v___jp_1569_;
}
}
v___jp_1514_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v_tag_1532_; 
v___x_1530_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_1530_, 0, v___y_1529_);
lean_ctor_set(v___x_1530_, 1, v_messages_1515_);
lean_ctor_set(v___x_1530_, 2, v_scopes_1516_);
lean_ctor_set(v___x_1530_, 3, v_usedQuotCtxts_1517_);
lean_ctor_set(v___x_1530_, 4, v_nextMacroScope_1518_);
lean_ctor_set(v___x_1530_, 5, v_maxRecDepth_1519_);
lean_ctor_set(v___x_1530_, 6, v_ngen_1520_);
lean_ctor_set(v___x_1530_, 7, v_auxDeclNGen_1521_);
lean_ctor_set(v___x_1530_, 8, v_infoState_1522_);
lean_ctor_set(v___x_1530_, 9, v_traceState_1523_);
lean_ctor_set(v___x_1530_, 10, v_snapshotTasks_1524_);
lean_ctor_set(v___x_1530_, 11, v_prevLinterStates_1525_);
lean_ctor_set(v___x_1530_, 12, v_codeQualityEntryTasks_1526_);
v___x_1531_ = lean_st_ref_put(v___y_1528_, v___x_1530_);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___y_1527_, v_tag_1532_};
return _res;
}
v___jp_1535_:
{
lean_object* v___x_1540_; lean_object* v_env_1541_; lean_object* v_messages_1542_; lean_object* v_scopes_1543_; lean_object* v_usedQuotCtxts_1544_; lean_object* v_nextMacroScope_1545_; lean_object* v_maxRecDepth_1546_; lean_object* v_ngen_1547_; lean_object* v_auxDeclNGen_1548_; lean_object* v_infoState_1549_; lean_object* v_traceState_1550_; lean_object* v_snapshotTasks_1551_; lean_object* v_prevLinterStates_1552_; lean_object* v_codeQualityEntryTasks_1553_; lean_object* v___x_1554_; lean_object* v_toEnvExtension_1555_; lean_object* v_addEntryFn_1556_; lean_object* v_asyncMode_1557_; uint8_t v_logWrites_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___f_1564_; lean_object* v___x_1565_; 
v___x_1540_ = lean_st_ref_take(v___y_1537_);
v_env_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc_ref(v_env_1541_);
v_messages_1542_ = lean_ctor_get(v___x_1540_, 1);
lean_inc_ref(v_messages_1542_);
v_scopes_1543_ = lean_ctor_get(v___x_1540_, 2);
lean_inc(v_scopes_1543_);
v_usedQuotCtxts_1544_ = lean_ctor_get(v___x_1540_, 3);
lean_inc(v_usedQuotCtxts_1544_);
v_nextMacroScope_1545_ = lean_ctor_get(v___x_1540_, 4);
lean_inc(v_nextMacroScope_1545_);
v_maxRecDepth_1546_ = lean_ctor_get(v___x_1540_, 5);
lean_inc(v_maxRecDepth_1546_);
v_ngen_1547_ = lean_ctor_get(v___x_1540_, 6);
lean_inc_ref(v_ngen_1547_);
v_auxDeclNGen_1548_ = lean_ctor_get(v___x_1540_, 7);
lean_inc_ref(v_auxDeclNGen_1548_);
v_infoState_1549_ = lean_ctor_get(v___x_1540_, 8);
lean_inc_ref(v_infoState_1549_);
v_traceState_1550_ = lean_ctor_get(v___x_1540_, 9);
lean_inc_ref(v_traceState_1550_);
v_snapshotTasks_1551_ = lean_ctor_get(v___x_1540_, 10);
lean_inc_ref(v_snapshotTasks_1551_);
v_prevLinterStates_1552_ = lean_ctor_get(v___x_1540_, 11);
lean_inc(v_prevLinterStates_1552_);
v_codeQualityEntryTasks_1553_ = lean_ctor_get(v___x_1540_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1553_);
lean_dec(v___x_1540_);
v___x_1554_ = l_Lean_Parser_Tactic_Doc_knownTacticTagExt;
v_toEnvExtension_1555_ = lean_ctor_get(v___x_1554_, 0);
v_addEntryFn_1556_ = lean_ctor_get(v___x_1554_, 3);
v_asyncMode_1557_ = lean_ctor_get(v_toEnvExtension_1555_, 2);
v_logWrites_1558_ = lean_ctor_get_uint8(v_toEnvExtension_1555_, sizeof(void*)*6);
v___x_1559_ = lean_box(0);
v___x_1560_ = l_Lean_TSyntax_getId(v___y_1538_);
lean_dec(v___y_1538_);
v___x_1561_ = l_Lean_TSyntax_getString(v___y_1536_);
lean_dec(v___y_1536_);
v___x_1562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
lean_ctor_set(v___x_1562_, 1, v_a_1539_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1560_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
lean_inc(v_addEntryFn_1556_);
v___f_1564_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___lam__0), 3, 2);
lean_closure_set(v___f_1564_, 0, v_addEntryFn_1556_);
lean_closure_set(v___f_1564_, 1, v___x_1563_);
v___x_1565_ = lean_box(0);
if (v_logWrites_1558_ == 0)
{
lean_object* v___x_1566_; 
lean_inc_ref(v_toEnvExtension_1555_);
v___x_1566_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1555_, v_env_1541_, v___f_1564_, v_asyncMode_1557_, v___x_1565_, v___x_1534_);
v_messages_1515_ = v_messages_1542_;
v_scopes_1516_ = v_scopes_1543_;
v_usedQuotCtxts_1517_ = v_usedQuotCtxts_1544_;
v_nextMacroScope_1518_ = v_nextMacroScope_1545_;
v_maxRecDepth_1519_ = v_maxRecDepth_1546_;
v_ngen_1520_ = v_ngen_1547_;
v_auxDeclNGen_1521_ = v_auxDeclNGen_1548_;
v_infoState_1522_ = v_infoState_1549_;
v_traceState_1523_ = v_traceState_1550_;
v_snapshotTasks_1524_ = v_snapshotTasks_1551_;
v_prevLinterStates_1525_ = v_prevLinterStates_1552_;
v_codeQualityEntryTasks_1526_ = v_codeQualityEntryTasks_1553_;
v___y_1527_ = v___x_1559_;
v___y_1528_ = v___y_1537_;
v___y_1529_ = v___x_1566_;
goto v___jp_1514_;
}
else
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
lean_inc_ref_n(v_toEnvExtension_1555_, 2);
v___x_1567_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1555_, v_env_1541_);
lean_dec_ref(v_env_1541_);
v___x_1568_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1555_, v___x_1567_, v___f_1564_, v_asyncMode_1557_, v___x_1565_, v___x_1534_);
v_messages_1515_ = v_messages_1542_;
v_scopes_1516_ = v_scopes_1543_;
v_usedQuotCtxts_1517_ = v_usedQuotCtxts_1544_;
v_nextMacroScope_1518_ = v_nextMacroScope_1545_;
v_maxRecDepth_1519_ = v_maxRecDepth_1546_;
v_ngen_1520_ = v_ngen_1547_;
v_auxDeclNGen_1521_ = v_auxDeclNGen_1548_;
v_infoState_1522_ = v_infoState_1549_;
v_traceState_1523_ = v_traceState_1550_;
v_snapshotTasks_1524_ = v_snapshotTasks_1551_;
v_prevLinterStates_1525_ = v_prevLinterStates_1552_;
v_codeQualityEntryTasks_1526_ = v_codeQualityEntryTasks_1553_;
v___y_1527_ = v___x_1559_;
v___y_1528_ = v___y_1537_;
v___y_1529_ = v___x_1568_;
goto v___jp_1514_;
}
}
v___jp_1569_:
{
lean_object* v___x_1573_; lean_object* v_tag_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v___x_1573_ = lean_unsigned_to_nat(2u);
v_tag_1574_ = l_Lean_Syntax_getArg(v_x_1510_, v___x_1573_);
v___x_1575_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__7));
lean_inc(v_tag_1574_);
v___x_1576_ = l_Lean_Syntax_isOfKind(v_tag_1574_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; 
lean_dec(v_tag_1574_);
lean_dec(v_doc_1570_);
lean_dec(v_x_1510_);
v___x_1577_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3, &l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1577_, v___y_1571_, v___y_1572_);
}
else
{
lean_object* v___x_1580_; lean_object* v_user_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v___x_1580_ = lean_unsigned_to_nat(3u);
v_user_1581_ = l_Lean_Syntax_getArg(v_x_1510_, v___x_1580_);
lean_dec(v_x_1510_);
v___x_1582_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__5));
lean_inc(v_user_1581_);
v___x_1583_ = l_Lean_Syntax_isOfKind(v_user_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; 
lean_dec(v_user_1581_);
lean_dec(v_tag_1574_);
lean_dec(v_doc_1570_);
v___x_1584_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3, &l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3_once, _init_l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1___redArg(v___x_1584_, v___y_1571_, v___y_1572_);
}
else
{
if (!lean_is_scalar(v_doc_1570_))
{
lean_object* v_val_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1598_; 
v_val_1588_ = lean_ctor_get(v_doc_1570_, 0);
v_isSharedCheck_1598_ = !lean_is_exclusive(v_doc_1570_);
if (v_isSharedCheck_1598_ == 0)
{
v___x_1590_ = v_doc_1570_;
v_isShared_1591_ = v_isSharedCheck_1598_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_val_1588_);
lean_dec(v_doc_1570_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1598_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___y_1592_; uint8_t v___y_1593_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown(v_val_1588_, v___y_1571_, v___y_1572_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
lean_object* v___x_1595_; 
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 0, v___y_1592_);
v___x_1595_ = v___x_1590_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v___y_1592_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
v___y_1536_ = v_user_1581_;
v___y_1537_ = v___y_1572_;
v___y_1538_ = v_tag_1574_;
v_a_1539_ = v___x_1595_;
goto v___jp_1535_;
}
}
else
{
uint8_t v_tag_1597_; 
lean_del_object(v___x_1590_);
lean_dec(v_user_1581_);
lean_dec(v_tag_1574_);
v_tag_1597_ = 1;
struct lean_results_1 _res = {v___y_1592_, v_tag_1597_};
return _res;
}
}
}
else
{
lean_object* v___x_1587_; 
v___x_1587_ = lean_box(0);
v___y_1536_ = v_user_1581_;
v___y_1537_ = v___y_1572_;
v___y_1538_ = v_tag_1574_;
v_a_1539_ = v___x_1587_;
goto v___jp_1535_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___boxed(lean_object* v_x_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
lean_object* v_res_1622_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag(v_x_1618_, v_a_1619_, v_a_1620_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
return v_res_1622_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1(){
_start:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1631_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1632_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___closed__1));
v___x_1633_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1));
v___x_1634_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_elabRegisterTacticTag___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1631_, v___x_1632_, v___x_1633_, v___x_1634_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___boxed(lean_object* v_a_1637_){
_start:
{
lean_object* v_res_1638_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1();
v_res_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1638_, 0, _res.v0);
}
return v_res_1638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3(){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___closed__1));
v___x_1666_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1665_, v___x_1666_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___boxed(lean_object* v_a_1669_){
_start:
{
lean_object* v_res_1670_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3();
v_res_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1670_, 0, _res.v0);
}
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0(lean_object* v___x_1671_, lean_object* v_x_1672_){
_start:
{
if (!lean_is_scalar(v_x_1672_))
{
lean_dec_ref(v___x_1671_);
lean_inc_ref(v_x_1672_);
return v_x_1672_;
}
else
{
lean_object* v___x_1673_; 
v___x_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1671_);
return v___x_1673_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0___boxed(lean_object* v___x_1674_, lean_object* v_x_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0(v___x_1674_, v_x_1675_);
lean_dec(v_x_1675_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg(lean_object* v___x_1677_, lean_object* v_k_1678_, lean_object* v_t_1679_){
_start:
{
if (!lean_is_scalar(v_t_1679_))
{
lean_object* v_size_1680_; lean_object* v_k_1681_; lean_object* v_v_1682_; lean_object* v_l_1683_; lean_object* v_r_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_2001_; 
v_size_1680_ = lean_ctor_get(v_t_1679_, 0);
v_k_1681_ = lean_ctor_get(v_t_1679_, 1);
v_v_1682_ = lean_ctor_get(v_t_1679_, 2);
v_l_1683_ = lean_ctor_get(v_t_1679_, 3);
v_r_1684_ = lean_ctor_get(v_t_1679_, 4);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_t_1679_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1686_ = v_t_1679_;
v_isShared_1687_ = v_isSharedCheck_2001_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_r_1684_);
lean_inc(v_l_1683_);
lean_inc(v_v_1682_);
lean_inc(v_k_1681_);
lean_inc(v_size_1680_);
lean_dec(v_t_1679_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_2001_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
uint8_t v___x_1688_; 
v___x_1688_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1678_, v_k_1681_);
switch(v___x_1688_)
{
case 0:
{
lean_object* v_impl_1689_; lean_object* v___x_1690_; 
lean_del_object(v___x_1686_);
lean_dec(v_size_1680_);
v_impl_1689_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg(v___x_1677_, v_k_1678_, v_l_1683_);
v___x_1690_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1681_, v_v_1682_, v_impl_1689_, v_r_1684_);
return v___x_1690_;
}
case 1:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
lean_dec(v_k_1681_);
v___x_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1691_, 0, v_v_1682_);
v___x_1692_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0(v___x_1677_, v___x_1691_);
lean_dec_ref_known(v___x_1691_, 1);
if (!lean_is_scalar(v___x_1692_))
{
lean_object* v_val_1995_; lean_object* v___x_1997_; 
v_val_1995_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v___x_1692_, 1);
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 2, v_val_1995_);
lean_ctor_set(v___x_1686_, 1, v_k_1678_);
v___x_1997_ = v___x_1686_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_size_1680_);
lean_ctor_set(v_reuseFailAlloc_1998_, 1, v_k_1678_);
lean_ctor_set(v_reuseFailAlloc_1998_, 2, v_val_1995_);
lean_ctor_set(v_reuseFailAlloc_1998_, 3, v_l_1683_);
lean_ctor_set(v_reuseFailAlloc_1998_, 4, v_r_1684_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
else
{
lean_del_object(v___x_1686_);
lean_dec(v_size_1680_);
lean_dec(v_k_1678_);
if (!lean_is_scalar(v_l_1683_))
{
if (!lean_is_scalar(v_r_1684_))
{
lean_object* v_size_1693_; lean_object* v_k_1694_; lean_object* v_v_1695_; lean_object* v_l_1696_; lean_object* v_r_1697_; lean_object* v_size_1698_; lean_object* v_k_1699_; lean_object* v_v_1700_; lean_object* v_l_1701_; lean_object* v_r_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v_size_1693_ = lean_ctor_get(v_l_1683_, 0);
v_k_1694_ = lean_ctor_get(v_l_1683_, 1);
v_v_1695_ = lean_ctor_get(v_l_1683_, 2);
v_l_1696_ = lean_ctor_get(v_l_1683_, 3);
v_r_1697_ = lean_ctor_get(v_l_1683_, 4);
lean_inc(v_r_1697_);
v_size_1698_ = lean_ctor_get(v_r_1684_, 0);
v_k_1699_ = lean_ctor_get(v_r_1684_, 1);
v_v_1700_ = lean_ctor_get(v_r_1684_, 2);
v_l_1701_ = lean_ctor_get(v_r_1684_, 3);
lean_inc(v_l_1701_);
v_r_1702_ = lean_ctor_get(v_r_1684_, 4);
v___x_1703_ = lean_unsigned_to_nat(1u);
v___x_1704_ = lean_nat_dec_lt(v_size_1693_, v_size_1698_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1840_; 
lean_inc(v_l_1696_);
lean_inc(v_v_1695_);
lean_inc(v_k_1694_);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_l_1683_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; lean_object* v_unused_1842_; lean_object* v_unused_1843_; lean_object* v_unused_1844_; lean_object* v_unused_1845_; 
v_unused_1841_ = lean_ctor_get(v_l_1683_, 4);
lean_dec(v_unused_1841_);
v_unused_1842_ = lean_ctor_get(v_l_1683_, 3);
lean_dec(v_unused_1842_);
v_unused_1843_ = lean_ctor_get(v_l_1683_, 2);
lean_dec(v_unused_1843_);
v_unused_1844_ = lean_ctor_get(v_l_1683_, 1);
lean_dec(v_unused_1844_);
v_unused_1845_ = lean_ctor_get(v_l_1683_, 0);
lean_dec(v_unused_1845_);
v___x_1706_ = v_l_1683_;
v_isShared_1707_ = v_isSharedCheck_1840_;
goto v_resetjp_1705_;
}
else
{
lean_dec(v_l_1683_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1840_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1708_; lean_object* v_tree_1709_; 
v___x_1708_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1694_, v_v_1695_, v_l_1696_, v_r_1697_);
v_tree_1709_ = lean_ctor_get(v___x_1708_, 2);
if (!lean_is_scalar(v_tree_1709_))
{
lean_object* v_k_1710_; lean_object* v_v_1711_; lean_object* v_size_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; uint8_t v___x_1715_; 
lean_inc_ref(v_tree_1709_);
v_k_1710_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_k_1710_);
v_v_1711_ = lean_ctor_get(v___x_1708_, 1);
lean_inc(v_v_1711_);
lean_dec_ref(v___x_1708_);
v_size_1712_ = lean_ctor_get(v_tree_1709_, 0);
v___x_1713_ = lean_unsigned_to_nat(3u);
v___x_1714_ = lean_nat_mul(v___x_1713_, v_size_1712_);
v___x_1715_ = lean_nat_dec_lt(v___x_1714_, v_size_1698_);
lean_dec(v___x_1714_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1719_; 
lean_dec(v_l_1701_);
v___x_1716_ = lean_nat_add(v___x_1703_, v_size_1712_);
v___x_1717_ = lean_nat_add(v___x_1716_, v_size_1698_);
lean_dec(v___x_1716_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v_r_1684_);
lean_ctor_set(v___x_1706_, 3, v_tree_1709_);
lean_ctor_set(v___x_1706_, 2, v_v_1711_);
lean_ctor_set(v___x_1706_, 1, v_k_1710_);
lean_ctor_set(v___x_1706_, 0, v___x_1717_);
v___x_1719_ = v___x_1706_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1717_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v_k_1710_);
lean_ctor_set(v_reuseFailAlloc_1720_, 2, v_v_1711_);
lean_ctor_set(v_reuseFailAlloc_1720_, 3, v_tree_1709_);
lean_ctor_set(v_reuseFailAlloc_1720_, 4, v_r_1684_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
else
{
lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1775_; 
lean_inc(v_r_1702_);
lean_inc(v_v_1700_);
lean_inc(v_k_1699_);
lean_inc(v_size_1698_);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_r_1684_);
if (v_isSharedCheck_1775_ == 0)
{
lean_object* v_unused_1776_; lean_object* v_unused_1777_; lean_object* v_unused_1778_; lean_object* v_unused_1779_; lean_object* v_unused_1780_; 
v_unused_1776_ = lean_ctor_get(v_r_1684_, 4);
lean_dec(v_unused_1776_);
v_unused_1777_ = lean_ctor_get(v_r_1684_, 3);
lean_dec(v_unused_1777_);
v_unused_1778_ = lean_ctor_get(v_r_1684_, 2);
lean_dec(v_unused_1778_);
v_unused_1779_ = lean_ctor_get(v_r_1684_, 1);
lean_dec(v_unused_1779_);
v_unused_1780_ = lean_ctor_get(v_r_1684_, 0);
lean_dec(v_unused_1780_);
v___x_1722_ = v_r_1684_;
v_isShared_1723_ = v_isSharedCheck_1775_;
goto v_resetjp_1721_;
}
else
{
lean_dec(v_r_1684_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1775_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v_size_1724_; lean_object* v_k_1725_; lean_object* v_v_1726_; lean_object* v_l_1727_; lean_object* v_r_1728_; lean_object* v_size_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; uint8_t v___x_1732_; 
v_size_1724_ = lean_ctor_get(v_l_1701_, 0);
v_k_1725_ = lean_ctor_get(v_l_1701_, 1);
v_v_1726_ = lean_ctor_get(v_l_1701_, 2);
v_l_1727_ = lean_ctor_get(v_l_1701_, 3);
v_r_1728_ = lean_ctor_get(v_l_1701_, 4);
v_size_1729_ = lean_ctor_get(v_r_1702_, 0);
v___x_1730_ = lean_unsigned_to_nat(2u);
v___x_1731_ = lean_nat_mul(v___x_1730_, v_size_1729_);
v___x_1732_ = lean_nat_dec_lt(v_size_1724_, v___x_1731_);
lean_dec(v___x_1731_);
if (v___x_1732_ == 0)
{
lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1760_; 
lean_inc(v_r_1728_);
lean_inc(v_l_1727_);
lean_inc(v_v_1726_);
lean_inc(v_k_1725_);
v_isSharedCheck_1760_ = !lean_is_exclusive(v_l_1701_);
if (v_isSharedCheck_1760_ == 0)
{
lean_object* v_unused_1761_; lean_object* v_unused_1762_; lean_object* v_unused_1763_; lean_object* v_unused_1764_; lean_object* v_unused_1765_; 
v_unused_1761_ = lean_ctor_get(v_l_1701_, 4);
lean_dec(v_unused_1761_);
v_unused_1762_ = lean_ctor_get(v_l_1701_, 3);
lean_dec(v_unused_1762_);
v_unused_1763_ = lean_ctor_get(v_l_1701_, 2);
lean_dec(v_unused_1763_);
v_unused_1764_ = lean_ctor_get(v_l_1701_, 1);
lean_dec(v_unused_1764_);
v_unused_1765_ = lean_ctor_get(v_l_1701_, 0);
lean_dec(v_unused_1765_);
v___x_1734_ = v_l_1701_;
v_isShared_1735_ = v_isSharedCheck_1760_;
goto v_resetjp_1733_;
}
else
{
lean_dec(v_l_1701_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1760_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___y_1739_; lean_object* v___y_1740_; lean_object* v___y_1741_; lean_object* v___y_1750_; 
v___x_1736_ = lean_nat_add(v___x_1703_, v_size_1712_);
v___x_1737_ = lean_nat_add(v___x_1736_, v_size_1698_);
lean_dec(v_size_1698_);
if (!lean_is_scalar(v_l_1727_))
{
lean_object* v_size_1758_; 
v_size_1758_ = lean_ctor_get(v_l_1727_, 0);
lean_inc(v_size_1758_);
v___y_1750_ = v_size_1758_;
goto v___jp_1749_;
}
else
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_unsigned_to_nat(0u);
v___y_1750_ = v___x_1759_;
goto v___jp_1749_;
}
v___jp_1738_:
{
lean_object* v___x_1742_; lean_object* v___x_1744_; 
v___x_1742_ = lean_nat_add(v___y_1740_, v___y_1741_);
lean_dec(v___y_1741_);
lean_dec(v___y_1740_);
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 4, v_r_1702_);
lean_ctor_set(v___x_1734_, 3, v_r_1728_);
lean_ctor_set(v___x_1734_, 2, v_v_1700_);
lean_ctor_set(v___x_1734_, 1, v_k_1699_);
lean_ctor_set(v___x_1734_, 0, v___x_1742_);
v___x_1744_ = v___x_1734_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1742_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1748_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1748_, 3, v_r_1728_);
lean_ctor_set(v_reuseFailAlloc_1748_, 4, v_r_1702_);
v___x_1744_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
lean_object* v___x_1746_; 
if (v_isShared_1723_ == 0)
{
lean_ctor_set(v___x_1722_, 4, v___x_1744_);
lean_ctor_set(v___x_1722_, 3, v___y_1739_);
lean_ctor_set(v___x_1722_, 2, v_v_1726_);
lean_ctor_set(v___x_1722_, 1, v_k_1725_);
lean_ctor_set(v___x_1722_, 0, v___x_1737_);
v___x_1746_ = v___x_1722_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v_k_1725_);
lean_ctor_set(v_reuseFailAlloc_1747_, 2, v_v_1726_);
lean_ctor_set(v_reuseFailAlloc_1747_, 3, v___y_1739_);
lean_ctor_set(v_reuseFailAlloc_1747_, 4, v___x_1744_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
return v___x_1746_;
}
}
}
v___jp_1749_:
{
lean_object* v___x_1751_; lean_object* v___x_1753_; 
v___x_1751_ = lean_nat_add(v___x_1736_, v___y_1750_);
lean_dec(v___y_1750_);
lean_dec(v___x_1736_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v_l_1727_);
lean_ctor_set(v___x_1706_, 3, v_tree_1709_);
lean_ctor_set(v___x_1706_, 2, v_v_1711_);
lean_ctor_set(v___x_1706_, 1, v_k_1710_);
lean_ctor_set(v___x_1706_, 0, v___x_1751_);
v___x_1753_ = v___x_1706_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1751_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_k_1710_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v_v_1711_);
lean_ctor_set(v_reuseFailAlloc_1757_, 3, v_tree_1709_);
lean_ctor_set(v_reuseFailAlloc_1757_, 4, v_l_1727_);
v___x_1753_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1754_; 
v___x_1754_ = lean_nat_add(v___x_1703_, v_size_1729_);
if (!lean_is_scalar(v_r_1728_))
{
lean_object* v_size_1755_; 
v_size_1755_ = lean_ctor_get(v_r_1728_, 0);
lean_inc(v_size_1755_);
v___y_1739_ = v___x_1753_;
v___y_1740_ = v___x_1754_;
v___y_1741_ = v_size_1755_;
goto v___jp_1738_;
}
else
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_unsigned_to_nat(0u);
v___y_1739_ = v___x_1753_;
v___y_1740_ = v___x_1754_;
v___y_1741_ = v___x_1756_;
goto v___jp_1738_;
}
}
}
}
}
else
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1770_; 
v___x_1766_ = lean_nat_add(v___x_1703_, v_size_1712_);
v___x_1767_ = lean_nat_add(v___x_1766_, v_size_1698_);
lean_dec(v_size_1698_);
v___x_1768_ = lean_nat_add(v___x_1766_, v_size_1724_);
lean_dec(v___x_1766_);
if (v_isShared_1723_ == 0)
{
lean_ctor_set(v___x_1722_, 4, v_l_1701_);
lean_ctor_set(v___x_1722_, 3, v_tree_1709_);
lean_ctor_set(v___x_1722_, 2, v_v_1711_);
lean_ctor_set(v___x_1722_, 1, v_k_1710_);
lean_ctor_set(v___x_1722_, 0, v___x_1768_);
v___x_1770_ = v___x_1722_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1774_, 1, v_k_1710_);
lean_ctor_set(v_reuseFailAlloc_1774_, 2, v_v_1711_);
lean_ctor_set(v_reuseFailAlloc_1774_, 3, v_tree_1709_);
lean_ctor_set(v_reuseFailAlloc_1774_, 4, v_l_1701_);
v___x_1770_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_object* v___x_1772_; 
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v_r_1702_);
lean_ctor_set(v___x_1706_, 3, v___x_1770_);
lean_ctor_set(v___x_1706_, 2, v_v_1700_);
lean_ctor_set(v___x_1706_, 1, v_k_1699_);
lean_ctor_set(v___x_1706_, 0, v___x_1767_);
v___x_1772_ = v___x_1706_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v___x_1767_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1773_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1773_, 3, v___x_1770_);
lean_ctor_set(v_reuseFailAlloc_1773_, 4, v_r_1702_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
return v___x_1772_;
}
}
}
}
}
}
else
{
lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1834_; 
lean_inc(v_r_1702_);
lean_inc(v_v_1700_);
lean_inc(v_k_1699_);
lean_inc(v_size_1698_);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_r_1684_);
if (v_isSharedCheck_1834_ == 0)
{
lean_object* v_unused_1835_; lean_object* v_unused_1836_; lean_object* v_unused_1837_; lean_object* v_unused_1838_; lean_object* v_unused_1839_; 
v_unused_1835_ = lean_ctor_get(v_r_1684_, 4);
lean_dec(v_unused_1835_);
v_unused_1836_ = lean_ctor_get(v_r_1684_, 3);
lean_dec(v_unused_1836_);
v_unused_1837_ = lean_ctor_get(v_r_1684_, 2);
lean_dec(v_unused_1837_);
v_unused_1838_ = lean_ctor_get(v_r_1684_, 1);
lean_dec(v_unused_1838_);
v_unused_1839_ = lean_ctor_get(v_r_1684_, 0);
lean_dec(v_unused_1839_);
v___x_1782_ = v_r_1684_;
v_isShared_1783_ = v_isSharedCheck_1834_;
goto v_resetjp_1781_;
}
else
{
lean_dec(v_r_1684_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1834_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
if (!lean_is_scalar(v_l_1701_))
{
if (!lean_is_scalar(v_r_1702_))
{
lean_object* v_k_1784_; lean_object* v_v_1785_; lean_object* v_size_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1790_; 
lean_inc(v_tree_1709_);
v_k_1784_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_k_1784_);
v_v_1785_ = lean_ctor_get(v___x_1708_, 1);
lean_inc(v_v_1785_);
lean_dec_ref(v___x_1708_);
v_size_1786_ = lean_ctor_get(v_l_1701_, 0);
v___x_1787_ = lean_nat_add(v___x_1703_, v_size_1698_);
lean_dec(v_size_1698_);
v___x_1788_ = lean_nat_add(v___x_1703_, v_size_1786_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 4, v_l_1701_);
lean_ctor_set(v___x_1782_, 3, v_tree_1709_);
lean_ctor_set(v___x_1782_, 2, v_v_1785_);
lean_ctor_set(v___x_1782_, 1, v_k_1784_);
lean_ctor_set(v___x_1782_, 0, v___x_1788_);
v___x_1790_ = v___x_1782_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1788_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v_k_1784_);
lean_ctor_set(v_reuseFailAlloc_1794_, 2, v_v_1785_);
lean_ctor_set(v_reuseFailAlloc_1794_, 3, v_tree_1709_);
lean_ctor_set(v_reuseFailAlloc_1794_, 4, v_l_1701_);
v___x_1790_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
lean_object* v___x_1792_; 
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v_r_1702_);
lean_ctor_set(v___x_1706_, 3, v___x_1790_);
lean_ctor_set(v___x_1706_, 2, v_v_1700_);
lean_ctor_set(v___x_1706_, 1, v_k_1699_);
lean_ctor_set(v___x_1706_, 0, v___x_1787_);
v___x_1792_ = v___x_1706_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___x_1787_);
lean_ctor_set(v_reuseFailAlloc_1793_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1793_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1793_, 3, v___x_1790_);
lean_ctor_set(v_reuseFailAlloc_1793_, 4, v_r_1702_);
v___x_1792_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
return v___x_1792_;
}
}
}
else
{
lean_object* v_k_1795_; lean_object* v_v_1796_; lean_object* v_k_1797_; lean_object* v_v_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1812_; 
lean_dec(v_size_1698_);
v_k_1795_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_k_1795_);
v_v_1796_ = lean_ctor_get(v___x_1708_, 1);
lean_inc(v_v_1796_);
lean_dec_ref(v___x_1708_);
v_k_1797_ = lean_ctor_get(v_l_1701_, 1);
v_v_1798_ = lean_ctor_get(v_l_1701_, 2);
v_isSharedCheck_1812_ = !lean_is_exclusive(v_l_1701_);
if (v_isSharedCheck_1812_ == 0)
{
lean_object* v_unused_1813_; lean_object* v_unused_1814_; lean_object* v_unused_1815_; 
v_unused_1813_ = lean_ctor_get(v_l_1701_, 4);
lean_dec(v_unused_1813_);
v_unused_1814_ = lean_ctor_get(v_l_1701_, 3);
lean_dec(v_unused_1814_);
v_unused_1815_ = lean_ctor_get(v_l_1701_, 0);
lean_dec(v_unused_1815_);
v___x_1800_ = v_l_1701_;
v_isShared_1801_ = v_isSharedCheck_1812_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_v_1798_);
lean_inc(v_k_1797_);
lean_dec(v_l_1701_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1812_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1802_; lean_object* v___x_1804_; 
v___x_1802_ = lean_unsigned_to_nat(3u);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 4, v_r_1702_);
lean_ctor_set(v___x_1800_, 3, v_r_1702_);
lean_ctor_set(v___x_1800_, 2, v_v_1796_);
lean_ctor_set(v___x_1800_, 1, v_k_1795_);
lean_ctor_set(v___x_1800_, 0, v___x_1703_);
v___x_1804_ = v___x_1800_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1811_, 1, v_k_1795_);
lean_ctor_set(v_reuseFailAlloc_1811_, 2, v_v_1796_);
lean_ctor_set(v_reuseFailAlloc_1811_, 3, v_r_1702_);
lean_ctor_set(v_reuseFailAlloc_1811_, 4, v_r_1702_);
v___x_1804_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1806_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 3, v_r_1702_);
lean_ctor_set(v___x_1782_, 0, v___x_1703_);
v___x_1806_ = v___x_1782_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1810_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1810_, 3, v_r_1702_);
lean_ctor_set(v_reuseFailAlloc_1810_, 4, v_r_1702_);
v___x_1806_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
lean_object* v___x_1808_; 
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v___x_1806_);
lean_ctor_set(v___x_1706_, 3, v___x_1804_);
lean_ctor_set(v___x_1706_, 2, v_v_1798_);
lean_ctor_set(v___x_1706_, 1, v_k_1797_);
lean_ctor_set(v___x_1706_, 0, v___x_1802_);
v___x_1808_ = v___x_1706_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1809_, 1, v_k_1797_);
lean_ctor_set(v_reuseFailAlloc_1809_, 2, v_v_1798_);
lean_ctor_set(v_reuseFailAlloc_1809_, 3, v___x_1804_);
lean_ctor_set(v_reuseFailAlloc_1809_, 4, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1702_))
{
lean_object* v_k_1816_; lean_object* v_v_1817_; lean_object* v___x_1818_; lean_object* v___x_1820_; 
lean_dec(v_size_1698_);
v_k_1816_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_k_1816_);
v_v_1817_ = lean_ctor_get(v___x_1708_, 1);
lean_inc(v_v_1817_);
lean_dec_ref(v___x_1708_);
v___x_1818_ = lean_unsigned_to_nat(3u);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 4, v_l_1701_);
lean_ctor_set(v___x_1782_, 2, v_v_1817_);
lean_ctor_set(v___x_1782_, 1, v_k_1816_);
lean_ctor_set(v___x_1782_, 0, v___x_1703_);
v___x_1820_ = v___x_1782_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_k_1816_);
lean_ctor_set(v_reuseFailAlloc_1824_, 2, v_v_1817_);
lean_ctor_set(v_reuseFailAlloc_1824_, 3, v_l_1701_);
lean_ctor_set(v_reuseFailAlloc_1824_, 4, v_l_1701_);
v___x_1820_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
lean_object* v___x_1822_; 
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v_r_1702_);
lean_ctor_set(v___x_1706_, 3, v___x_1820_);
lean_ctor_set(v___x_1706_, 2, v_v_1700_);
lean_ctor_set(v___x_1706_, 1, v_k_1699_);
lean_ctor_set(v___x_1706_, 0, v___x_1818_);
v___x_1822_ = v___x_1706_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1823_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1823_, 3, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1823_, 4, v_r_1702_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
else
{
lean_object* v_k_1825_; lean_object* v_v_1826_; lean_object* v___x_1828_; 
v_k_1825_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_k_1825_);
v_v_1826_ = lean_ctor_get(v___x_1708_, 1);
lean_inc(v_v_1826_);
lean_dec_ref(v___x_1708_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 3, v_r_1702_);
v___x_1828_ = v___x_1782_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_size_1698_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v_r_1702_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v_r_1702_);
v___x_1828_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
lean_object* v___x_1829_; lean_object* v___x_1831_; 
v___x_1829_ = lean_unsigned_to_nat(2u);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 4, v___x_1828_);
lean_ctor_set(v___x_1706_, 3, v_r_1702_);
lean_ctor_set(v___x_1706_, 2, v_v_1826_);
lean_ctor_set(v___x_1706_, 1, v_k_1825_);
lean_ctor_set(v___x_1706_, 0, v___x_1829_);
v___x_1831_ = v___x_1706_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v_k_1825_);
lean_ctor_set(v_reuseFailAlloc_1832_, 2, v_v_1826_);
lean_ctor_set(v_reuseFailAlloc_1832_, 3, v_r_1702_);
lean_ctor_set(v_reuseFailAlloc_1832_, 4, v___x_1828_);
v___x_1831_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
return v___x_1831_;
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
lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1989_; 
lean_inc(v_r_1702_);
lean_inc(v_v_1700_);
lean_inc(v_k_1699_);
v_isSharedCheck_1989_ = !lean_is_exclusive(v_r_1684_);
if (v_isSharedCheck_1989_ == 0)
{
lean_object* v_unused_1990_; lean_object* v_unused_1991_; lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; 
v_unused_1990_ = lean_ctor_get(v_r_1684_, 4);
lean_dec(v_unused_1990_);
v_unused_1991_ = lean_ctor_get(v_r_1684_, 3);
lean_dec(v_unused_1991_);
v_unused_1992_ = lean_ctor_get(v_r_1684_, 2);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_r_1684_, 1);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v_r_1684_, 0);
lean_dec(v_unused_1994_);
v___x_1847_ = v_r_1684_;
v_isShared_1848_ = v_isSharedCheck_1989_;
goto v_resetjp_1846_;
}
else
{
lean_dec(v_r_1684_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1989_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1849_; lean_object* v_tree_1850_; 
v___x_1849_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1699_, v_v_1700_, v_l_1701_, v_r_1702_);
v_tree_1850_ = lean_ctor_get(v___x_1849_, 2);
if (!lean_is_scalar(v_tree_1850_))
{
lean_object* v_k_1851_; lean_object* v_v_1852_; lean_object* v_size_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; 
lean_inc_ref(v_tree_1850_);
v_k_1851_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_k_1851_);
v_v_1852_ = lean_ctor_get(v___x_1849_, 1);
lean_inc(v_v_1852_);
lean_dec_ref(v___x_1849_);
v_size_1853_ = lean_ctor_get(v_tree_1850_, 0);
v___x_1854_ = lean_unsigned_to_nat(3u);
v___x_1855_ = lean_nat_mul(v___x_1854_, v_size_1853_);
v___x_1856_ = lean_nat_dec_lt(v___x_1855_, v_size_1693_);
lean_dec(v___x_1855_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1860_; 
lean_dec(v_r_1697_);
v___x_1857_ = lean_nat_add(v___x_1703_, v_size_1693_);
v___x_1858_ = lean_nat_add(v___x_1857_, v_size_1853_);
lean_dec(v___x_1857_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v_tree_1850_);
lean_ctor_set(v___x_1847_, 3, v_l_1683_);
lean_ctor_set(v___x_1847_, 2, v_v_1852_);
lean_ctor_set(v___x_1847_, 1, v_k_1851_);
lean_ctor_set(v___x_1847_, 0, v___x_1858_);
v___x_1860_ = v___x_1847_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_k_1851_);
lean_ctor_set(v_reuseFailAlloc_1861_, 2, v_v_1852_);
lean_ctor_set(v_reuseFailAlloc_1861_, 3, v_l_1683_);
lean_ctor_set(v_reuseFailAlloc_1861_, 4, v_tree_1850_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
else
{
lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1918_; 
lean_inc(v_l_1696_);
lean_inc(v_v_1695_);
lean_inc(v_k_1694_);
lean_inc(v_size_1693_);
v_isSharedCheck_1918_ = !lean_is_exclusive(v_l_1683_);
if (v_isSharedCheck_1918_ == 0)
{
lean_object* v_unused_1919_; lean_object* v_unused_1920_; lean_object* v_unused_1921_; lean_object* v_unused_1922_; lean_object* v_unused_1923_; 
v_unused_1919_ = lean_ctor_get(v_l_1683_, 4);
lean_dec(v_unused_1919_);
v_unused_1920_ = lean_ctor_get(v_l_1683_, 3);
lean_dec(v_unused_1920_);
v_unused_1921_ = lean_ctor_get(v_l_1683_, 2);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_l_1683_, 1);
lean_dec(v_unused_1922_);
v_unused_1923_ = lean_ctor_get(v_l_1683_, 0);
lean_dec(v_unused_1923_);
v___x_1863_ = v_l_1683_;
v_isShared_1864_ = v_isSharedCheck_1918_;
goto v_resetjp_1862_;
}
else
{
lean_dec(v_l_1683_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1918_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v_size_1865_; lean_object* v_size_1866_; lean_object* v_k_1867_; lean_object* v_v_1868_; lean_object* v_l_1869_; lean_object* v_r_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; uint8_t v___x_1873_; 
v_size_1865_ = lean_ctor_get(v_l_1696_, 0);
v_size_1866_ = lean_ctor_get(v_r_1697_, 0);
v_k_1867_ = lean_ctor_get(v_r_1697_, 1);
v_v_1868_ = lean_ctor_get(v_r_1697_, 2);
v_l_1869_ = lean_ctor_get(v_r_1697_, 3);
v_r_1870_ = lean_ctor_get(v_r_1697_, 4);
v___x_1871_ = lean_unsigned_to_nat(2u);
v___x_1872_ = lean_nat_mul(v___x_1871_, v_size_1865_);
v___x_1873_ = lean_nat_dec_lt(v_size_1866_, v___x_1872_);
lean_dec(v___x_1872_);
if (v___x_1873_ == 0)
{
lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1902_; 
lean_inc(v_r_1870_);
lean_inc(v_l_1869_);
lean_inc(v_v_1868_);
lean_inc(v_k_1867_);
v_isSharedCheck_1902_ = !lean_is_exclusive(v_r_1697_);
if (v_isSharedCheck_1902_ == 0)
{
lean_object* v_unused_1903_; lean_object* v_unused_1904_; lean_object* v_unused_1905_; lean_object* v_unused_1906_; lean_object* v_unused_1907_; 
v_unused_1903_ = lean_ctor_get(v_r_1697_, 4);
lean_dec(v_unused_1903_);
v_unused_1904_ = lean_ctor_get(v_r_1697_, 3);
lean_dec(v_unused_1904_);
v_unused_1905_ = lean_ctor_get(v_r_1697_, 2);
lean_dec(v_unused_1905_);
v_unused_1906_ = lean_ctor_get(v_r_1697_, 1);
lean_dec(v_unused_1906_);
v_unused_1907_ = lean_ctor_get(v_r_1697_, 0);
lean_dec(v_unused_1907_);
v___x_1875_ = v_r_1697_;
v_isShared_1876_ = v_isSharedCheck_1902_;
goto v_resetjp_1874_;
}
else
{
lean_dec(v_r_1697_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1902_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___x_1890_; lean_object* v___y_1892_; 
v___x_1877_ = lean_nat_add(v___x_1703_, v_size_1693_);
lean_dec(v_size_1693_);
v___x_1878_ = lean_nat_add(v___x_1877_, v_size_1853_);
lean_dec(v___x_1877_);
v___x_1890_ = lean_nat_add(v___x_1703_, v_size_1865_);
if (!lean_is_scalar(v_l_1869_))
{
lean_object* v_size_1900_; 
v_size_1900_ = lean_ctor_get(v_l_1869_, 0);
lean_inc(v_size_1900_);
v___y_1892_ = v_size_1900_;
goto v___jp_1891_;
}
else
{
lean_object* v___x_1901_; 
v___x_1901_ = lean_unsigned_to_nat(0u);
v___y_1892_ = v___x_1901_;
goto v___jp_1891_;
}
v___jp_1879_:
{
lean_object* v___x_1883_; lean_object* v___x_1885_; 
v___x_1883_ = lean_nat_add(v___y_1880_, v___y_1882_);
lean_dec(v___y_1882_);
lean_dec(v___y_1880_);
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 4, v_tree_1850_);
lean_ctor_set(v___x_1875_, 3, v_r_1870_);
lean_ctor_set(v___x_1875_, 2, v_v_1852_);
lean_ctor_set(v___x_1875_, 1, v_k_1851_);
lean_ctor_set(v___x_1875_, 0, v___x_1883_);
v___x_1885_ = v___x_1875_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_1889_, 1, v_k_1851_);
lean_ctor_set(v_reuseFailAlloc_1889_, 2, v_v_1852_);
lean_ctor_set(v_reuseFailAlloc_1889_, 3, v_r_1870_);
lean_ctor_set(v_reuseFailAlloc_1889_, 4, v_tree_1850_);
v___x_1885_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
lean_object* v___x_1887_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v___x_1885_);
lean_ctor_set(v___x_1847_, 3, v___y_1881_);
lean_ctor_set(v___x_1847_, 2, v_v_1868_);
lean_ctor_set(v___x_1847_, 1, v_k_1867_);
lean_ctor_set(v___x_1847_, 0, v___x_1878_);
v___x_1887_ = v___x_1847_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1888_, 1, v_k_1867_);
lean_ctor_set(v_reuseFailAlloc_1888_, 2, v_v_1868_);
lean_ctor_set(v_reuseFailAlloc_1888_, 3, v___y_1881_);
lean_ctor_set(v_reuseFailAlloc_1888_, 4, v___x_1885_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
}
v___jp_1891_:
{
lean_object* v___x_1893_; lean_object* v___x_1895_; 
v___x_1893_ = lean_nat_add(v___x_1890_, v___y_1892_);
lean_dec(v___y_1892_);
lean_dec(v___x_1890_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 4, v_l_1869_);
lean_ctor_set(v___x_1863_, 0, v___x_1893_);
v___x_1895_ = v___x_1863_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1893_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1899_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1899_, 3, v_l_1696_);
lean_ctor_set(v_reuseFailAlloc_1899_, 4, v_l_1869_);
v___x_1895_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
lean_object* v___x_1896_; 
v___x_1896_ = lean_nat_add(v___x_1703_, v_size_1853_);
if (!lean_is_scalar(v_r_1870_))
{
lean_object* v_size_1897_; 
v_size_1897_ = lean_ctor_get(v_r_1870_, 0);
lean_inc(v_size_1897_);
v___y_1880_ = v___x_1896_;
v___y_1881_ = v___x_1895_;
v___y_1882_ = v_size_1897_;
goto v___jp_1879_;
}
else
{
lean_object* v___x_1898_; 
v___x_1898_ = lean_unsigned_to_nat(0u);
v___y_1880_ = v___x_1896_;
v___y_1881_ = v___x_1895_;
v___y_1882_ = v___x_1898_;
goto v___jp_1879_;
}
}
}
}
}
else
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1913_; 
v___x_1908_ = lean_nat_add(v___x_1703_, v_size_1693_);
lean_dec(v_size_1693_);
v___x_1909_ = lean_nat_add(v___x_1908_, v_size_1853_);
lean_dec(v___x_1908_);
v___x_1910_ = lean_nat_add(v___x_1703_, v_size_1853_);
v___x_1911_ = lean_nat_add(v___x_1910_, v_size_1866_);
lean_dec(v___x_1910_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v_tree_1850_);
lean_ctor_set(v___x_1847_, 3, v_r_1697_);
lean_ctor_set(v___x_1847_, 2, v_v_1852_);
lean_ctor_set(v___x_1847_, 1, v_k_1851_);
lean_ctor_set(v___x_1847_, 0, v___x_1911_);
v___x_1913_ = v___x_1847_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v___x_1911_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_k_1851_);
lean_ctor_set(v_reuseFailAlloc_1917_, 2, v_v_1852_);
lean_ctor_set(v_reuseFailAlloc_1917_, 3, v_r_1697_);
lean_ctor_set(v_reuseFailAlloc_1917_, 4, v_tree_1850_);
v___x_1913_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
lean_object* v___x_1915_; 
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 4, v___x_1913_);
lean_ctor_set(v___x_1863_, 0, v___x_1909_);
v___x_1915_ = v___x_1863_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v___x_1909_);
lean_ctor_set(v_reuseFailAlloc_1916_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1916_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1916_, 3, v_l_1696_);
lean_ctor_set(v_reuseFailAlloc_1916_, 4, v___x_1913_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
return v___x_1915_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1696_))
{
lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1947_; 
lean_inc_ref(v_l_1696_);
lean_inc(v_v_1695_);
lean_inc(v_k_1694_);
lean_inc(v_size_1693_);
v_isSharedCheck_1947_ = !lean_is_exclusive(v_l_1683_);
if (v_isSharedCheck_1947_ == 0)
{
lean_object* v_unused_1948_; lean_object* v_unused_1949_; lean_object* v_unused_1950_; lean_object* v_unused_1951_; lean_object* v_unused_1952_; 
v_unused_1948_ = lean_ctor_get(v_l_1683_, 4);
lean_dec(v_unused_1948_);
v_unused_1949_ = lean_ctor_get(v_l_1683_, 3);
lean_dec(v_unused_1949_);
v_unused_1950_ = lean_ctor_get(v_l_1683_, 2);
lean_dec(v_unused_1950_);
v_unused_1951_ = lean_ctor_get(v_l_1683_, 1);
lean_dec(v_unused_1951_);
v_unused_1952_ = lean_ctor_get(v_l_1683_, 0);
lean_dec(v_unused_1952_);
v___x_1925_ = v_l_1683_;
v_isShared_1926_ = v_isSharedCheck_1947_;
goto v_resetjp_1924_;
}
else
{
lean_dec(v_l_1683_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1947_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
if (!lean_is_scalar(v_r_1697_))
{
lean_object* v_k_1927_; lean_object* v_v_1928_; lean_object* v_size_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1933_; 
lean_inc(v_tree_1850_);
v_k_1927_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_k_1927_);
v_v_1928_ = lean_ctor_get(v___x_1849_, 1);
lean_inc(v_v_1928_);
lean_dec_ref(v___x_1849_);
v_size_1929_ = lean_ctor_get(v_r_1697_, 0);
v___x_1930_ = lean_nat_add(v___x_1703_, v_size_1693_);
lean_dec(v_size_1693_);
v___x_1931_ = lean_nat_add(v___x_1703_, v_size_1929_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v_tree_1850_);
lean_ctor_set(v___x_1847_, 3, v_r_1697_);
lean_ctor_set(v___x_1847_, 2, v_v_1928_);
lean_ctor_set(v___x_1847_, 1, v_k_1927_);
lean_ctor_set(v___x_1847_, 0, v___x_1931_);
v___x_1933_ = v___x_1847_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v___x_1931_);
lean_ctor_set(v_reuseFailAlloc_1937_, 1, v_k_1927_);
lean_ctor_set(v_reuseFailAlloc_1937_, 2, v_v_1928_);
lean_ctor_set(v_reuseFailAlloc_1937_, 3, v_r_1697_);
lean_ctor_set(v_reuseFailAlloc_1937_, 4, v_tree_1850_);
v___x_1933_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
lean_object* v___x_1935_; 
if (v_isShared_1926_ == 0)
{
lean_ctor_set(v___x_1925_, 4, v___x_1933_);
lean_ctor_set(v___x_1925_, 0, v___x_1930_);
v___x_1935_ = v___x_1925_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v___x_1930_);
lean_ctor_set(v_reuseFailAlloc_1936_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1936_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1936_, 3, v_l_1696_);
lean_ctor_set(v_reuseFailAlloc_1936_, 4, v___x_1933_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
else
{
lean_object* v_k_1938_; lean_object* v_v_1939_; lean_object* v___x_1940_; lean_object* v___x_1942_; 
lean_dec(v_size_1693_);
v_k_1938_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_k_1938_);
v_v_1939_ = lean_ctor_get(v___x_1849_, 1);
lean_inc(v_v_1939_);
lean_dec_ref(v___x_1849_);
v___x_1940_ = lean_unsigned_to_nat(3u);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v_r_1697_);
lean_ctor_set(v___x_1847_, 3, v_r_1697_);
lean_ctor_set(v___x_1847_, 2, v_v_1939_);
lean_ctor_set(v___x_1847_, 1, v_k_1938_);
lean_ctor_set(v___x_1847_, 0, v___x_1703_);
v___x_1942_ = v___x_1847_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v_k_1938_);
lean_ctor_set(v_reuseFailAlloc_1946_, 2, v_v_1939_);
lean_ctor_set(v_reuseFailAlloc_1946_, 3, v_r_1697_);
lean_ctor_set(v_reuseFailAlloc_1946_, 4, v_r_1697_);
v___x_1942_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
lean_object* v___x_1944_; 
if (v_isShared_1926_ == 0)
{
lean_ctor_set(v___x_1925_, 4, v___x_1942_);
lean_ctor_set(v___x_1925_, 0, v___x_1940_);
v___x_1944_ = v___x_1925_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v___x_1940_);
lean_ctor_set(v_reuseFailAlloc_1945_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1945_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1945_, 3, v_l_1696_);
lean_ctor_set(v_reuseFailAlloc_1945_, 4, v___x_1942_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1697_))
{
lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1977_; 
lean_inc(v_l_1696_);
lean_inc(v_v_1695_);
lean_inc(v_k_1694_);
v_isSharedCheck_1977_ = !lean_is_exclusive(v_l_1683_);
if (v_isSharedCheck_1977_ == 0)
{
lean_object* v_unused_1978_; lean_object* v_unused_1979_; lean_object* v_unused_1980_; lean_object* v_unused_1981_; lean_object* v_unused_1982_; 
v_unused_1978_ = lean_ctor_get(v_l_1683_, 4);
lean_dec(v_unused_1978_);
v_unused_1979_ = lean_ctor_get(v_l_1683_, 3);
lean_dec(v_unused_1979_);
v_unused_1980_ = lean_ctor_get(v_l_1683_, 2);
lean_dec(v_unused_1980_);
v_unused_1981_ = lean_ctor_get(v_l_1683_, 1);
lean_dec(v_unused_1981_);
v_unused_1982_ = lean_ctor_get(v_l_1683_, 0);
lean_dec(v_unused_1982_);
v___x_1954_ = v_l_1683_;
v_isShared_1955_ = v_isSharedCheck_1977_;
goto v_resetjp_1953_;
}
else
{
lean_dec(v_l_1683_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1977_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v_k_1956_; lean_object* v_v_1957_; lean_object* v_k_1958_; lean_object* v_v_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1973_; 
v_k_1956_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_k_1956_);
v_v_1957_ = lean_ctor_get(v___x_1849_, 1);
lean_inc(v_v_1957_);
lean_dec_ref(v___x_1849_);
v_k_1958_ = lean_ctor_get(v_r_1697_, 1);
v_v_1959_ = lean_ctor_get(v_r_1697_, 2);
v_isSharedCheck_1973_ = !lean_is_exclusive(v_r_1697_);
if (v_isSharedCheck_1973_ == 0)
{
lean_object* v_unused_1974_; lean_object* v_unused_1975_; lean_object* v_unused_1976_; 
v_unused_1974_ = lean_ctor_get(v_r_1697_, 4);
lean_dec(v_unused_1974_);
v_unused_1975_ = lean_ctor_get(v_r_1697_, 3);
lean_dec(v_unused_1975_);
v_unused_1976_ = lean_ctor_get(v_r_1697_, 0);
lean_dec(v_unused_1976_);
v___x_1961_ = v_r_1697_;
v_isShared_1962_ = v_isSharedCheck_1973_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_v_1959_);
lean_inc(v_k_1958_);
lean_dec(v_r_1697_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1973_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v___x_1963_; lean_object* v___x_1965_; 
v___x_1963_ = lean_unsigned_to_nat(3u);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 4, v_l_1696_);
lean_ctor_set(v___x_1961_, 3, v_l_1696_);
lean_ctor_set(v___x_1961_, 2, v_v_1695_);
lean_ctor_set(v___x_1961_, 1, v_k_1694_);
lean_ctor_set(v___x_1961_, 0, v___x_1703_);
v___x_1965_ = v___x_1961_;
goto v_reusejp_1964_;
}
else
{
lean_object* v_reuseFailAlloc_1972_; 
v_reuseFailAlloc_1972_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1972_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1972_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1972_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1972_, 3, v_l_1696_);
lean_ctor_set(v_reuseFailAlloc_1972_, 4, v_l_1696_);
v___x_1965_ = v_reuseFailAlloc_1972_;
goto v_reusejp_1964_;
}
v_reusejp_1964_:
{
lean_object* v___x_1967_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v_l_1696_);
lean_ctor_set(v___x_1847_, 3, v_l_1696_);
lean_ctor_set(v___x_1847_, 2, v_v_1957_);
lean_ctor_set(v___x_1847_, 1, v_k_1956_);
lean_ctor_set(v___x_1847_, 0, v___x_1703_);
v___x_1967_ = v___x_1847_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v_k_1956_);
lean_ctor_set(v_reuseFailAlloc_1971_, 2, v_v_1957_);
lean_ctor_set(v_reuseFailAlloc_1971_, 3, v_l_1696_);
lean_ctor_set(v_reuseFailAlloc_1971_, 4, v_l_1696_);
v___x_1967_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
lean_object* v___x_1969_; 
if (v_isShared_1955_ == 0)
{
lean_ctor_set(v___x_1954_, 4, v___x_1967_);
lean_ctor_set(v___x_1954_, 3, v___x_1965_);
lean_ctor_set(v___x_1954_, 2, v_v_1959_);
lean_ctor_set(v___x_1954_, 1, v_k_1958_);
lean_ctor_set(v___x_1954_, 0, v___x_1963_);
v___x_1969_ = v___x_1954_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1963_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v_k_1958_);
lean_ctor_set(v_reuseFailAlloc_1970_, 2, v_v_1959_);
lean_ctor_set(v_reuseFailAlloc_1970_, 3, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_1970_, 4, v___x_1967_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
}
}
else
{
lean_object* v_k_1983_; lean_object* v_v_1984_; lean_object* v___x_1985_; lean_object* v___x_1987_; 
v_k_1983_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_k_1983_);
v_v_1984_ = lean_ctor_get(v___x_1849_, 1);
lean_inc(v_v_1984_);
lean_dec_ref(v___x_1849_);
v___x_1985_ = lean_unsigned_to_nat(2u);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v_r_1697_);
lean_ctor_set(v___x_1847_, 3, v_l_1683_);
lean_ctor_set(v___x_1847_, 2, v_v_1984_);
lean_ctor_set(v___x_1847_, 1, v_k_1983_);
lean_ctor_set(v___x_1847_, 0, v___x_1985_);
v___x_1987_ = v___x_1847_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1985_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v_k_1983_);
lean_ctor_set(v_reuseFailAlloc_1988_, 2, v_v_1984_);
lean_ctor_set(v_reuseFailAlloc_1988_, 3, v_l_1683_);
lean_ctor_set(v_reuseFailAlloc_1988_, 4, v_r_1697_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
}
}
}
else
{
return v_l_1683_;
}
}
else
{
return v_r_1684_;
}
}
}
case 2:
{
lean_object* v_impl_1999_; lean_object* v___x_2000_; 
lean_del_object(v___x_1686_);
lean_dec(v_size_1680_);
v_impl_1999_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg(v___x_1677_, v_k_1678_, v_r_1684_);
v___x_2000_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1681_, v_v_1682_, v_l_1683_, v_impl_1999_);
return v___x_2000_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_2002_; lean_object* v___x_2003_; 
v___x_2002_ = lean_box(0);
v___x_2003_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg___lam__0(v___x_1677_, v___x_2002_);
if (!lean_is_scalar(v___x_2003_))
{
lean_object* v_val_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; 
v_val_2004_ = lean_ctor_get(v___x_2003_, 0);
lean_inc(v_val_2004_);
lean_dec_ref_known(v___x_2003_, 1);
v___x_2005_ = lean_unsigned_to_nat(1u);
v___x_2006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2005_);
lean_ctor_set(v___x_2006_, 1, v_k_1678_);
lean_ctor_set(v___x_2006_, 2, v_val_2004_);
lean_ctor_set(v___x_2006_, 3, v_t_1679_);
lean_ctor_set(v___x_2006_, 4, v_t_1679_);
return v___x_2006_;
}
else
{
lean_dec(v_k_1678_);
return v_t_1679_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2007_, lean_object* v_k_2008_, uint8_t v_miss_2009_, size_t v_i_2010_){
_start:
{
size_t v___x_2011_; uint8_t v___x_2012_; 
v___x_2011_ = lean_array_size(v_keys_2007_);
v___x_2012_ = lean_usize_dec_lt(v_i_2010_, v___x_2011_);
if (v___x_2012_ == 0)
{
return v_miss_2009_;
}
else
{
lean_object* v_key_2013_; uint8_t v___x_2014_; 
v_key_2013_ = lean_array_uget_borrowed(v_keys_2007_, v_i_2010_);
v___x_2014_ = lean_name_eq(v_k_2008_, v_key_2013_);
if (v___x_2014_ == 0)
{
size_t v___x_2015_; size_t v___x_2016_; 
v___x_2015_ = ((size_t)1ULL);
v___x_2016_ = lean_usize_add(v_i_2010_, v___x_2015_);
v_i_2010_ = v___x_2016_;
goto _start;
}
else
{
return v___x_2014_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2018_, lean_object* v_k_2019_, lean_object* v_miss_2020_, lean_object* v_i_2021_){
_start:
{
uint8_t v_miss_boxed_2022_; size_t v_i_boxed_2023_; uint8_t v_res_2024_; lean_object* v_r_2025_; 
v_miss_boxed_2022_ = lean_unbox(v_miss_2020_);
v_i_boxed_2023_ = lean_unbox_usize(v_i_2021_);
lean_dec(v_i_2021_);
v_res_2024_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg(v_keys_2018_, v_k_2019_, v_miss_boxed_2022_, v_i_boxed_2023_);
lean_dec(v_k_2019_);
lean_dec_ref(v_keys_2018_);
v_r_2025_ = lean_box(v_res_2024_);
return v_r_2025_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg(lean_object* v_x_2026_, size_t v_x_2027_, lean_object* v_x_2028_){
_start:
{
if (lean_ptr_tag(v_x_2026_) == 0)
{
lean_object* v_es_2029_; lean_object* v___x_2030_; size_t v___x_2031_; size_t v___x_2032_; lean_object* v_j_2033_; lean_object* v___x_2034_; 
v_es_2029_ = lean_ctor_get(v_x_2026_, 0);
v___x_2030_ = lean_box(2);
v___x_2031_ = ((size_t)31ULL);
v___x_2032_ = lean_usize_land(v_x_2027_, v___x_2031_);
v_j_2033_ = lean_usize_to_nat(v___x_2032_);
v___x_2034_ = lean_array_get_borrowed(v___x_2030_, v_es_2029_, v_j_2033_);
lean_dec(v_j_2033_);
switch(lean_obj_tag(v___x_2034_))
{
case 0:
{
lean_object* v_key_2035_; uint8_t v___x_2036_; 
v_key_2035_ = lean_ctor_get(v___x_2034_, 0);
v___x_2036_ = lean_name_eq(v_x_2028_, v_key_2035_);
return v___x_2036_;
}
case 1:
{
lean_object* v_node_2037_; size_t v___x_2038_; size_t v___x_2039_; 
v_node_2037_ = lean_ctor_get(v___x_2034_, 0);
v___x_2038_ = ((size_t)5ULL);
v___x_2039_ = lean_usize_shift_right(v_x_2027_, v___x_2038_);
v_x_2026_ = v_node_2037_;
v_x_2027_ = v___x_2039_;
goto _start;
}
case 2:
{
uint8_t v___x_2041_; 
v___x_2041_ = 0;
return v___x_2041_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2042_; uint8_t v___x_2043_; size_t v_i_2044_; uint8_t v___x_2045_; 
v_ks_2042_ = lean_ctor_get(v_x_2026_, 0);
v___x_2043_ = 0;
v_i_2044_ = ((size_t)0ULL);
v___x_2045_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg(v_ks_2042_, v_x_2028_, v___x_2043_, v_i_2044_);
return v___x_2045_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg___boxed(lean_object* v_x_2046_, lean_object* v_x_2047_, lean_object* v_x_2048_){
_start:
{
size_t v_x_2514__boxed_2049_; uint8_t v_res_2050_; lean_object* v_r_2051_; 
v_x_2514__boxed_2049_ = lean_unbox_usize(v_x_2047_);
lean_dec(v_x_2047_);
v_res_2050_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg(v_x_2046_, v_x_2514__boxed_2049_, v_x_2048_);
lean_dec(v_x_2048_);
lean_dec_ref(v_x_2046_);
v_r_2051_ = lean_box(v_res_2050_);
return v_r_2051_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg(lean_object* v_x_2052_, lean_object* v_x_2053_){
_start:
{
uint64_t v___y_2055_; 
if (lean_obj_tag(v_x_2053_) == 0)
{
uint64_t v___x_2058_; 
v___x_2058_ = 1723ULL;
v___y_2055_ = v___x_2058_;
goto v___jp_2054_;
}
else
{
uint64_t v_hash_2059_; 
v_hash_2059_ = lean_ctor_get_uint64(v_x_2053_, sizeof(void*)*2);
v___y_2055_ = v_hash_2059_;
goto v___jp_2054_;
}
v___jp_2054_:
{
size_t v___x_2056_; uint8_t v___x_2057_; 
v___x_2056_ = lean_uint64_to_usize(v___y_2055_);
v___x_2057_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg(v_x_2052_, v___x_2056_, v_x_2053_);
return v___x_2057_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg___boxed(lean_object* v_x_2060_, lean_object* v_x_2061_){
_start:
{
uint8_t v_res_2062_; lean_object* v_r_2063_; 
v_res_2062_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg(v_x_2060_, v_x_2061_);
lean_dec(v_x_2061_);
lean_dec_ref(v_x_2060_);
v_r_2063_ = lean_box(v_res_2062_);
return v_r_2063_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___lam__0(lean_object* v_tactics_2064_, lean_object* v_a_2065_, uint8_t v___x_2066_, lean_object* v_x_2067_, lean_object* v_____s_2068_){
_start:
{
lean_object* v_fst_2069_; lean_object* v_kinds_2070_; uint8_t v___x_2071_; 
v_fst_2069_ = lean_ctor_get(v_x_2067_, 0);
lean_inc(v_fst_2069_);
lean_dec_ref(v_x_2067_);
v_kinds_2070_ = lean_ctor_get(v_tactics_2064_, 1);
v___x_2071_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg(v_kinds_2070_, v_fst_2069_);
if (v___x_2071_ == 0)
{
lean_object* v___x_2072_; 
lean_dec(v_fst_2069_);
lean_dec(v_a_2065_);
v___x_2072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2072_, 0, v_____s_2068_);
return v___x_2072_;
}
else
{
lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2073_ = l_Lean_Name_toString(v_a_2065_, v___x_2066_);
v___x_2074_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg(v___x_2073_, v_fst_2069_, v_____s_2068_);
v___x_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
return v___x_2075_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___lam__0___boxed(lean_object* v_tactics_2076_, lean_object* v_a_2077_, lean_object* v___x_2078_, lean_object* v_x_2079_, lean_object* v_____s_2080_){
_start:
{
uint8_t v___x_2570__boxed_2081_; lean_object* v_res_2082_; 
v___x_2570__boxed_2081_ = lean_unbox(v___x_2078_);
v_res_2082_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___lam__0(v_tactics_2076_, v_a_2077_, v___x_2570__boxed_2081_, v_x_2079_, v_____s_2080_);
lean_dec_ref(v_tactics_2076_);
return v_res_2082_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg(lean_object* v_f_2083_, lean_object* v_keys_2084_, lean_object* v_vals_2085_, lean_object* v_i_2086_, lean_object* v_acc_2087_){
_start:
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = lean_array_get_size(v_keys_2084_);
v___x_2089_ = lean_nat_dec_lt(v_i_2086_, v___x_2088_);
if (v___x_2089_ == 0)
{
uint8_t v_tag_2090_; 
lean_dec(v_i_2086_);
lean_dec_ref(v_f_2083_);
v_tag_2090_ = 1;
struct lean_results_1 _res = {v_acc_2087_, v_tag_2090_};
return _res;
}
else
{
lean_object* v_k_2091_; lean_object* v_v_2092_; lean_object* v___x_2093_; 
v_k_2091_ = lean_array_fget_borrowed(v_keys_2084_, v_i_2086_);
v_v_2092_ = lean_array_fget_borrowed(v_vals_2085_, v_i_2086_);
lean_inc_ref(v_f_2083_);
lean_inc(v_v_2092_);
lean_inc(v_k_2091_);
v___x_2093_ = lean_apply_3(v_f_2083_, v_acc_2087_, v_k_2091_, v_v_2092_);
if (lean_ptr_tag(v___x_2093_) == 0)
{
lean_dec(v_i_2086_);
lean_dec_ref(v_f_2083_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2093_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2093_);
lean_dec_ref(v___x_2093_);
return _res;
}
else
{
lean_object* v_a_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v_a_2094_ = lean_ctor_get(v___x_2093_, 0);
lean_inc(v_a_2094_);
lean_dec_ref_known(v___x_2093_, 1);
v___x_2095_ = lean_unsigned_to_nat(1u);
v___x_2096_ = lean_nat_add(v_i_2086_, v___x_2095_);
lean_dec(v_i_2086_);
v_i_2086_ = v___x_2096_;
v_acc_2087_ = v_a_2094_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_f_2099_, lean_object* v_keys_2100_, lean_object* v_vals_2101_, lean_object* v_i_2102_, lean_object* v_acc_2103_){
_start:
{
lean_object* v_res_2104_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg(v_f_2099_, v_keys_2100_, v_vals_2101_, v_i_2102_, v_acc_2103_);
v_res_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2104_, 0, _res.v0);
}
lean_dec_ref(v_vals_2101_);
lean_dec_ref(v_keys_2100_);
return v_res_2104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg(lean_object* v_f_2105_, lean_object* v_as_2106_, size_t v_i_2107_, size_t v_stop_2108_, lean_object* v_b_2109_){
_start:
{
lean_object* v_a_2111_; lean_object* v___y_2117_; uint8_t v___x_2119_; 
v___x_2119_ = lean_usize_dec_eq(v_i_2107_, v_stop_2108_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; 
v___x_2120_ = lean_array_uget_borrowed(v_as_2106_, v_i_2107_);
switch(lean_obj_tag(v___x_2120_))
{
case 0:
{
lean_object* v_key_2121_; lean_object* v_val_2122_; lean_object* v___x_2123_; 
v_key_2121_ = lean_ctor_get(v___x_2120_, 0);
v_val_2122_ = lean_ctor_get(v___x_2120_, 1);
lean_inc_ref(v_f_2105_);
lean_inc(v_val_2122_);
lean_inc(v_key_2121_);
v___x_2123_ = lean_apply_3(v_f_2105_, v_b_2109_, v_key_2121_, v_val_2122_);
v___y_2117_ = v___x_2123_;
goto v___jp_2116_;
}
case 1:
{
lean_object* v_node_2124_; lean_object* v___x_2125_; 
v_node_2124_ = lean_ctor_get(v___x_2120_, 0);
lean_inc_ref(v_f_2105_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(v_f_2105_, v_node_2124_, v_b_2109_);
v___x_2125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2125_, 0, _res.v0);
}
v___y_2117_ = v___x_2125_;
goto v___jp_2116_;
}
case 2:
{
v_a_2111_ = v_b_2109_;
goto v___jp_2110_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2126_; 
lean_dec_ref(v_f_2105_);
v_tag_2126_ = 1;
struct lean_results_1 _res = {v_b_2109_, v_tag_2126_};
return _res;
}
v___jp_2110_:
{
size_t v___x_2112_; size_t v___x_2113_; 
v___x_2112_ = ((size_t)1ULL);
v___x_2113_ = lean_usize_add(v_i_2107_, v___x_2112_);
v_i_2107_ = v___x_2113_;
v_b_2109_ = v_a_2111_;
goto _start;
}
v___jp_2116_:
{
if (lean_ptr_tag(v___y_2117_) == 0)
{
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2117_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2117_);
lean_dec_ref(v___y_2117_);
return _res;
}
else
{
lean_object* v_a_2118_; 
v_a_2118_ = lean_ctor_get(v___y_2117_, 0);
lean_inc(v_a_2118_);
lean_dec_ref_known(v___y_2117_, 1);
v_a_2111_ = v_a_2118_;
goto v___jp_2110_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(lean_object* v_f_2127_, lean_object* v_x_2128_, lean_object* v_x_2129_){
_start:
{
if (lean_ptr_tag(v_x_2128_) == 0)
{
lean_object* v_es_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; uint8_t v___x_2133_; 
v_es_2130_ = lean_ctor_get(v_x_2128_, 0);
v___x_2131_ = lean_unsigned_to_nat(0u);
v___x_2132_ = lean_array_get_size(v_es_2130_);
v___x_2133_ = lean_nat_dec_lt(v___x_2131_, v___x_2132_);
if (v___x_2133_ == 0)
{
uint8_t v_tag_2134_; 
lean_dec_ref(v_f_2127_);
v_tag_2134_ = 1;
struct lean_results_1 _res = {v_x_2129_, v_tag_2134_};
return _res;
}
else
{
size_t v___x_2135_; size_t v___x_2136_; 
v___x_2135_ = ((size_t)0ULL);
v___x_2136_ = lean_usize_of_nat(v___x_2132_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg(v_f_2127_, v_es_2130_, v___x_2135_, v___x_2136_, v_x_2129_);
}
}
else
{
lean_object* v_ks_2139_; lean_object* v_vs_2140_; lean_object* v___x_2141_; 
v_ks_2139_ = lean_ctor_get(v_x_2128_, 0);
v_vs_2140_ = lean_ctor_get(v_x_2128_, 1);
v___x_2141_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg(v_f_2127_, v_ks_2139_, v_vs_2140_, v___x_2141_, v_x_2129_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_f_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_){
_start:
{
lean_object* v_res_2147_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(v_f_2144_, v_x_2145_, v_x_2146_);
v_res_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2147_, 0, _res.v0);
}
lean_dec_ref(v_x_2145_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_f_2148_, lean_object* v_as_2149_, lean_object* v_i_2150_, lean_object* v_stop_2151_, lean_object* v_b_2152_){
_start:
{
size_t v_i_boxed_2153_; size_t v_stop_boxed_2154_; lean_object* v_res_2155_; 
v_i_boxed_2153_ = lean_unbox_usize(v_i_2150_);
lean_dec(v_i_2150_);
v_stop_boxed_2154_ = lean_unbox_usize(v_stop_2151_);
lean_dec(v_stop_2151_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg(v_f_2148_, v_as_2149_, v_i_boxed_2153_, v_stop_boxed_2154_, v_b_2152_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec_ref(v_as_2149_);
return v_res_2155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___lam__0(lean_object* v_f_2156_, lean_object* v_s_2157_, lean_object* v_a_2158_, lean_object* v_b_2159_){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2160_, 0, v_a_2158_);
lean_ctor_set(v___x_2160_, 1, v_b_2159_);
v___x_2161_ = lean_apply_2(v_f_2156_, v___x_2160_, v_s_2157_);
if (lean_ptr_tag(v___x_2161_) == 0)
{
lean_object* v_a_2162_; uint8_t v_tag_2163_; 
v_a_2162_ = lean_ctor_get(v___x_2161_, 0);
lean_inc(v_a_2162_);
lean_dec_ref_known(v___x_2161_, 1);
v_tag_2163_ = 0;
struct lean_results_1 _res = {v_a_2162_, v_tag_2163_};
return _res;
}
else
{
lean_object* v_a_2164_; uint8_t v_tag_2165_; 
v_a_2164_ = lean_ctor_get(v___x_2161_, 0);
lean_inc(v_a_2164_);
lean_dec_ref_known(v___x_2161_, 1);
v_tag_2165_ = 1;
struct lean_results_1 _res = {v_a_2164_, v_tag_2165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___lam__0___boxed(lean_object* v_f_2166_, lean_object* v_s_2167_, lean_object* v_a_2168_, lean_object* v_b_2169_){
_start:
{
lean_object* v_res_2170_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___lam__0(v_f_2166_, v_s_2167_, v_a_2168_, v_b_2169_);
v_res_2170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2170_, 0, _res.v0);
}
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg(lean_object* v_map_2171_, lean_object* v_init_2172_, lean_object* v_f_2173_){
_start:
{
lean_object* v___f_2174_; lean_object* v___y_2175_; uint8_t v___y_2176_; 
v___f_2174_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2174_, 0, v_f_2173_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(v___f_2174_, v_map_2171_, v_init_2172_);
v___y_2175_ = _res.v0;
v___y_2176_ = _res.v1;
}
return v___y_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg___boxed(lean_object* v_map_2177_, lean_object* v_init_2178_, lean_object* v_f_2179_){
_start:
{
lean_object* v_res_2180_; 
v_res_2180_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg(v_map_2177_, v_init_2178_, v_f_2179_);
lean_dec_ref(v_map_2177_);
return v_res_2180_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0);
v___x_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2182_, 0, v___x_2181_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg(lean_object* v_tactics_2183_, lean_object* v_a_2184_, uint8_t v___x_2185_, lean_object* v_as_x27_2186_, lean_object* v_b_2187_){
_start:
{
if (!lean_is_scalar(v_as_x27_2186_))
{
lean_object* v_head_2188_; lean_object* v_fst_2189_; lean_object* v_info_2190_; lean_object* v_tail_2191_; lean_object* v_collectKinds_2192_; lean_object* v___x_2193_; lean_object* v___f_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; 
v_head_2188_ = lean_ctor_get(v_as_x27_2186_, 0);
v_fst_2189_ = lean_ctor_get(v_head_2188_, 0);
v_info_2190_ = lean_ctor_get(v_fst_2189_, 0);
v_tail_2191_ = lean_ctor_get(v_as_x27_2186_, 1);
v_collectKinds_2192_ = lean_ctor_get(v_info_2190_, 1);
v___x_2193_ = lean_box(v___x_2185_);
lean_inc(v_a_2184_);
lean_inc_ref(v_tactics_2183_);
v___f_2194_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_2194_, 0, v_tactics_2183_);
lean_closure_set(v___f_2194_, 1, v_a_2184_);
lean_closure_set(v___f_2194_, 2, v___x_2193_);
v___x_2195_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___closed__0, &l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___closed__0);
lean_inc_ref(v_collectKinds_2192_);
v___x_2196_ = lean_apply_1(v_collectKinds_2192_, v___x_2195_);
v___x_2197_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg(v___x_2196_, v_b_2187_, v___f_2194_);
lean_dec_ref(v___x_2196_);
v_as_x27_2186_ = v_tail_2191_;
v_b_2187_ = v___x_2197_;
goto _start;
}
else
{
lean_dec(v_a_2184_);
lean_dec_ref(v_tactics_2183_);
return v_b_2187_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg___boxed(lean_object* v_tactics_2199_, lean_object* v_a_2200_, lean_object* v___x_2201_, lean_object* v_as_x27_2202_, lean_object* v_b_2203_){
_start:
{
uint8_t v___x_2717__boxed_2204_; lean_object* v_res_2205_; 
v___x_2717__boxed_2204_ = lean_unbox(v___x_2201_);
v_res_2205_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg(v_tactics_2199_, v_a_2200_, v___x_2717__boxed_2204_, v_as_x27_2202_, v_b_2203_);
lean_dec(v_as_x27_2202_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4(lean_object* v_tactics_2208_, lean_object* v_init_2209_, lean_object* v_x_2210_){
_start:
{
if (!lean_is_scalar(v_x_2210_))
{
lean_object* v_k_2211_; lean_object* v_v_2212_; lean_object* v_l_2213_; lean_object* v_r_2214_; lean_object* v___x_2215_; lean_object* v_a_2216_; lean_object* v___x_2217_; uint8_t v___x_2218_; 
v_k_2211_ = lean_ctor_get(v_x_2210_, 1);
lean_inc(v_k_2211_);
v_v_2212_ = lean_ctor_get(v_x_2210_, 2);
lean_inc(v_v_2212_);
v_l_2213_ = lean_ctor_get(v_x_2210_, 3);
lean_inc(v_l_2213_);
v_r_2214_ = lean_ctor_get(v_x_2210_, 4);
lean_inc(v_r_2214_);
lean_dec_ref_known(v_x_2210_, 5);
lean_inc_ref(v_tactics_2208_);
v___x_2215_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4(v_tactics_2208_, v_init_2209_, v_l_2213_);
v_a_2216_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_a_2216_);
lean_dec_ref(v___x_2215_);
v___x_2217_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4___closed__0));
v___x_2218_ = lean_name_eq(v_k_2211_, v___x_2217_);
if (v___x_2218_ == 0)
{
lean_object* v___x_2219_; 
lean_inc_ref(v_tactics_2208_);
v___x_2219_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg(v_tactics_2208_, v_k_2211_, v___x_2218_, v_v_2212_, v_a_2216_);
lean_dec(v_v_2212_);
v_init_2209_ = v___x_2219_;
v_x_2210_ = v_r_2214_;
goto _start;
}
else
{
lean_dec(v_v_2212_);
lean_dec(v_k_2211_);
v_init_2209_ = v_a_2216_;
v_x_2210_ = v_r_2214_;
goto _start;
}
}
else
{
lean_object* v___x_2222_; 
lean_dec_ref(v_tactics_2208_);
v___x_2222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2222_, 0, v_init_2209_);
return v___x_2222_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(lean_object* v_tactics_2223_, lean_object* v_table_2224_, lean_object* v_firsts_2225_){
_start:
{
lean_object* v___x_2226_; lean_object* v_a_2227_; 
v___x_2226_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__4(v_tactics_2223_, v_firsts_2225_, v_table_2224_);
v_a_2227_ = lean_ctor_get(v___x_2226_, 0);
lean_inc(v_a_2227_);
lean_dec_ref(v___x_2226_);
return v_a_2227_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0(lean_object* v_00_u03b2_2228_, lean_object* v_x_2229_, lean_object* v_x_2230_){
_start:
{
uint8_t v___x_2231_; 
v___x_2231_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___redArg(v_x_2229_, v_x_2230_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0___boxed(lean_object* v_00_u03b2_2232_, lean_object* v_x_2233_, lean_object* v_x_2234_){
_start:
{
uint8_t v_res_2235_; lean_object* v_r_2236_; 
v_res_2235_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0(v_00_u03b2_2232_, v_x_2233_, v_x_2234_);
lean_dec(v_x_2234_);
lean_dec_ref(v_x_2233_);
v_r_2236_ = lean_box(v_res_2235_);
return v_r_2236_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1(lean_object* v___x_2237_, lean_object* v_k_2238_, lean_object* v_t_2239_, lean_object* v_hl_2240_){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__1___redArg(v___x_2237_, v_k_2238_, v_t_2239_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2(lean_object* v_00_u03c3_2242_, lean_object* v_00_u03b2_2243_, lean_object* v_map_2244_, lean_object* v_init_2245_, lean_object* v_f_2246_){
_start:
{
lean_object* v___x_2247_; 
v___x_2247_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___redArg(v_map_2244_, v_init_2245_, v_f_2246_);
return v___x_2247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2___boxed(lean_object* v_00_u03c3_2248_, lean_object* v_00_u03b2_2249_, lean_object* v_map_2250_, lean_object* v_init_2251_, lean_object* v_f_2252_){
_start:
{
lean_object* v_res_2253_; 
v_res_2253_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2(v_00_u03c3_2248_, v_00_u03b2_2249_, v_map_2250_, v_init_2251_, v_f_2252_);
lean_dec_ref(v_map_2250_);
return v_res_2253_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3(lean_object* v_tactics_2254_, lean_object* v_a_2255_, uint8_t v___x_2256_, lean_object* v_as_2257_, lean_object* v_as_x27_2258_, lean_object* v_b_2259_, lean_object* v_a_2260_){
_start:
{
lean_object* v___x_2261_; 
v___x_2261_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___redArg(v_tactics_2254_, v_a_2255_, v___x_2256_, v_as_x27_2258_, v_b_2259_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3___boxed(lean_object* v_tactics_2262_, lean_object* v_a_2263_, lean_object* v___x_2264_, lean_object* v_as_2265_, lean_object* v_as_x27_2266_, lean_object* v_b_2267_, lean_object* v_a_2268_){
_start:
{
uint8_t v___x_2794__boxed_2269_; lean_object* v_res_2270_; 
v___x_2794__boxed_2269_ = lean_unbox(v___x_2264_);
v_res_2270_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__3(v_tactics_2262_, v_a_2263_, v___x_2794__boxed_2269_, v_as_2265_, v_as_x27_2266_, v_b_2267_, v_a_2268_);
lean_dec(v_as_x27_2266_);
lean_dec(v_as_2265_);
return v_res_2270_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0(lean_object* v_00_u03b2_2271_, lean_object* v_x_2272_, size_t v_x_2273_, lean_object* v_x_2274_){
_start:
{
uint8_t v___x_2275_; 
v___x_2275_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___redArg(v_x_2272_, v_x_2273_, v_x_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2276_, lean_object* v_x_2277_, lean_object* v_x_2278_, lean_object* v_x_2279_){
_start:
{
size_t v_x_2803__boxed_2280_; uint8_t v_res_2281_; lean_object* v_r_2282_; 
v_x_2803__boxed_2280_ = lean_unbox_usize(v_x_2278_);
lean_dec(v_x_2278_);
v_res_2281_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0(v_00_u03b2_2276_, v_x_2277_, v_x_2803__boxed_2280_, v_x_2279_);
lean_dec(v_x_2279_);
lean_dec_ref(v_x_2277_);
v_r_2282_ = lean_box(v_res_2281_);
return v_r_2282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___redArg(lean_object* v_map_2283_, lean_object* v_f_2284_, lean_object* v_init_2285_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(v_f_2284_, v_map_2283_, v_init_2285_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___redArg___boxed(lean_object* v_map_2288_, lean_object* v_f_2289_, lean_object* v_init_2290_){
_start:
{
lean_object* v_res_2291_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___redArg(v_map_2288_, v_f_2289_, v_init_2290_);
v_res_2291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2291_, 0, _res.v0);
}
lean_dec_ref(v_map_2288_);
return v_res_2291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3(lean_object* v_00_u03c3_2292_, lean_object* v_00_u03c3_2293_, lean_object* v_00_u03b2_2294_, lean_object* v_map_2295_, lean_object* v_f_2296_, lean_object* v_init_2297_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(v_f_2296_, v_map_2295_, v_init_2297_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3___boxed(lean_object* v_00_u03c3_2300_, lean_object* v_00_u03c3_2301_, lean_object* v_00_u03b2_2302_, lean_object* v_map_2303_, lean_object* v_f_2304_, lean_object* v_init_2305_){
_start:
{
lean_object* v_res_2306_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3(v_00_u03c3_2300_, v_00_u03c3_2301_, v_00_u03b2_2302_, v_map_2303_, v_f_2304_, v_init_2305_);
v_res_2306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2306_, 0, _res.v0);
}
lean_dec_ref(v_map_2303_);
return v_res_2306_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2307_, lean_object* v_keys_2308_, lean_object* v_vals_2309_, lean_object* v_heq_2310_, lean_object* v_k_2311_, uint8_t v_miss_2312_, size_t v_i_2313_){
_start:
{
uint8_t v___x_2314_; 
v___x_2314_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___redArg(v_keys_2308_, v_k_2311_, v_miss_2312_, v_i_2313_);
return v___x_2314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2315_, lean_object* v_keys_2316_, lean_object* v_vals_2317_, lean_object* v_heq_2318_, lean_object* v_k_2319_, lean_object* v_miss_2320_, lean_object* v_i_2321_){
_start:
{
uint8_t v_miss_boxed_2322_; size_t v_i_boxed_2323_; uint8_t v_res_2324_; lean_object* v_r_2325_; 
v_miss_boxed_2322_ = lean_unbox(v_miss_2320_);
v_i_boxed_2323_ = lean_unbox_usize(v_i_2321_);
lean_dec(v_i_2321_);
v_res_2324_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__0_spec__0_spec__1(v_00_u03b2_2315_, v_keys_2316_, v_vals_2317_, v_heq_2318_, v_k_2319_, v_miss_boxed_2322_, v_i_boxed_2323_);
lean_dec(v_k_2319_);
lean_dec_ref(v_vals_2317_);
lean_dec_ref(v_keys_2316_);
v_r_2325_ = lean_box(v_res_2324_);
return v_r_2325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5(lean_object* v_00_u03c3_2326_, lean_object* v_00_u03c3_2327_, lean_object* v_00_u03b1_2328_, lean_object* v_00_u03b2_2329_, lean_object* v_f_2330_, lean_object* v_x_2331_, lean_object* v_x_2332_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___redArg(v_f_2330_, v_x_2331_, v_x_2332_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03c3_2335_, lean_object* v_00_u03c3_2336_, lean_object* v_00_u03b1_2337_, lean_object* v_00_u03b2_2338_, lean_object* v_f_2339_, lean_object* v_x_2340_, lean_object* v_x_2341_){
_start:
{
lean_object* v_res_2342_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5(v_00_u03c3_2335_, v_00_u03c3_2336_, v_00_u03b1_2337_, v_00_u03b2_2338_, v_f_2339_, v_x_2340_, v_x_2341_);
v_res_2342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2342_, 0, _res.v0);
}
lean_dec_ref(v_x_2340_);
return v_res_2342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8(lean_object* v_00_u03b1_2343_, lean_object* v_00_u03b2_2344_, lean_object* v_00_u03c3_2345_, lean_object* v_00_u03c3_2346_, lean_object* v_f_2347_, lean_object* v_as_2348_, size_t v_i_2349_, size_t v_stop_2350_, lean_object* v_b_2351_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___redArg(v_f_2347_, v_as_2348_, v_i_2349_, v_stop_2350_, v_b_2351_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b1_2354_, lean_object* v_00_u03b2_2355_, lean_object* v_00_u03c3_2356_, lean_object* v_00_u03c3_2357_, lean_object* v_f_2358_, lean_object* v_as_2359_, lean_object* v_i_2360_, lean_object* v_stop_2361_, lean_object* v_b_2362_){
_start:
{
size_t v_i_boxed_2363_; size_t v_stop_boxed_2364_; lean_object* v_res_2365_; 
v_i_boxed_2363_ = lean_unbox_usize(v_i_2360_);
lean_dec(v_i_2360_);
v_stop_boxed_2364_ = lean_unbox_usize(v_stop_2361_);
lean_dec(v_stop_2361_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__8(v_00_u03b1_2354_, v_00_u03b2_2355_, v_00_u03c3_2356_, v_00_u03c3_2357_, v_f_2358_, v_as_2359_, v_i_boxed_2363_, v_stop_boxed_2364_, v_b_2362_);
v_res_2365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2365_, 0, _res.v0);
}
lean_dec_ref(v_as_2359_);
return v_res_2365_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9(lean_object* v_00_u03c3_2366_, lean_object* v_00_u03c3_2367_, lean_object* v_00_u03b1_2368_, lean_object* v_00_u03b2_2369_, lean_object* v_f_2370_, lean_object* v_keys_2371_, lean_object* v_vals_2372_, lean_object* v_heq_2373_, lean_object* v_i_2374_, lean_object* v_acc_2375_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___redArg(v_f_2370_, v_keys_2371_, v_vals_2372_, v_i_2374_, v_acc_2375_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03c3_2378_, lean_object* v_00_u03c3_2379_, lean_object* v_00_u03b1_2380_, lean_object* v_00_u03b2_2381_, lean_object* v_f_2382_, lean_object* v_keys_2383_, lean_object* v_vals_2384_, lean_object* v_heq_2385_, lean_object* v_i_2386_, lean_object* v_acc_2387_){
_start:
{
lean_object* v_res_2388_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens_spec__2_spec__3_spec__5_spec__9(v_00_u03c3_2378_, v_00_u03c3_2379_, v_00_u03b1_2380_, v_00_u03b2_2381_, v_f_2382_, v_keys_2383_, v_vals_2384_, v_heq_2385_, v_i_2386_, v_acc_2387_);
v_res_2388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2388_, 0, _res.v0);
}
lean_dec_ref(v_vals_2384_);
lean_dec_ref(v_keys_2383_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__0(lean_object* v_x1_2389_, lean_object* v_x2_2390_){
_start:
{
lean_object* v_fst_2391_; lean_object* v_snd_2392_; lean_object* v___x_2393_; 
v_fst_2391_ = lean_ctor_get(v_x2_2390_, 0);
lean_inc(v_fst_2391_);
v_snd_2392_ = lean_ctor_get(v_x2_2390_, 1);
lean_inc(v_snd_2392_);
lean_dec_ref(v_x2_2390_);
v___x_2393_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2391_, v_snd_2392_, v_x1_2389_);
return v___x_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1(lean_object* v___f_2413_, lean_object* v_x1_2414_, lean_object* v_x2_2415_){
_start:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; uint8_t v___x_2419_; 
v___x_2416_ = lean_unsigned_to_nat(0u);
v___x_2417_ = lean_array_get_size(v_x2_2415_);
v___x_2418_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__9));
v___x_2419_ = lean_nat_dec_lt(v___x_2416_, v___x_2417_);
if (v___x_2419_ == 0)
{
lean_dec_ref(v_x2_2415_);
lean_dec_ref(v___f_2413_);
return v_x1_2414_;
}
else
{
size_t v___x_2420_; size_t v___x_2421_; lean_object* v___x_2422_; 
v___x_2420_ = ((size_t)0ULL);
v___x_2421_ = lean_usize_of_nat(v___x_2417_);
v___x_2422_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2418_, v___f_2413_, v_x2_2415_, v___x_2420_, v___x_2421_, v_x1_2414_);
return v___x_2422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2(lean_object* v___x_2426_, lean_object* v___x_2427_, lean_object* v___x_2428_, lean_object* v___x_2429_, lean_object* v_toPure_2430_, lean_object* v___f_2431_, lean_object* v_env_2432_){
_start:
{
lean_object* v___x_2433_; lean_object* v_ext_2434_; lean_object* v_toEnvExtension_2435_; lean_object* v_asyncMode_2436_; uint8_t v___x_2437_; lean_object* v___x_2438_; lean_object* v_categories_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; 
v___x_2433_ = l_Lean_Parser_parserExtension;
v_ext_2434_ = lean_ctor_get(v___x_2433_, 1);
v_toEnvExtension_2435_ = lean_ctor_get(v_ext_2434_, 0);
v_asyncMode_2436_ = lean_ctor_get(v_toEnvExtension_2435_, 2);
v___x_2437_ = 0;
v___x_2438_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2426_, v___x_2433_, v_env_2432_, v_asyncMode_2436_, v___x_2437_);
v_categories_2439_ = lean_ctor_get(v___x_2438_, 2);
lean_inc_ref(v_categories_2439_);
lean_dec(v___x_2438_);
v___x_2440_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1));
v___x_2441_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_2427_, v___x_2428_, v_categories_2439_, v___x_2440_);
lean_dec_ref(v_categories_2439_);
if (lean_obj_tag(v___x_2441_) == 1)
{
lean_object* v_val_2442_; lean_object* v___y_2444_; lean_object* v___x_2451_; lean_object* v_toEnvExtension_2452_; lean_object* v_exportEntriesFn_2453_; lean_object* v_asyncMode_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v_importedEntries_2457_; lean_object* v_state_2458_; lean_object* v___x_2459_; lean_object* v_exported_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; uint8_t v___x_2466_; 
v_val_2442_ = lean_ctor_get(v___x_2441_, 0);
lean_inc(v_val_2442_);
lean_dec_ref_known(v___x_2441_, 1);
v___x_2451_ = l_Lean_Parser_Tactic_Doc_tacticNameExt;
v_toEnvExtension_2452_ = lean_ctor_get(v___x_2451_, 0);
v_exportEntriesFn_2453_ = lean_ctor_get(v___x_2451_, 4);
v_asyncMode_2454_ = lean_ctor_get(v_toEnvExtension_2452_, 2);
v___x_2455_ = lean_box(0);
v___x_2456_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2429_, v_toEnvExtension_2452_, v_env_2432_, v_asyncMode_2454_, v___x_2455_, v___x_2437_);
v_importedEntries_2457_ = lean_ctor_get(v___x_2456_, 0);
lean_inc_ref(v_importedEntries_2457_);
v_state_2458_ = lean_ctor_get(v___x_2456_, 1);
lean_inc(v_state_2458_);
lean_dec(v___x_2456_);
lean_inc_ref(v_exportEntriesFn_2453_);
v___x_2459_ = lean_apply_2(v_exportEntriesFn_2453_, v_env_2432_, v_state_2458_);
v_exported_2460_ = lean_ctor_get(v___x_2459_, 0);
lean_inc(v_exported_2460_);
lean_dec_ref(v___x_2459_);
v___x_2461_ = lean_box(1);
v___x_2462_ = lean_array_push(v_importedEntries_2457_, v_exported_2460_);
v___x_2463_ = lean_unsigned_to_nat(0u);
v___x_2464_ = lean_array_get_size(v___x_2462_);
v___x_2465_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__1___closed__9));
v___x_2466_ = lean_nat_dec_lt(v___x_2463_, v___x_2464_);
if (v___x_2466_ == 0)
{
lean_dec_ref(v___x_2462_);
lean_dec_ref(v___f_2431_);
v___y_2444_ = v___x_2461_;
goto v___jp_2443_;
}
else
{
size_t v___x_2467_; size_t v___x_2468_; lean_object* v___x_2469_; 
v___x_2467_ = ((size_t)0ULL);
v___x_2468_ = lean_usize_of_nat(v___x_2464_);
v___x_2469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2465_, v___f_2431_, v___x_2462_, v___x_2467_, v___x_2468_, v___x_2461_);
v___y_2444_ = v___x_2469_;
goto v___jp_2443_;
}
v___jp_2443_:
{
lean_object* v_tables_2445_; lean_object* v_leadingTable_2446_; lean_object* v_trailingTable_2447_; lean_object* v_firstTokens_2448_; lean_object* v_firstTokens_2449_; lean_object* v___x_2450_; 
v_tables_2445_ = lean_ctor_get(v_val_2442_, 2);
v_leadingTable_2446_ = lean_ctor_get(v_tables_2445_, 0);
v_trailingTable_2447_ = lean_ctor_get(v_tables_2445_, 2);
lean_inc(v_trailingTable_2447_);
lean_inc(v_leadingTable_2446_);
lean_inc(v_val_2442_);
v_firstTokens_2448_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(v_val_2442_, v_leadingTable_2446_, v___y_2444_);
v_firstTokens_2449_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(v_val_2442_, v_trailingTable_2447_, v_firstTokens_2448_);
v___x_2450_ = lean_apply_2(v_toPure_2430_, lean_box(0), v_firstTokens_2449_);
return v___x_2450_;
}
}
else
{
lean_object* v___x_2470_; lean_object* v___x_2471_; 
lean_dec(v___x_2441_);
lean_dec_ref(v_env_2432_);
lean_dec_ref(v___f_2431_);
v___x_2470_ = lean_box(1);
v___x_2471_ = lean_apply_2(v_toPure_2430_, lean_box(0), v___x_2470_);
return v___x_2471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___boxed(lean_object* v___x_2472_, lean_object* v___x_2473_, lean_object* v___x_2474_, lean_object* v___x_2475_, lean_object* v_toPure_2476_, lean_object* v___f_2477_, lean_object* v_env_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2(v___x_2472_, v___x_2473_, v___x_2474_, v___x_2475_, v_toPure_2476_, v___f_2477_, v_env_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2472_);
return v_res_2479_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2(void){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2483_ = lean_box(1);
v___x_2484_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2483_);
return v___x_2484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg(lean_object* v_inst_2487_, lean_object* v_inst_2488_){
_start:
{
lean_object* v_toApplicative_2489_; lean_object* v_toBind_2490_; lean_object* v_getEnv_2491_; lean_object* v_toPure_2492_; lean_object* v___f_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___f_2498_; lean_object* v___x_2499_; 
v_toApplicative_2489_ = lean_ctor_get(v_inst_2487_, 0);
lean_inc_ref(v_toApplicative_2489_);
v_toBind_2490_ = lean_ctor_get(v_inst_2487_, 1);
lean_inc(v_toBind_2490_);
lean_dec_ref(v_inst_2487_);
v_getEnv_2491_ = lean_ctor_get(v_inst_2488_, 0);
lean_inc(v_getEnv_2491_);
lean_dec_ref(v_inst_2488_);
v_toPure_2492_ = lean_ctor_get(v_toApplicative_2489_, 1);
lean_inc(v_toPure_2492_);
lean_dec_ref(v_toApplicative_2489_);
v___f_2493_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__1));
v___x_2494_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_2495_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__3));
v___x_2496_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__4));
v___x_2497_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___f_2498_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___boxed), 7, 6);
lean_closure_set(v___f_2498_, 0, v___x_2497_);
lean_closure_set(v___f_2498_, 1, v___x_2495_);
lean_closure_set(v___f_2498_, 2, v___x_2496_);
lean_closure_set(v___f_2498_, 3, v___x_2494_);
lean_closure_set(v___f_2498_, 4, v_toPure_2492_);
lean_closure_set(v___f_2498_, 5, v___f_2493_);
v___x_2499_ = lean_apply_4(v_toBind_2490_, lean_box(0), lean_box(0), v_getEnv_2491_, v___f_2498_);
return v___x_2499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens(lean_object* v_m_2500_, lean_object* v_inst_2501_, lean_object* v_inst_2502_){
_start:
{
lean_object* v___x_2503_; 
v___x_2503_ = l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg(v_inst_2501_, v_inst_2502_);
return v___x_2503_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___x_2504_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__0);
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
return v___x_2505_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2506_ = lean_box(1);
v___x_2507_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg___closed__4);
v___x_2508_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__0, &l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__0_once, _init_l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__0);
v___x_2509_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2508_);
lean_ctor_set(v___x_2509_, 1, v___x_2507_);
lean_ctor_set(v___x_2509_, 2, v___x_2506_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0(lean_object* v_n_2511_, lean_object* v___y_2512_, lean_object* v_toPure_2513_, lean_object* v_firsts_2514_, lean_object* v_____do__lift_2515_){
_start:
{
lean_object* v___y_2517_; lean_object* v_val_2528_; 
if (!lean_is_scalar(v_____do__lift_2515_))
{
lean_object* v_val_2536_; 
lean_dec(v_firsts_2514_);
v_val_2536_ = lean_ctor_get(v_____do__lift_2515_, 0);
lean_inc(v_val_2536_);
lean_dec_ref_known(v_____do__lift_2515_, 1);
v_val_2528_ = v_val_2536_;
goto v___jp_2527_;
}
else
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2530_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__2));
lean_inc(v_n_2511_);
v___x_2531_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_2530_, v_firsts_2514_, v_n_2511_);
if (!lean_is_scalar(v___x_2531_))
{
lean_object* v_val_2535_; 
v_val_2535_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_val_2535_);
lean_dec_ref_known(v___x_2531_, 1);
v_val_2528_ = v_val_2535_;
goto v___jp_2527_;
}
else
{
uint8_t v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2532_ = 1;
lean_inc(v_n_2511_);
v___x_2533_ = l_Lean_Name_toString(v_n_2511_, v___x_2532_);
v___x_2534_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2533_);
v___y_2517_ = v___x_2534_;
goto v___jp_2516_;
}
}
v___jp_2516_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; uint8_t v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2518_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9);
v___x_2519_ = l_Lean_Expr_const___override(v_n_2511_, v___y_2512_);
v___x_2520_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1, &l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1);
v___x_2521_ = lean_box(0);
v___x_2522_ = 0;
v___x_2523_ = l_Lean_MessageData_withExprHover(v___y_2517_, v___x_2519_, v___x_2520_, v___x_2521_, v___x_2521_, v___x_2521_, v___x_2522_);
v___x_2524_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2518_);
lean_ctor_set(v___x_2524_, 1, v___x_2523_);
v___x_2525_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2524_);
lean_ctor_set(v___x_2525_, 1, v___x_2518_);
v___x_2526_ = lean_apply_2(v_toPure_2513_, lean_box(0), v___x_2525_);
return v___x_2526_;
}
v___jp_2527_:
{
lean_object* v___x_2529_; 
v___x_2529_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2529_, 0, v_val_2528_);
v___y_2517_ = v___x_2529_;
goto v___jp_2516_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__1(lean_object* v_n_2537_, lean_object* v_toPure_2538_, lean_object* v_firsts_2539_, lean_object* v_inst_2540_, lean_object* v_inst_2541_, lean_object* v_toBind_2542_, lean_object* v___f_2543_, lean_object* v_env_2544_){
_start:
{
lean_object* v___y_2546_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2550_ = l_Lean_Environment_constants(v_env_2544_);
v___x_2551_ = l_Lean_ConstMap_find_x3f_x27(v___x_2550_, v_n_2537_);
lean_dec_ref(v___x_2550_);
if (!lean_is_scalar(v___x_2551_))
{
lean_object* v_val_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v_val_2553_ = lean_ctor_get(v___x_2551_, 0);
lean_inc(v_val_2553_);
lean_dec_ref_known(v___x_2551_, 1);
v___x_2554_ = l_Lean_ConstantInfo_levelParams(v_val_2553_);
lean_dec(v_val_2553_);
v___x_2555_ = lean_box(0);
v___x_2556_ = l_List_mapTR_loop___redArg(v___f_2543_, v___x_2554_, v___x_2555_);
v___y_2546_ = v___x_2556_;
goto v___jp_2545_;
}
else
{
lean_object* v___x_2552_; 
lean_dec_ref(v___f_2543_);
v___x_2552_ = lean_box(0);
v___y_2546_ = v___x_2552_;
goto v___jp_2545_;
}
v___jp_2545_:
{
lean_object* v___f_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
lean_inc(v_n_2537_);
v___f_2547_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2547_, 0, v_n_2537_);
lean_closure_set(v___f_2547_, 1, v___y_2546_);
lean_closure_set(v___f_2547_, 2, v_toPure_2538_);
lean_closure_set(v___f_2547_, 3, v_firsts_2539_);
v___x_2548_ = l_Lean_Parser_Tactic_Doc_customTacticName___redArg(v_inst_2540_, v_inst_2541_, v_n_2537_);
v___x_2549_ = lean_apply_4(v_toBind_2542_, lean_box(0), lean_box(0), v___x_2548_, v___f_2547_);
return v___x_2549_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__1___boxed(lean_object* v_n_2557_, lean_object* v_toPure_2558_, lean_object* v_firsts_2559_, lean_object* v_inst_2560_, lean_object* v_inst_2561_, lean_object* v_toBind_2562_, lean_object* v___f_2563_, lean_object* v_env_2564_){
_start:
{
lean_object* v_res_2565_; 
v_res_2565_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__1(v_n_2557_, v_toPure_2558_, v_firsts_2559_, v_inst_2560_, v_inst_2561_, v_toBind_2562_, v___f_2563_, v_env_2564_);
lean_dec_ref(v_env_2564_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg(lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_firsts_2569_, lean_object* v_n_2570_){
_start:
{
lean_object* v_toApplicative_2571_; lean_object* v_toBind_2572_; lean_object* v_getEnv_2573_; lean_object* v_toPure_2574_; lean_object* v___f_2575_; lean_object* v___f_2576_; lean_object* v___x_2577_; 
v_toApplicative_2571_ = lean_ctor_get(v_inst_2567_, 0);
v_toBind_2572_ = lean_ctor_get(v_inst_2567_, 1);
lean_inc_n(v_toBind_2572_, 2);
v_getEnv_2573_ = lean_ctor_get(v_inst_2568_, 0);
lean_inc(v_getEnv_2573_);
v_toPure_2574_ = lean_ctor_get(v_toApplicative_2571_, 1);
lean_inc(v_toPure_2574_);
v___f_2575_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___closed__0));
v___f_2576_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_2576_, 0, v_n_2570_);
lean_closure_set(v___f_2576_, 1, v_toPure_2574_);
lean_closure_set(v___f_2576_, 2, v_firsts_2569_);
lean_closure_set(v___f_2576_, 3, v_inst_2567_);
lean_closure_set(v___f_2576_, 4, v_inst_2568_);
lean_closure_set(v___f_2576_, 5, v_toBind_2572_);
lean_closure_set(v___f_2576_, 6, v___f_2575_);
v___x_2577_ = lean_apply_4(v_toBind_2572_, lean_box(0), lean_box(0), v_getEnv_2573_, v___f_2576_);
return v___x_2577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName(lean_object* v_m_2578_, lean_object* v_inst_2579_, lean_object* v_inst_2580_, lean_object* v_firsts_2581_, lean_object* v_n_2582_){
_start:
{
lean_object* v___x_2583_; 
v___x_2583_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg(v_inst_2579_, v_inst_2580_, v_firsts_2581_, v_n_2582_);
return v___x_2583_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg(){
_start:
{
lean_object* v___x_2587_; 
v___x_2587_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg___closed__0));
return v___x_2587_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg___boxed(lean_object* v___dummy_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg();
return v_res_2589_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0(void){
_start:
{
lean_object* v___x_2590_; 
v___x_2590_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___redArg();
return v___x_2590_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4(lean_object* v_s_2591_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___boxed(lean_object* v_s_2593_){
_start:
{
lean_object* v_res_2594_; 
v_res_2594_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4(v_s_2593_);
lean_dec_ref(v_s_2593_);
return v_res_2594_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__14(lean_object* v_init_2595_, lean_object* v_x_2596_){
_start:
{
if (!lean_is_scalar(v_x_2596_))
{
lean_object* v_k_2597_; lean_object* v_l_2598_; lean_object* v_r_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; 
v_k_2597_ = lean_ctor_get(v_x_2596_, 1);
lean_inc(v_k_2597_);
v_l_2598_ = lean_ctor_get(v_x_2596_, 3);
lean_inc(v_l_2598_);
v_r_2599_ = lean_ctor_get(v_x_2596_, 4);
lean_inc(v_r_2599_);
lean_dec_ref_known(v_x_2596_, 5);
v___x_2600_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__14(v_init_2595_, v_l_2598_);
v___x_2601_ = lean_array_push(v___x_2600_, v_k_2597_);
v_init_2595_ = v___x_2601_;
v_x_2596_ = v_r_2599_;
goto _start;
}
else
{
return v_init_2595_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(uint8_t v___x_2603_, lean_object* v_x1_2604_, lean_object* v_x2_2605_){
_start:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v___x_2608_; 
v___x_2606_ = l_Lean_Name_toString(v_x1_2604_, v___x_2603_);
v___x_2607_ = l_Lean_Name_toString(v_x2_2605_, v___x_2603_);
v___x_2608_ = lean_string_dec_lt(v___x_2606_, v___x_2607_);
lean_dec_ref(v___x_2607_);
lean_dec_ref(v___x_2606_);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0___boxed(lean_object* v___x_2609_, lean_object* v_x1_2610_, lean_object* v_x2_2611_){
_start:
{
uint8_t v___x_14514__boxed_2612_; uint8_t v_res_2613_; lean_object* v_r_2614_; 
v___x_14514__boxed_2612_ = lean_unbox(v___x_2609_);
v_res_2613_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(v___x_14514__boxed_2612_, v_x1_2610_, v_x2_2611_);
v_r_2614_ = lean_box(v_res_2613_);
return v_r_2614_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0(lean_object* v_x1_2615_, lean_object* v_x2_2616_){
_start:
{
lean_object* v_fst_2617_; lean_object* v_fst_2618_; uint8_t v___x_2619_; 
v_fst_2617_ = lean_ctor_get(v_x1_2615_, 0);
v_fst_2618_ = lean_ctor_get(v_x2_2616_, 0);
v___x_2619_ = l_Lean_Name_quickLt(v_fst_2617_, v_fst_2618_);
return v___x_2619_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0___boxed(lean_object* v_x1_2620_, lean_object* v_x2_2621_){
_start:
{
uint8_t v_res_2622_; lean_object* v_r_2623_; 
v_res_2622_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0(v_x1_2620_, v_x2_2621_);
lean_dec_ref(v_x2_2621_);
lean_dec_ref(v_x1_2620_);
v_r_2623_ = lean_box(v_res_2622_);
return v_r_2623_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg(lean_object* v_as_2624_, lean_object* v_k_2625_, lean_object* v_x_2626_, lean_object* v_x_2627_){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v_m_2630_; lean_object* v_a_2631_; uint8_t v___x_2632_; 
v___x_2628_ = lean_nat_add(v_x_2626_, v_x_2627_);
v___x_2629_ = lean_unsigned_to_nat(1u);
v_m_2630_ = lean_nat_shiftr(v___x_2628_, v___x_2629_);
lean_dec(v___x_2628_);
v_a_2631_ = lean_array_fget_borrowed(v_as_2624_, v_m_2630_);
v___x_2632_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0(v_a_2631_, v_k_2625_);
if (v___x_2632_ == 0)
{
uint8_t v___x_2633_; 
lean_dec(v_x_2627_);
v___x_2633_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___lam__0(v_k_2625_, v_a_2631_);
if (v___x_2633_ == 0)
{
lean_object* v___x_2634_; 
lean_dec(v_m_2630_);
lean_dec(v_x_2626_);
lean_inc(v_a_2631_);
v___x_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2634_, 0, v_a_2631_);
return v___x_2634_;
}
else
{
lean_object* v___x_2635_; uint8_t v___x_2636_; 
v___x_2635_ = lean_unsigned_to_nat(0u);
v___x_2636_ = lean_nat_dec_eq(v_m_2630_, v___x_2635_);
if (v___x_2636_ == 0)
{
lean_object* v___x_2637_; uint8_t v___x_2638_; 
v___x_2637_ = lean_nat_sub(v_m_2630_, v___x_2629_);
lean_dec(v_m_2630_);
v___x_2638_ = lean_nat_dec_lt(v___x_2637_, v_x_2626_);
if (v___x_2638_ == 0)
{
v_x_2627_ = v___x_2637_;
goto _start;
}
else
{
lean_object* v___x_2640_; 
lean_dec(v___x_2637_);
lean_dec(v_x_2626_);
v___x_2640_ = lean_box(0);
return v___x_2640_;
}
}
else
{
lean_object* v___x_2641_; 
lean_dec(v_m_2630_);
lean_dec(v_x_2626_);
v___x_2641_ = lean_box(0);
return v___x_2641_;
}
}
}
else
{
uint8_t v___x_2642_; 
lean_dec(v_x_2626_);
v___x_2642_ = lean_nat_dec_lt(v_m_2630_, v_x_2627_);
if (v___x_2642_ == 0)
{
lean_object* v___x_2643_; 
lean_dec(v_m_2630_);
lean_dec(v_x_2627_);
v___x_2643_ = lean_box(0);
return v___x_2643_;
}
else
{
lean_object* v___x_2644_; 
v___x_2644_ = lean_nat_add(v_m_2630_, v___x_2629_);
lean_dec(v_m_2630_);
v_x_2626_ = v___x_2644_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg___boxed(lean_object* v_as_2646_, lean_object* v_k_2647_, lean_object* v_x_2648_, lean_object* v_x_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg(v_as_2646_, v_k_2647_, v_x_2648_, v_x_2649_);
lean_dec_ref(v_k_2647_);
lean_dec_ref(v_as_2646_);
return v_res_2650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg(lean_object* v_tac_2651_, lean_object* v___y_2652_){
_start:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v_env_2659_; lean_object* v___x_2660_; 
v___x_2654_ = lean_box(1);
v___x_2655_ = lean_st_ref_get(v___y_2652_);
v_env_2659_ = lean_ctor_get(v___x_2655_, 0);
lean_inc_ref(v_env_2659_);
lean_dec(v___x_2655_);
v___x_2660_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2659_, v_tac_2651_);
if (!lean_is_scalar(v___x_2660_))
{
lean_object* v_val_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; uint8_t v___x_2677_; 
v_val_2671_ = lean_ctor_get(v___x_2660_, 0);
lean_inc(v_val_2671_);
lean_dec_ref_known(v___x_2660_, 1);
v___x_2672_ = l_Lean_Parser_Tactic_Doc_tacticNameExt;
v___x_2673_ = 0;
v___x_2674_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2654_, v___x_2672_, v_env_2659_, v_val_2671_, v___x_2673_);
lean_dec(v_val_2671_);
lean_dec_ref(v_env_2659_);
v___x_2675_ = lean_unsigned_to_nat(0u);
v___x_2676_ = lean_array_get_size(v___x_2674_);
v___x_2677_ = lean_nat_dec_lt(v___x_2675_, v___x_2676_);
if (v___x_2677_ == 0)
{
lean_dec_ref(v___x_2674_);
lean_dec(v_tac_2651_);
goto v___jp_2656_;
}
else
{
lean_object* v___x_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; 
v___x_2678_ = lean_unsigned_to_nat(1u);
v___x_2679_ = lean_nat_sub(v___x_2676_, v___x_2678_);
v___x_2680_ = lean_nat_dec_le(v___x_2675_, v___x_2679_);
if (v___x_2680_ == 0)
{
lean_dec(v___x_2679_);
lean_dec_ref(v___x_2674_);
lean_dec(v_tac_2651_);
goto v___jp_2656_;
}
else
{
lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; 
v___x_2681_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7));
v___x_2682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2682_, 0, v_tac_2651_);
lean_ctor_set(v___x_2682_, 1, v___x_2681_);
v___x_2683_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg(v___x_2674_, v___x_2682_, v___x_2675_, v___x_2679_);
lean_dec_ref_known(v___x_2682_, 2);
lean_dec_ref(v___x_2674_);
if (!lean_is_scalar(v___x_2683_))
{
lean_object* v_val_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2693_; 
v_val_2684_ = lean_ctor_get(v___x_2683_, 0);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2683_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2686_ = v___x_2683_;
v_isShared_2687_ = v_isSharedCheck_2693_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_val_2684_);
lean_dec(v___x_2683_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2693_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v_snd_2688_; lean_object* v___x_2690_; 
v_snd_2688_ = lean_ctor_get(v_val_2684_, 1);
lean_inc(v_snd_2688_);
lean_dec(v_val_2684_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 0, v_snd_2688_);
v___x_2690_ = v___x_2686_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v_snd_2688_);
v___x_2690_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
uint8_t v_tag_2691_; 
v_tag_2691_ = 0;
struct lean_results_1 _res = {v___x_2690_, v_tag_2691_};
return _res;
}
}
}
else
{
goto v___jp_2656_;
}
}
}
}
else
{
lean_object* v___x_2661_; lean_object* v_toEnvExtension_2662_; lean_object* v_asyncMode_2663_; lean_object* v___x_2664_; uint8_t v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v_state_2668_; lean_object* v___x_2669_; uint8_t v_tag_2670_; 
v___x_2661_ = l_Lean_Parser_Tactic_Doc_tacticNameExt;
v_toEnvExtension_2662_ = lean_ctor_get(v___x_2661_, 0);
v_asyncMode_2663_ = lean_ctor_get(v_toEnvExtension_2662_, 2);
v___x_2664_ = lean_box(0);
v___x_2665_ = 0;
v___x_2666_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_2667_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2666_, v_toEnvExtension_2662_, v_env_2659_, v_asyncMode_2663_, v___x_2664_, v___x_2665_);
lean_dec_ref(v_env_2659_);
v_state_2668_ = lean_ctor_get(v___x_2667_, 1);
lean_inc(v_state_2668_);
lean_dec(v___x_2667_);
v___x_2669_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_2668_, v_tac_2651_);
lean_dec(v_tac_2651_);
lean_dec(v_state_2668_);
v_tag_2670_ = 0;
struct lean_results_1 _res = {v___x_2669_, v_tag_2670_};
return _res;
}
v___jp_2656_:
{
lean_object* v___x_2657_; uint8_t v_tag_2658_; 
v___x_2657_ = lean_box(0);
v_tag_2658_ = 0;
struct lean_results_1 _res = {v___x_2657_, v_tag_2658_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg___boxed(lean_object* v_tac_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_){
_start:
{
lean_object* v_res_2697_; 
{
struct lean_results_1 _res = l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg(v_tac_2694_, v___y_2695_);
v_res_2697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2697_, 0, _res.v0);
}
lean_dec(v___y_2695_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__11(lean_object* v_a_2698_, lean_object* v_a_2699_){
_start:
{
if (!lean_is_scalar(v_a_2698_))
{
lean_object* v_head_2701_; lean_object* v_tail_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2711_; 
v_head_2701_ = lean_ctor_get(v_a_2698_, 0);
v_tail_2702_ = lean_ctor_get(v_a_2698_, 1);
v_isSharedCheck_2711_ = !lean_is_exclusive(v_a_2698_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2704_ = v_a_2698_;
v_isShared_2705_ = v_isSharedCheck_2711_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_tail_2702_);
lean_inc(v_head_2701_);
lean_dec(v_a_2698_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2711_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2706_ = l_Lean_Level_param___override(v_head_2701_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 1, v_a_2699_);
lean_ctor_set(v___x_2704_, 0, v___x_2706_);
v___x_2708_ = v___x_2704_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v___x_2706_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v_a_2699_);
v___x_2708_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
v_a_2698_ = v_tail_2702_;
v_a_2699_ = v___x_2708_;
goto _start;
}
}
}
else
{
lean_object* v___x_2700_; 
v___x_2700_ = l_List_reverse___redArg(v_a_2699_);
return v___x_2700_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg(lean_object* v_t_2712_, lean_object* v_k_2713_){
_start:
{
if (!lean_is_scalar(v_t_2712_))
{
lean_object* v_k_2714_; lean_object* v_v_2715_; lean_object* v_l_2716_; lean_object* v_r_2717_; uint8_t v___x_2718_; 
v_k_2714_ = lean_ctor_get(v_t_2712_, 1);
v_v_2715_ = lean_ctor_get(v_t_2712_, 2);
v_l_2716_ = lean_ctor_get(v_t_2712_, 3);
v_r_2717_ = lean_ctor_get(v_t_2712_, 4);
v___x_2718_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2713_, v_k_2714_);
switch(v___x_2718_)
{
case 0:
{
v_t_2712_ = v_l_2716_;
goto _start;
}
case 1:
{
lean_object* v___x_2720_; 
lean_inc(v_v_2715_);
v___x_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2720_, 0, v_v_2715_);
return v___x_2720_;
}
case 2:
{
v_t_2712_ = v_r_2717_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2722_; 
v___x_2722_ = lean_box(0);
return v___x_2722_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg___boxed(lean_object* v_t_2723_, lean_object* v_k_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg(v_t_2723_, v_k_2724_);
lean_dec(v_k_2724_);
lean_dec(v_t_2723_);
return v_res_2725_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6(lean_object* v_firsts_2726_, lean_object* v_n_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_){
_start:
{
lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v___y_2746_; lean_object* v_val_2747_; lean_object* v___x_2749_; lean_object* v___y_2751_; lean_object* v_env_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2749_ = lean_st_ref_get(v___y_2729_);
v_env_2760_ = lean_ctor_get(v___x_2749_, 0);
lean_inc_ref(v_env_2760_);
lean_dec(v___x_2749_);
v___x_2761_ = l_Lean_Environment_constants(v_env_2760_);
lean_dec_ref(v_env_2760_);
v___x_2762_ = l_Lean_ConstMap_find_x3f_x27(v___x_2761_, v_n_2727_);
lean_dec_ref(v___x_2761_);
if (!lean_is_scalar(v___x_2762_))
{
lean_object* v_val_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v_val_2764_ = lean_ctor_get(v___x_2762_, 0);
lean_inc(v_val_2764_);
lean_dec_ref_known(v___x_2762_, 1);
v___x_2765_ = l_Lean_ConstantInfo_levelParams(v_val_2764_);
lean_dec(v_val_2764_);
v___x_2766_ = lean_box(0);
v___x_2767_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__11(v___x_2765_, v___x_2766_);
v___y_2751_ = v___x_2767_;
goto v___jp_2750_;
}
else
{
lean_object* v___x_2763_; 
v___x_2763_ = lean_box(0);
v___y_2751_ = v___x_2763_;
goto v___jp_2750_;
}
v___jp_2731_:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; uint8_t v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v_tag_2744_; 
v___x_2734_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9);
v___x_2735_ = l_Lean_Expr_const___override(v_n_2727_, v___y_2732_);
v___x_2736_ = lean_unsigned_to_nat(32u);
v___x_2737_ = lean_mk_empty_array_with_capacity(v___x_2736_);
lean_dec_ref(v___x_2737_);
v___x_2738_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1, &l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___redArg___lam__0___closed__1);
v___x_2739_ = lean_box(0);
v___x_2740_ = 0;
v___x_2741_ = l_Lean_MessageData_withExprHover(v___y_2733_, v___x_2735_, v___x_2738_, v___x_2739_, v___x_2739_, v___x_2739_, v___x_2740_);
v___x_2742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2734_);
lean_ctor_set(v___x_2742_, 1, v___x_2741_);
v___x_2743_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2743_, 0, v___x_2742_);
lean_ctor_set(v___x_2743_, 1, v___x_2734_);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v___x_2743_, v_tag_2744_};
return _res;
}
v___jp_2745_:
{
lean_object* v___x_2748_; 
v___x_2748_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2748_, 0, v_val_2747_);
v___y_2732_ = v___y_2746_;
v___y_2733_ = v___x_2748_;
goto v___jp_2731_;
}
v___jp_2750_:
{
lean_object* v___y_2752_; uint8_t v___y_2753_; 
lean_inc(v_n_2727_);
{
struct lean_results_1 _res = l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg(v_n_2727_, v___y_2729_);
v___y_2752_ = _res.v0;
v___y_2753_ = _res.v1;
}
if (!lean_is_scalar(v___y_2752_))
{
lean_object* v_val_2759_; 
v_val_2759_ = lean_ctor_get(v___y_2752_, 0);
lean_inc(v_val_2759_);
lean_dec_ref_known(v___y_2752_, 1);
v___y_2746_ = v___y_2751_;
v_val_2747_ = v_val_2759_;
goto v___jp_2745_;
}
else
{
lean_object* v___x_2754_; 
v___x_2754_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg(v_firsts_2726_, v_n_2727_);
if (!lean_is_scalar(v___x_2754_))
{
lean_object* v_val_2758_; 
v_val_2758_ = lean_ctor_get(v___x_2754_, 0);
lean_inc(v_val_2758_);
lean_dec_ref_known(v___x_2754_, 1);
v___y_2746_ = v___y_2751_;
v_val_2747_ = v_val_2758_;
goto v___jp_2745_;
}
else
{
uint8_t v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2755_ = 1;
lean_inc(v_n_2727_);
v___x_2756_ = l_Lean_Name_toString(v_n_2727_, v___x_2755_);
v___x_2757_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2757_, 0, v___x_2756_);
v___y_2732_ = v___y_2751_;
v___y_2733_ = v___x_2757_;
goto v___jp_2731_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6___boxed(lean_object* v_firsts_2768_, lean_object* v_n_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_){
_start:
{
lean_object* v_res_2773_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6(v_firsts_2768_, v_n_2769_, v___y_2770_, v___y_2771_);
v_res_2773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2773_, 0, _res.v0);
}
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2770_);
lean_dec(v_firsts_2768_);
return v_res_2773_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__7(lean_object* v_a_2774_, lean_object* v_x_2775_, lean_object* v_x_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_){
_start:
{
if (!lean_is_scalar(v_x_2775_))
{
lean_object* v_head_2782_; lean_object* v_tail_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2795_; 
v_head_2782_ = lean_ctor_get(v_x_2775_, 0);
v_tail_2783_ = lean_ctor_get(v_x_2775_, 1);
v_isSharedCheck_2795_ = !lean_is_exclusive(v_x_2775_);
if (v_isSharedCheck_2795_ == 0)
{
v___x_2785_ = v_x_2775_;
v_isShared_2786_ = v_isSharedCheck_2795_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_tail_2783_);
lean_inc(v_head_2782_);
lean_dec(v_x_2775_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2795_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v___y_2787_; uint8_t v___y_2788_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6(v_a_2774_, v_head_2782_, v___y_2777_, v___y_2778_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
if (v___y_2788_ == 0)
{
lean_object* v___x_2790_; 
if (v_isShared_2786_ == 0)
{
lean_ctor_set(v___x_2785_, 1, v_x_2776_);
lean_ctor_set(v___x_2785_, 0, v___y_2787_);
v___x_2790_ = v___x_2785_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v___y_2787_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v_x_2776_);
v___x_2790_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
v_x_2775_ = v_tail_2783_;
v_x_2776_ = v___x_2790_;
goto _start;
}
}
else
{
uint8_t v_tag_2794_; 
lean_del_object(v___x_2785_);
lean_dec(v_tail_2783_);
lean_dec(v_x_2776_);
v_tag_2794_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2794_};
return _res;
}
}
}
else
{
lean_object* v___x_2780_; uint8_t v_tag_2781_; 
v___x_2780_ = l_List_reverse___redArg(v_x_2776_);
v_tag_2781_ = 0;
struct lean_results_1 _res = {v___x_2780_, v_tag_2781_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__7___boxed(lean_object* v_a_2796_, lean_object* v_x_2797_, lean_object* v_x_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_){
_start:
{
lean_object* v_res_2802_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__7(v_a_2796_, v_x_2797_, v_x_2798_, v___y_2799_, v___y_2800_);
v_res_2802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2802_, 0, _res.v0);
}
lean_dec(v___y_2800_);
lean_dec_ref(v___y_2799_);
lean_dec(v_a_2796_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg(lean_object* v_val_2803_, lean_object* v___x_2804_, lean_object* v___x_2805_, lean_object* v_a_2806_, lean_object* v_b_2807_){
_start:
{
lean_object* v_it_2809_; lean_object* v_startInclusive_2810_; lean_object* v_endExclusive_2811_; 
if (!lean_is_scalar(v_a_2806_))
{
lean_object* v_currPos_2816_; lean_object* v_searcher_2817_; lean_object* v___x_2819_; uint8_t v_isShared_2820_; uint8_t v_isSharedCheck_2840_; 
v_currPos_2816_ = lean_ctor_get(v_a_2806_, 0);
v_searcher_2817_ = lean_ctor_get(v_a_2806_, 1);
v_isSharedCheck_2840_ = !lean_is_exclusive(v_a_2806_);
if (v_isSharedCheck_2840_ == 0)
{
v___x_2819_ = v_a_2806_;
v_isShared_2820_ = v_isSharedCheck_2840_;
goto v_resetjp_2818_;
}
else
{
lean_inc(v_searcher_2817_);
lean_inc(v_currPos_2816_);
lean_dec(v_a_2806_);
v___x_2819_ = lean_box(0);
v_isShared_2820_ = v_isSharedCheck_2840_;
goto v_resetjp_2818_;
}
v_resetjp_2818_:
{
uint8_t v_decide_2821_; 
v_decide_2821_ = lean_nat_dec_eq(v_searcher_2817_, v___x_2805_);
if (v_decide_2821_ == 0)
{
uint32_t v___x_2822_; uint32_t v___x_2823_; uint8_t v___x_2824_; 
v___x_2822_ = 10;
v___x_2823_ = lean_string_utf8_get_fast(v_val_2803_, v_searcher_2817_);
v___x_2824_ = lean_uint32_dec_eq(v___x_2823_, v___x_2822_);
if (v___x_2824_ == 0)
{
lean_object* v___x_2825_; lean_object* v___x_2827_; 
v___x_2825_ = lean_string_utf8_next_fast(v_val_2803_, v_searcher_2817_);
lean_dec(v_searcher_2817_);
if (v_isShared_2820_ == 0)
{
lean_ctor_set(v___x_2819_, 1, v___x_2825_);
v___x_2827_ = v___x_2819_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v_currPos_2816_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v___x_2825_);
v___x_2827_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
v_a_2806_ = v___x_2827_;
goto _start;
}
}
else
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v_slice_2833_; lean_object* v_nextIt_2835_; 
v___x_2830_ = lean_string_utf8_next_fast(v_val_2803_, v_searcher_2817_);
v___x_2831_ = lean_nat_sub(v___x_2830_, v_searcher_2817_);
v___x_2832_ = lean_nat_add(v_searcher_2817_, v___x_2831_);
lean_dec(v___x_2831_);
v_slice_2833_ = l_String_Slice_subslice_x21(v___x_2804_, v_currPos_2816_, v_searcher_2817_);
lean_inc(v___x_2832_);
if (v_isShared_2820_ == 0)
{
lean_ctor_set(v___x_2819_, 1, v___x_2832_);
lean_ctor_set(v___x_2819_, 0, v___x_2832_);
v_nextIt_2835_ = v___x_2819_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2838_; 
v_reuseFailAlloc_2838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2838_, 0, v___x_2832_);
lean_ctor_set(v_reuseFailAlloc_2838_, 1, v___x_2832_);
v_nextIt_2835_ = v_reuseFailAlloc_2838_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
lean_object* v_startInclusive_2836_; lean_object* v_endExclusive_2837_; 
v_startInclusive_2836_ = lean_ctor_get(v_slice_2833_, 0);
lean_inc(v_startInclusive_2836_);
v_endExclusive_2837_ = lean_ctor_get(v_slice_2833_, 1);
lean_inc(v_endExclusive_2837_);
lean_dec_ref(v_slice_2833_);
v_it_2809_ = v_nextIt_2835_;
v_startInclusive_2810_ = v_startInclusive_2836_;
v_endExclusive_2811_ = v_endExclusive_2837_;
goto v___jp_2808_;
}
}
}
else
{
lean_object* v___x_2839_; 
lean_del_object(v___x_2819_);
lean_dec(v_searcher_2817_);
v___x_2839_ = lean_box(1);
lean_inc(v___x_2805_);
v_it_2809_ = v___x_2839_;
v_startInclusive_2810_ = v_currPos_2816_;
v_endExclusive_2811_ = v___x_2805_;
goto v___jp_2808_;
}
}
}
else
{
lean_dec(v___x_2805_);
return v_b_2807_;
}
v___jp_2808_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2812_ = lean_string_utf8_extract_fast(v_val_2803_, v_startInclusive_2810_, v_endExclusive_2811_);
lean_dec(v_endExclusive_2811_);
lean_dec(v_startInclusive_2810_);
v___x_2813_ = l_Lean_stringToMessageData(v___x_2812_);
v___x_2814_ = lean_array_push(v_b_2807_, v___x_2813_);
v_a_2806_ = v_it_2809_;
v_b_2807_ = v___x_2814_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg___boxed(lean_object* v_val_2841_, lean_object* v___x_2842_, lean_object* v___x_2843_, lean_object* v_a_2844_, lean_object* v_b_2845_){
_start:
{
lean_object* v_res_2846_; 
v_res_2846_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg(v_val_2841_, v___x_2842_, v___x_2843_, v_a_2844_, v_b_2845_);
lean_dec_ref(v___x_2842_);
lean_dec_ref(v_val_2841_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg(lean_object* v_as_2847_, size_t v_lo_2848_, size_t v_hi_2849_, size_t v_i_2850_, size_t v_k_2851_){
_start:
{
uint8_t v___x_2852_; 
v___x_2852_ = lean_usize_dec_lt(v_k_2851_, v_hi_2849_);
if (v___x_2852_ == 0)
{
uint8_t v___x_2853_; 
v___x_2853_ = lean_usize_dec_eq(v_lo_2848_, v_hi_2849_);
if (v___x_2853_ == 0)
{
lean_object* v_as_2854_; uint8_t v___x_2855_; 
v_as_2854_ = lean_array_uswap(v_as_2847_, v_i_2850_, v_hi_2849_);
v___x_2855_ = lean_usize_dec_le(v_hi_2849_, v_i_2850_);
if (v___x_2855_ == 0)
{
lean_object* v___x_2856_; size_t v___x_2857_; size_t v___x_2858_; 
v___x_2856_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg(v_as_2854_, v_lo_2848_, v_i_2850_, v_lo_2848_, v_lo_2848_);
v___x_2857_ = ((size_t)1ULL);
v___x_2858_ = lean_usize_add(v_i_2850_, v___x_2857_);
v_as_2847_ = v___x_2856_;
v_lo_2848_ = v___x_2858_;
v_i_2850_ = v___x_2858_;
v_k_2851_ = v___x_2858_;
goto _start;
}
else
{
return v_as_2854_;
}
}
else
{
return v_as_2847_;
}
}
else
{
lean_object* v___y_2861_; uint8_t v___x_2873_; 
v___x_2873_ = lean_usize_dec_eq(v_k_2851_, v_lo_2848_);
if (v___x_2873_ == 0)
{
v___y_2861_ = v_as_2847_;
goto v___jp_2860_;
}
else
{
size_t v___x_2874_; size_t v___x_2875_; size_t v___x_2876_; size_t v_mid_2877_; lean_object* v___y_2879_; lean_object* v___y_2885_; lean_object* v___x_2890_; lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2874_ = lean_usize_sub(v_hi_2849_, v_lo_2848_);
v___x_2875_ = ((size_t)1ULL);
v___x_2876_ = lean_usize_shift_right(v___x_2874_, v___x_2875_);
v_mid_2877_ = lean_usize_add(v_lo_2848_, v___x_2876_);
v___x_2890_ = lean_array_uget_borrowed(v_as_2847_, v_mid_2877_);
v___x_2891_ = lean_array_uget_borrowed(v_as_2847_, v_lo_2848_);
lean_inc(v___x_2891_);
lean_inc(v___x_2890_);
v___x_2892_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(v___x_2852_, v___x_2890_, v___x_2891_);
if (v___x_2892_ == 0)
{
v___y_2885_ = v_as_2847_;
goto v___jp_2884_;
}
else
{
lean_object* v___x_2893_; 
v___x_2893_ = lean_array_uswap(v_as_2847_, v_lo_2848_, v_mid_2877_);
v___y_2885_ = v___x_2893_;
goto v___jp_2884_;
}
v___jp_2878_:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; uint8_t v___x_2882_; 
v___x_2880_ = lean_array_uget_borrowed(v___y_2879_, v_mid_2877_);
v___x_2881_ = lean_array_uget_borrowed(v___y_2879_, v_hi_2849_);
lean_inc(v___x_2881_);
lean_inc(v___x_2880_);
v___x_2882_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(v___x_2852_, v___x_2880_, v___x_2881_);
if (v___x_2882_ == 0)
{
v___y_2861_ = v___y_2879_;
goto v___jp_2860_;
}
else
{
lean_object* v___x_2883_; 
v___x_2883_ = lean_array_uswap(v___y_2879_, v_mid_2877_, v_hi_2849_);
v___y_2861_ = v___x_2883_;
goto v___jp_2860_;
}
}
v___jp_2884_:
{
lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v___x_2886_ = lean_array_uget_borrowed(v___y_2885_, v_hi_2849_);
v___x_2887_ = lean_array_uget_borrowed(v___y_2885_, v_lo_2848_);
lean_inc(v___x_2887_);
lean_inc(v___x_2886_);
v___x_2888_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(v___x_2852_, v___x_2886_, v___x_2887_);
if (v___x_2888_ == 0)
{
v___y_2879_ = v___y_2885_;
goto v___jp_2878_;
}
else
{
lean_object* v___x_2889_; 
v___x_2889_ = lean_array_uswap(v___y_2885_, v_lo_2848_, v_hi_2849_);
v___y_2879_ = v___x_2889_;
goto v___jp_2878_;
}
}
}
v___jp_2860_:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; uint8_t v___x_2864_; 
v___x_2862_ = lean_array_uget_borrowed(v___y_2861_, v_k_2851_);
v___x_2863_ = lean_array_uget_borrowed(v___y_2861_, v_hi_2849_);
lean_inc(v___x_2863_);
lean_inc(v___x_2862_);
v___x_2864_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___lam__0(v___x_2852_, v___x_2862_, v___x_2863_);
if (v___x_2864_ == 0)
{
size_t v___x_2865_; size_t v___x_2866_; 
v___x_2865_ = ((size_t)1ULL);
v___x_2866_ = lean_usize_add(v_k_2851_, v___x_2865_);
v_as_2847_ = v___y_2861_;
v_k_2851_ = v___x_2866_;
goto _start;
}
else
{
lean_object* v___x_2868_; size_t v___x_2869_; size_t v___x_2870_; size_t v___x_2871_; 
v___x_2868_ = lean_array_uswap(v___y_2861_, v_i_2850_, v_k_2851_);
v___x_2869_ = ((size_t)1ULL);
v___x_2870_ = lean_usize_add(v_i_2850_, v___x_2869_);
v___x_2871_ = lean_usize_add(v_k_2851_, v___x_2869_);
v_as_2847_ = v___x_2868_;
v_i_2850_ = v___x_2870_;
v_k_2851_ = v___x_2871_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg___boxed(lean_object* v_as_2894_, lean_object* v_lo_2895_, lean_object* v_hi_2896_, lean_object* v_i_2897_, lean_object* v_k_2898_){
_start:
{
size_t v_lo_boxed_2899_; size_t v_hi_boxed_2900_; size_t v_i_boxed_2901_; size_t v_k_boxed_2902_; lean_object* v_res_2903_; 
v_lo_boxed_2899_ = lean_unbox_usize(v_lo_2895_);
lean_dec(v_lo_2895_);
v_hi_boxed_2900_ = lean_unbox_usize(v_hi_2896_);
lean_dec(v_hi_2896_);
v_i_boxed_2901_ = lean_unbox_usize(v_i_2897_);
lean_dec(v_i_2897_);
v_k_boxed_2902_ = lean_unbox_usize(v_k_2898_);
lean_dec(v_k_2898_);
v_res_2903_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg(v_as_2894_, v_lo_boxed_2899_, v_hi_boxed_2900_, v_i_boxed_2901_, v_k_boxed_2902_);
return v_res_2903_;
}
}
static lean_object* _init_l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__2(void){
_start:
{
lean_object* v___x_2907_; lean_object* v___x_2908_; 
v___x_2907_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__1));
v___x_2908_ = l_Lean_stringToMessageData(v___x_2907_);
return v___x_2908_;
}
}
static lean_object* _init_l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__4(void){
_start:
{
lean_object* v___x_2910_; lean_object* v___x_2911_; 
v___x_2910_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__3));
v___x_2911_ = l_Lean_stringToMessageData(v___x_2910_);
return v___x_2911_;
}
}
static lean_object* _init_l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__6(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__5));
v___x_2914_ = l_Lean_stringToMessageData(v___x_2913_);
return v___x_2914_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11(lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_x_2925_, lean_object* v_x_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_){
_start:
{
if (!lean_is_scalar(v_x_2925_))
{
lean_object* v_head_2932_; lean_object* v_tail_2933_; lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_3038_; 
v_head_2932_ = lean_ctor_get(v_x_2925_, 0);
v_tail_2933_ = lean_ctor_get(v_x_2925_, 1);
v_isSharedCheck_3038_ = !lean_is_exclusive(v_x_2925_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_2935_ = v_x_2925_;
v_isShared_2936_ = v_isSharedCheck_3038_;
goto v_resetjp_2934_;
}
else
{
lean_inc(v_tail_2933_);
lean_inc(v_head_2932_);
lean_dec(v_x_2925_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_3038_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v_snd_2951_; lean_object* v_fst_2952_; lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_3037_; 
v_snd_2951_ = lean_ctor_get(v_head_2932_, 1);
v_fst_2952_ = lean_ctor_get(v_head_2932_, 0);
v_isSharedCheck_3037_ = !lean_is_exclusive(v_head_2932_);
if (v_isSharedCheck_3037_ == 0)
{
v___x_2954_ = v_head_2932_;
v_isShared_2955_ = v_isSharedCheck_3037_;
goto v_resetjp_2953_;
}
else
{
lean_inc(v_snd_2951_);
lean_inc(v_fst_2952_);
lean_dec(v_head_2932_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_3037_;
goto v_resetjp_2953_;
}
v___jp_2937_:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2947_; 
v___x_2942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2942_, 0, v___y_2940_);
lean_ctor_set(v___x_2942_, 1, v___y_2941_);
v___x_2943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
lean_ctor_set(v___x_2943_, 1, v___y_2938_);
v___x_2944_ = l_Lean_MessageData_nestD(v___x_2943_);
lean_inc_ref(v___y_2939_);
v___x_2945_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___y_2939_);
lean_ctor_set(v___x_2945_, 1, v___x_2944_);
if (v_isShared_2936_ == 0)
{
lean_ctor_set(v___x_2935_, 1, v_x_2926_);
lean_ctor_set(v___x_2935_, 0, v___x_2945_);
v___x_2947_ = v___x_2935_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v___x_2945_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_x_2926_);
v___x_2947_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
v_x_2925_ = v_tail_2933_;
v_x_2926_ = v___x_2947_;
goto _start;
}
}
v_resetjp_2953_:
{
lean_object* v_fst_2956_; lean_object* v_snd_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_3036_; 
v_fst_2956_ = lean_ctor_get(v_snd_2951_, 0);
v_snd_2957_ = lean_ctor_get(v_snd_2951_, 1);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_snd_2951_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_2959_ = v_snd_2951_;
v_isShared_2960_ = v_isSharedCheck_3036_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_snd_2957_);
lean_inc(v_fst_2956_);
lean_dec(v_snd_2951_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_3036_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v_a_2984_; lean_object* v___y_3000_; lean_object* v___x_3009_; 
v___x_3009_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_2924_, v_fst_2952_);
if (!lean_is_scalar(v___x_3009_))
{
lean_object* v_val_3011_; 
v_val_3011_ = lean_ctor_get(v___x_3009_, 0);
lean_inc(v_val_3011_);
lean_dec_ref_known(v___x_3009_, 1);
if (!lean_is_scalar(v_val_3011_))
{
lean_object* v_size_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; uint8_t v___x_3017_; 
v_size_3012_ = lean_ctor_get(v_val_3011_, 0);
v___x_3013_ = lean_mk_empty_array_with_capacity(v_size_3012_);
v___x_3014_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__14(v___x_3013_, v_val_3011_);
v___x_3015_ = lean_array_get_size(v___x_3014_);
v___x_3016_ = lean_unsigned_to_nat(0u);
v___x_3017_ = lean_nat_dec_eq(v___x_3015_, v___x_3016_);
if (v___x_3017_ == 0)
{
lean_object* v___f_3018_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___y_3032_; uint8_t v___x_3034_; 
v___f_3018_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__10));
v___x_3029_ = lean_unsigned_to_nat(1u);
v___x_3030_ = lean_nat_sub(v___x_3015_, v___x_3029_);
v___x_3034_ = lean_nat_dec_le(v___x_3016_, v___x_3030_);
if (v___x_3034_ == 0)
{
lean_inc(v___x_3030_);
v___y_3032_ = v___x_3030_;
goto v___jp_3031_;
}
else
{
v___y_3032_ = v___x_3016_;
goto v___jp_3031_;
}
v___jp_3019_:
{
size_t v___x_3022_; lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3022_ = lean_usize_of_nat(v___x_3015_);
v___x_3023_ = lean_usize_to_nat(v___x_3022_);
v___x_3024_ = lean_nat_dec_eq(v___x_3023_, v___x_3015_);
lean_dec(v___x_3023_);
if (v___x_3024_ == 0)
{
lean_object* v___x_3025_; 
v___x_3025_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3018_, v___x_3015_, v___x_3014_, v___y_3020_, v___y_3021_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3021_);
v___y_3000_ = v___x_3025_;
goto v___jp_2999_;
}
else
{
size_t v_lo_3026_; size_t v_hi_3027_; lean_object* v___x_3028_; 
v_lo_3026_ = lean_usize_of_nat(v___y_3020_);
lean_dec(v___y_3020_);
v_hi_3027_ = lean_usize_of_nat(v___y_3021_);
lean_dec(v___y_3021_);
v___x_3028_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg(v___x_3014_, v_lo_3026_, v_hi_3027_, v_lo_3026_, v_lo_3026_);
v___y_3000_ = v___x_3028_;
goto v___jp_2999_;
}
}
v___jp_3031_:
{
uint8_t v___x_3033_; 
v___x_3033_ = lean_nat_dec_le(v___y_3032_, v___x_3030_);
if (v___x_3033_ == 0)
{
lean_dec(v___x_3030_);
lean_inc(v___y_3032_);
v___y_3020_ = v___y_3032_;
v___y_3021_ = v___y_3032_;
goto v___jp_3019_;
}
else
{
v___y_3020_ = v___y_3032_;
v___y_3021_ = v___x_3030_;
goto v___jp_3019_;
}
}
}
else
{
v___y_3000_ = v___x_3014_;
goto v___jp_2999_;
}
}
else
{
lean_object* v___x_3035_; 
v___x_3035_ = l_Lean_MessageData_nil;
v_a_2984_ = v___x_3035_;
goto v___jp_2983_;
}
}
else
{
lean_object* v___x_3010_; 
v___x_3010_ = l_Lean_MessageData_nil;
v_a_2984_ = v___x_3010_;
goto v___jp_2983_;
}
v___jp_2961_:
{
lean_object* v___x_2967_; 
if (v_isShared_2960_ == 0)
{
lean_ctor_set_tag(v___x_2959_, 8);
lean_ctor_set(v___x_2959_, 1, v___y_2965_);
lean_ctor_set(v___x_2959_, 0, v___y_2964_);
v___x_2967_ = v___x_2959_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v___y_2964_);
lean_ctor_set(v_reuseFailAlloc_2982_, 1, v___y_2965_);
v___x_2967_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
if (!lean_is_scalar(v_snd_2957_))
{
lean_object* v_val_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2980_; 
v_val_2969_ = lean_ctor_get(v_snd_2957_, 0);
lean_inc_n(v_val_2969_, 2);
lean_dec_ref_known(v_snd_2957_, 1);
v___x_2970_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0));
v___x_2971_ = lean_unsigned_to_nat(0u);
v___x_2972_ = lean_string_utf8_byte_size(v_val_2969_);
v___x_2973_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2973_, 0, v_val_2969_);
lean_ctor_set(v___x_2973_, 1, v___x_2971_);
lean_ctor_set(v___x_2973_, 2, v___x_2972_);
v___x_2974_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__4___closed__0);
v___x_2975_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__0));
v___x_2976_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg(v_val_2969_, v___x_2973_, v___x_2972_, v___x_2974_, v___x_2975_);
lean_dec_ref_known(v___x_2973_, 3);
lean_dec(v_val_2969_);
v___x_2977_ = lean_array_to_list(v___x_2976_);
v___x_2978_ = l_Lean_MessageData_joinSep(v___x_2977_, v___x_2970_);
if (v_isShared_2955_ == 0)
{
lean_ctor_set_tag(v___x_2954_, 8);
lean_ctor_set(v___x_2954_, 1, v___x_2978_);
lean_ctor_set(v___x_2954_, 0, v___x_2970_);
v___x_2980_ = v___x_2954_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2981_; 
v_reuseFailAlloc_2981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2981_, 0, v___x_2970_);
lean_ctor_set(v_reuseFailAlloc_2981_, 1, v___x_2978_);
v___x_2980_ = v_reuseFailAlloc_2981_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
v___y_2938_ = v___y_2962_;
v___y_2939_ = v___y_2963_;
v___y_2940_ = v___x_2967_;
v___y_2941_ = v___x_2980_;
goto v___jp_2937_;
}
}
else
{
lean_object* v___x_2968_; 
lean_del_object(v___x_2954_);
v___x_2968_ = l_Lean_MessageData_nil;
v___y_2938_ = v___y_2962_;
v___y_2939_ = v___y_2963_;
v___y_2940_ = v___x_2967_;
v___y_2941_ = v___x_2968_;
goto v___jp_2937_;
}
}
}
v___jp_2983_:
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; uint8_t v___x_2990_; lean_object* v___x_2991_; uint8_t v___x_2992_; 
v___x_2985_ = lean_obj_once(&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__2, &l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__2_once, _init_l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__2);
v___x_2986_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9, &l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9_once, _init_l_Lean_Elab_Tactic_Doc_elabTacticExtension___closed__9);
lean_inc(v_fst_2952_);
v___x_2987_ = l_Lean_MessageData_ofName(v_fst_2952_);
v___x_2988_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2988_, 0, v___x_2986_);
lean_ctor_set(v___x_2988_, 1, v___x_2987_);
v___x_2989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2988_);
lean_ctor_set(v___x_2989_, 1, v___x_2986_);
v___x_2990_ = 1;
v___x_2991_ = l_Lean_Name_toString(v_fst_2952_, v___x_2990_);
v___x_2992_ = lean_string_dec_eq(v___x_2991_, v_fst_2956_);
lean_dec_ref(v___x_2991_);
if (v___x_2992_ == 0)
{
lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2993_ = lean_obj_once(&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__4, &l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__4_once, _init_l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__4);
v___x_2994_ = l_Lean_stringToMessageData(v_fst_2956_);
v___x_2995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2995_, 0, v___x_2993_);
lean_ctor_set(v___x_2995_, 1, v___x_2994_);
v___x_2996_ = lean_obj_once(&l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__6, &l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__6_once, _init_l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__6);
v___x_2997_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2997_, 0, v___x_2995_);
lean_ctor_set(v___x_2997_, 1, v___x_2996_);
v___y_2962_ = v_a_2984_;
v___y_2963_ = v___x_2985_;
v___y_2964_ = v___x_2989_;
v___y_2965_ = v___x_2997_;
goto v___jp_2961_;
}
else
{
lean_object* v___x_2998_; 
lean_dec(v_fst_2956_);
v___x_2998_ = l_Lean_MessageData_nil;
v___y_2962_ = v_a_2984_;
v___y_2963_ = v___x_2985_;
v___y_2964_ = v___x_2989_;
v___y_2965_ = v___x_2998_;
goto v___jp_2961_;
}
}
v___jp_2999_:
{
lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___y_3003_; uint8_t v___y_3004_; 
v___x_3001_ = lean_array_to_list(v___y_3000_);
v___x_3002_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__7(v_a_2923_, v___x_3001_, v___x_3002_, v___y_2927_, v___y_2928_);
v___y_3003_ = _res.v0;
v___y_3004_ = _res.v1;
}
if (v___y_3004_ == 0)
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
v___x_3005_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0));
v___x_3006_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___closed__9));
v___x_3007_ = l_Lean_MessageData_joinSep(v___y_3003_, v___x_3006_);
v___x_3008_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3005_);
lean_ctor_set(v___x_3008_, 1, v___x_3007_);
v_a_2984_ = v___x_3008_;
goto v___jp_2983_;
}
else
{
lean_del_object(v___x_2959_);
lean_dec(v_snd_2957_);
lean_dec(v_fst_2956_);
lean_del_object(v___x_2954_);
lean_dec(v_fst_2952_);
lean_del_object(v___x_2935_);
lean_dec(v_tail_2933_);
lean_dec(v_x_2926_);
struct lean_results_1 _res = {v___y_3003_, v___y_3004_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_2930_; uint8_t v_tag_2931_; 
v___x_2930_ = l_List_reverse___redArg(v_x_2926_);
v_tag_2931_ = 0;
struct lean_results_1 _res = {v___x_2930_, v_tag_2931_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11___boxed(lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_x_3041_, lean_object* v_x_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_){
_start:
{
lean_object* v_res_3046_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11(v_a_3039_, v_a_3040_, v_x_3041_, v_x_3042_, v___y_3043_, v___y_3044_);
v_res_3046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3046_, 0, _res.v0);
}
lean_dec(v___y_3044_);
lean_dec_ref(v___y_3043_);
lean_dec(v_a_3040_);
lean_dec(v_a_3039_);
return v_res_3046_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0(uint8_t v_suppressElabErrors_3048_, lean_object* v_x_3049_){
_start:
{
if (lean_obj_tag(v_x_3049_) == 1)
{
lean_object* v_pre_3050_; 
v_pre_3050_ = lean_ctor_get(v_x_3049_, 0);
if (lean_obj_tag(v_pre_3050_) == 0)
{
lean_object* v_str_3051_; lean_object* v___x_3052_; uint8_t v___x_3053_; 
v_str_3051_ = lean_ctor_get(v_x_3049_, 1);
v___x_3052_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___closed__0));
v___x_3053_ = lean_string_dec_eq(v_str_3051_, v___x_3052_);
if (v___x_3053_ == 0)
{
return v___x_3053_;
}
else
{
return v_suppressElabErrors_3048_;
}
}
else
{
uint8_t v___x_3054_; 
v___x_3054_ = 0;
return v___x_3054_;
}
}
else
{
uint8_t v___x_3055_; 
v___x_3055_ = 0;
return v___x_3055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___boxed(lean_object* v_suppressElabErrors_3056_, lean_object* v_x_3057_){
_start:
{
uint8_t v_suppressElabErrors_boxed_3058_; uint8_t v_res_3059_; lean_object* v_r_3060_; 
v_suppressElabErrors_boxed_3058_ = lean_unbox(v_suppressElabErrors_3056_);
v_res_3059_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0(v_suppressElabErrors_boxed_3058_, v_x_3057_);
lean_dec(v_x_3057_);
v_r_3060_ = lean_box(v_res_3059_);
return v_r_3060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28(lean_object* v_ref_3061_, lean_object* v_msgData_3062_, uint8_t v_severity_3063_, uint8_t v_isSilent_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_){
_start:
{
lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; uint8_t v___y_3074_; uint8_t v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3114_; uint8_t v___y_3115_; uint8_t v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3134_; uint8_t v___y_3135_; uint8_t v___y_3136_; lean_object* v___y_3137_; uint8_t v___y_3141_; uint8_t v___y_3142_; uint8_t v___x_3150_; uint8_t v___y_3152_; uint8_t v___x_3162_; 
v___x_3150_ = 2;
v___x_3162_ = l_Lean_instBEqMessageSeverity_beq(v_severity_3063_, v___x_3150_);
if (v___x_3162_ == 0)
{
v___y_3152_ = v___x_3162_;
goto v___jp_3151_;
}
else
{
uint8_t v___x_3163_; 
lean_inc_ref(v_msgData_3062_);
v___x_3163_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_3062_);
if (v___x_3163_ == 0)
{
v___y_3152_ = v___x_3163_;
goto v___jp_3151_;
}
else
{
lean_object* v___x_3164_; uint8_t v_tag_3165_; 
lean_dec_ref(v_msgData_3062_);
v___x_3164_ = lean_box(0);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v___x_3164_, v_tag_3165_};
return _res;
}
}
v___jp_3068_:
{
lean_object* v___y_3077_; uint8_t v___y_3078_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_3076_);
v___y_3077_ = _res.v0;
v___y_3078_ = _res.v1;
}
if (v___y_3078_ == 0)
{
lean_object* v_currNamespace_3079_; lean_object* v___y_3080_; uint8_t v___y_3081_; 
v_currNamespace_3079_ = lean_ctor_get(v___y_3077_, 2);
lean_inc(v_currNamespace_3079_);
lean_dec(v___y_3077_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_3076_);
v___y_3080_ = _res.v0;
v___y_3081_ = _res.v1;
}
if (v___y_3081_ == 0)
{
lean_object* v_openDecls_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v_env_3087_; lean_object* v_messages_3088_; lean_object* v_scopes_3089_; lean_object* v_usedQuotCtxts_3090_; lean_object* v_nextMacroScope_3091_; lean_object* v_maxRecDepth_3092_; lean_object* v_ngen_3093_; lean_object* v_auxDeclNGen_3094_; lean_object* v_infoState_3095_; lean_object* v_traceState_3096_; lean_object* v_snapshotTasks_3097_; lean_object* v_prevLinterStates_3098_; lean_object* v_codeQualityEntryTasks_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3110_; 
v_openDecls_3082_ = lean_ctor_get(v___y_3080_, 3);
lean_inc(v_openDecls_3082_);
lean_dec(v___y_3080_);
v___x_3083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3083_, 0, v_currNamespace_3079_);
lean_ctor_set(v___x_3083_, 1, v_openDecls_3082_);
v___x_3084_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
lean_ctor_set(v___x_3084_, 1, v___y_3069_);
lean_inc_ref(v___y_3071_);
lean_inc_ref(v___y_3073_);
v___x_3085_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_3085_, 0, v___y_3073_);
lean_ctor_set(v___x_3085_, 1, v___y_3072_);
lean_ctor_set(v___x_3085_, 2, v___y_3070_);
lean_ctor_set(v___x_3085_, 3, v___y_3071_);
lean_ctor_set(v___x_3085_, 4, v___x_3084_);
lean_ctor_set_uint8(v___x_3085_, sizeof(void*)*5, v___y_3075_);
lean_ctor_set_uint8(v___x_3085_, sizeof(void*)*5 + 1, v___y_3074_);
lean_ctor_set_uint8(v___x_3085_, sizeof(void*)*5 + 2, v_isSilent_3064_);
v___x_3086_ = lean_st_ref_take(v___y_3076_);
v_env_3087_ = lean_ctor_get(v___x_3086_, 0);
v_messages_3088_ = lean_ctor_get(v___x_3086_, 1);
v_scopes_3089_ = lean_ctor_get(v___x_3086_, 2);
v_usedQuotCtxts_3090_ = lean_ctor_get(v___x_3086_, 3);
v_nextMacroScope_3091_ = lean_ctor_get(v___x_3086_, 4);
v_maxRecDepth_3092_ = lean_ctor_get(v___x_3086_, 5);
v_ngen_3093_ = lean_ctor_get(v___x_3086_, 6);
v_auxDeclNGen_3094_ = lean_ctor_get(v___x_3086_, 7);
v_infoState_3095_ = lean_ctor_get(v___x_3086_, 8);
v_traceState_3096_ = lean_ctor_get(v___x_3086_, 9);
v_snapshotTasks_3097_ = lean_ctor_get(v___x_3086_, 10);
v_prevLinterStates_3098_ = lean_ctor_get(v___x_3086_, 11);
v_codeQualityEntryTasks_3099_ = lean_ctor_get(v___x_3086_, 12);
v_isSharedCheck_3110_ = !lean_is_exclusive(v___x_3086_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3101_ = v___x_3086_;
v_isShared_3102_ = v_isSharedCheck_3110_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3099_);
lean_inc(v_prevLinterStates_3098_);
lean_inc(v_snapshotTasks_3097_);
lean_inc(v_traceState_3096_);
lean_inc(v_infoState_3095_);
lean_inc(v_auxDeclNGen_3094_);
lean_inc(v_ngen_3093_);
lean_inc(v_maxRecDepth_3092_);
lean_inc(v_nextMacroScope_3091_);
lean_inc(v_usedQuotCtxts_3090_);
lean_inc(v_scopes_3089_);
lean_inc(v_messages_3088_);
lean_inc(v_env_3087_);
lean_dec(v___x_3086_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3110_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3106_; 
v___x_3103_ = lean_box(0);
v___x_3104_ = l_Lean_MessageLog_add(v___x_3085_, v_messages_3088_);
if (v_isShared_3102_ == 0)
{
lean_ctor_set(v___x_3101_, 1, v___x_3104_);
v___x_3106_ = v___x_3101_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v_env_3087_);
lean_ctor_set(v_reuseFailAlloc_3109_, 1, v___x_3104_);
lean_ctor_set(v_reuseFailAlloc_3109_, 2, v_scopes_3089_);
lean_ctor_set(v_reuseFailAlloc_3109_, 3, v_usedQuotCtxts_3090_);
lean_ctor_set(v_reuseFailAlloc_3109_, 4, v_nextMacroScope_3091_);
lean_ctor_set(v_reuseFailAlloc_3109_, 5, v_maxRecDepth_3092_);
lean_ctor_set(v_reuseFailAlloc_3109_, 6, v_ngen_3093_);
lean_ctor_set(v_reuseFailAlloc_3109_, 7, v_auxDeclNGen_3094_);
lean_ctor_set(v_reuseFailAlloc_3109_, 8, v_infoState_3095_);
lean_ctor_set(v_reuseFailAlloc_3109_, 9, v_traceState_3096_);
lean_ctor_set(v_reuseFailAlloc_3109_, 10, v_snapshotTasks_3097_);
lean_ctor_set(v_reuseFailAlloc_3109_, 11, v_prevLinterStates_3098_);
lean_ctor_set(v_reuseFailAlloc_3109_, 12, v_codeQualityEntryTasks_3099_);
v___x_3106_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
lean_object* v___x_3107_; uint8_t v_tag_3108_; 
v___x_3107_ = lean_st_ref_put(v___y_3076_, v___x_3106_);
v_tag_3108_ = 0;
struct lean_results_1 _res = {v___x_3103_, v_tag_3108_};
return _res;
}
}
}
else
{
uint8_t v_tag_3111_; 
lean_dec(v_currNamespace_3079_);
lean_dec_ref(v___y_3072_);
lean_dec(v___y_3070_);
lean_dec_ref(v___y_3069_);
v_tag_3111_ = 1;
struct lean_results_1 _res = {v___y_3080_, v_tag_3111_};
return _res;
}
}
else
{
uint8_t v_tag_3112_; 
lean_dec_ref(v___y_3072_);
lean_dec(v___y_3070_);
lean_dec_ref(v___y_3069_);
v_tag_3112_ = 1;
struct lean_results_1 _res = {v___y_3077_, v_tag_3112_};
return _res;
}
}
v___jp_3113_:
{
lean_object* v_fileName_3118_; lean_object* v_fileMap_3119_; uint8_t v_suppressElabErrors_3120_; lean_object* v___x_3121_; lean_object* v___f_3122_; lean_object* v___x_3123_; lean_object* v___y_3124_; uint8_t v___y_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; 
v_fileName_3118_ = lean_ctor_get(v___y_3065_, 0);
v_fileMap_3119_ = lean_ctor_get(v___y_3065_, 1);
v_suppressElabErrors_3120_ = lean_ctor_get_uint8(v___y_3065_, sizeof(void*)*10);
v___x_3121_ = lean_box(v_suppressElabErrors_3120_);
v___f_3122_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3122_, 0, v___x_3121_);
v___x_3123_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_3062_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__6___redArg(v___x_3123_, v___y_3066_);
v___y_3124_ = _res.v0;
v___y_3125_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_3119_, 2);
v___x_3126_ = l_Lean_FileMap_toPosition(v_fileMap_3119_, v___y_3114_);
lean_dec(v___y_3114_);
v___x_3127_ = l_Lean_FileMap_toPosition(v_fileMap_3119_, v___y_3117_);
lean_dec(v___y_3117_);
v___x_3128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3127_);
v___x_3129_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__1_spec__2___closed__7));
if (v_suppressElabErrors_3120_ == 0)
{
lean_dec_ref(v___f_3122_);
v___y_3069_ = v___y_3124_;
v___y_3070_ = v___x_3128_;
v___y_3071_ = v___x_3129_;
v___y_3072_ = v___x_3126_;
v___y_3073_ = v_fileName_3118_;
v___y_3074_ = v___y_3115_;
v___y_3075_ = v___y_3116_;
v___y_3076_ = v___y_3066_;
goto v___jp_3068_;
}
else
{
uint8_t v___x_3130_; 
lean_inc(v___y_3124_);
v___x_3130_ = l_Lean_MessageData_hasTag(v___f_3122_, v___y_3124_);
if (v___x_3130_ == 0)
{
lean_object* v___x_3131_; uint8_t v_tag_3132_; 
lean_dec_ref_known(v___x_3128_, 1);
lean_dec_ref(v___x_3126_);
lean_dec(v___y_3124_);
v___x_3131_ = lean_box(0);
v_tag_3132_ = 0;
struct lean_results_1 _res = {v___x_3131_, v_tag_3132_};
return _res;
}
else
{
v___y_3069_ = v___y_3124_;
v___y_3070_ = v___x_3128_;
v___y_3071_ = v___x_3129_;
v___y_3072_ = v___x_3126_;
v___y_3073_ = v_fileName_3118_;
v___y_3074_ = v___y_3115_;
v___y_3075_ = v___y_3116_;
v___y_3076_ = v___y_3066_;
goto v___jp_3068_;
}
}
}
v___jp_3133_:
{
lean_object* v___x_3138_; 
v___x_3138_ = l_Lean_Syntax_getTailPos_x3f(v___y_3134_, v___y_3136_);
lean_dec(v___y_3134_);
if (!lean_is_scalar(v___x_3138_))
{
lean_object* v_val_3139_; 
v_val_3139_ = lean_ctor_get(v___x_3138_, 0);
lean_inc(v_val_3139_);
lean_dec_ref_known(v___x_3138_, 1);
v___y_3114_ = v___y_3137_;
v___y_3115_ = v___y_3135_;
v___y_3116_ = v___y_3136_;
v___y_3117_ = v_val_3139_;
goto v___jp_3113_;
}
else
{
lean_inc(v___y_3137_);
v___y_3114_ = v___y_3137_;
v___y_3115_ = v___y_3135_;
v___y_3116_ = v___y_3136_;
v___y_3117_ = v___y_3137_;
goto v___jp_3113_;
}
}
v___jp_3140_:
{
lean_object* v___y_3143_; uint8_t v___y_3144_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_3065_);
v___y_3143_ = _res.v0;
v___y_3144_ = _res.v1;
}
if (v___y_3144_ == 0)
{
lean_object* v_ref_3145_; lean_object* v___x_3146_; 
v_ref_3145_ = l_Lean_replaceRef(v_ref_3061_, v___y_3143_);
lean_dec(v___y_3143_);
v___x_3146_ = l_Lean_Syntax_getPos_x3f(v_ref_3145_, v___y_3141_);
if (!lean_is_scalar(v___x_3146_))
{
lean_object* v_val_3148_; 
v_val_3148_ = lean_ctor_get(v___x_3146_, 0);
lean_inc(v_val_3148_);
lean_dec_ref_known(v___x_3146_, 1);
v___y_3134_ = v_ref_3145_;
v___y_3135_ = v___y_3142_;
v___y_3136_ = v___y_3141_;
v___y_3137_ = v_val_3148_;
goto v___jp_3133_;
}
else
{
lean_object* v___x_3147_; 
v___x_3147_ = lean_unsigned_to_nat(0u);
v___y_3134_ = v_ref_3145_;
v___y_3135_ = v___y_3142_;
v___y_3136_ = v___y_3141_;
v___y_3137_ = v___x_3147_;
goto v___jp_3133_;
}
}
else
{
uint8_t v_tag_3149_; 
lean_dec_ref(v_msgData_3062_);
v_tag_3149_ = 1;
struct lean_results_1 _res = {v___y_3143_, v_tag_3149_};
return _res;
}
}
v___jp_3151_:
{
lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v_scopes_3155_; lean_object* v___x_3156_; lean_object* v_opts_3157_; uint8_t v___x_3158_; uint8_t v___x_3159_; 
v___x_3153_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3154_ = lean_st_ref_get(v___y_3066_);
v_scopes_3155_ = lean_ctor_get(v___x_3154_, 2);
lean_inc(v_scopes_3155_);
lean_dec(v___x_3154_);
v___x_3156_ = l_List_head_x21___redArg(v___x_3153_, v_scopes_3155_);
lean_dec(v_scopes_3155_);
v_opts_3157_ = lean_ctor_get(v___x_3156_, 1);
lean_inc_ref(v_opts_3157_);
lean_dec(v___x_3156_);
v___x_3158_ = 1;
v___x_3159_ = l_Lean_instBEqMessageSeverity_beq(v_severity_3063_, v___x_3158_);
if (v___x_3159_ == 0)
{
lean_dec_ref(v_opts_3157_);
v___y_3141_ = v___y_3152_;
v___y_3142_ = v_severity_3063_;
goto v___jp_3140_;
}
else
{
lean_object* v___x_3160_; uint8_t v___x_3161_; 
v___x_3160_ = l_Lean_warningAsError;
v___x_3161_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__17(v_opts_3157_, v___x_3160_);
lean_dec_ref(v_opts_3157_);
if (v___x_3161_ == 0)
{
v___y_3141_ = v___y_3152_;
v___y_3142_ = v_severity_3063_;
goto v___jp_3140_;
}
else
{
v___y_3141_ = v___y_3152_;
v___y_3142_ = v___x_3150_;
goto v___jp_3140_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28___boxed(lean_object* v_ref_3166_, lean_object* v_msgData_3167_, lean_object* v_severity_3168_, lean_object* v_isSilent_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_){
_start:
{
uint8_t v_severity_boxed_3173_; uint8_t v_isSilent_boxed_3174_; lean_object* v_res_3175_; 
v_severity_boxed_3173_ = lean_unbox(v_severity_3168_);
v_isSilent_boxed_3174_ = lean_unbox(v_isSilent_3169_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28(v_ref_3166_, v_msgData_3167_, v_severity_boxed_3173_, v_isSilent_boxed_3174_, v___y_3170_, v___y_3171_);
v_res_3175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3175_, 0, _res.v0);
}
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v_ref_3166_);
return v_res_3175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24(lean_object* v_msgData_3176_, uint8_t v_severity_3177_, uint8_t v_isSilent_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_){
_start:
{
lean_object* v___y_3182_; uint8_t v___y_3183_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_3179_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
if (v___y_3183_ == 0)
{
lean_object* v___y_3184_; uint8_t v___y_3185_; 
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24_spec__28(v___y_3182_, v_msgData_3176_, v_severity_3177_, v_isSilent_3178_, v___y_3179_, v___y_3180_);
v___y_3184_ = _res.v0;
v___y_3185_ = _res.v1;
}
lean_dec(v___y_3182_);
struct lean_results_1 _res = {v___y_3184_, v___y_3185_};
return _res;
}
else
{
uint8_t v_tag_3186_; 
lean_dec_ref(v_msgData_3176_);
v_tag_3186_ = 1;
struct lean_results_1 _res = {v___y_3182_, v_tag_3186_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24___boxed(lean_object* v_msgData_3187_, lean_object* v_severity_3188_, lean_object* v_isSilent_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_){
_start:
{
uint8_t v_severity_boxed_3193_; uint8_t v_isSilent_boxed_3194_; lean_object* v_res_3195_; 
v_severity_boxed_3193_ = lean_unbox(v_severity_3188_);
v_isSilent_boxed_3194_ = lean_unbox(v_isSilent_3189_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24(v_msgData_3187_, v_severity_boxed_3193_, v_isSilent_boxed_3194_, v___y_3190_, v___y_3191_);
v_res_3195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3195_, 0, _res.v0);
}
lean_dec(v___y_3191_);
lean_dec_ref(v___y_3190_);
return v_res_3195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12(lean_object* v_msgData_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_){
_start:
{
uint8_t v___x_3200_; uint8_t v___x_3201_; 
v___x_3200_ = 0;
v___x_3201_ = 0;
return l_Lean_log___at___00Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12_spec__24(v_msgData_3196_, v___x_3200_, v___x_3201_, v___y_3197_, v___y_3198_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12___boxed(lean_object* v_msgData_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_){
_start:
{
lean_object* v_res_3208_; 
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12(v_msgData_3204_, v___y_3205_, v___y_3206_);
v_res_3208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3208_, 0, _res.v0);
}
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
return v_res_3208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg(lean_object* v_init_3209_, lean_object* v_x_3210_){
_start:
{
if (!lean_is_scalar(v_x_3210_))
{
lean_object* v_k_3212_; lean_object* v_v_3213_; lean_object* v_l_3214_; lean_object* v_r_3215_; lean_object* v___y_3216_; uint8_t v___y_3217_; lean_object* v_a_3218_; lean_object* v___x_3219_; 
v_k_3212_ = lean_ctor_get(v_x_3210_, 1);
lean_inc(v_k_3212_);
v_v_3213_ = lean_ctor_get(v_x_3210_, 2);
lean_inc(v_v_3213_);
v_l_3214_ = lean_ctor_get(v_x_3210_, 3);
lean_inc(v_l_3214_);
v_r_3215_ = lean_ctor_get(v_x_3210_, 4);
lean_inc(v_r_3215_);
lean_dec_ref_known(v_x_3210_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg(v_init_3209_, v_l_3214_);
v___y_3216_ = _res.v0;
v___y_3217_ = _res.v1;
}
v_a_3218_ = lean_ctor_get(v___y_3216_, 0);
lean_inc(v_a_3218_);
lean_dec(v___y_3216_);
v___x_3219_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_3212_, v_v_3213_, v_a_3218_);
v_init_3209_ = v___x_3219_;
v_x_3210_ = v_r_3215_;
goto _start;
}
else
{
lean_object* v___x_3222_; uint8_t v_tag_3223_; 
v___x_3222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3222_, 0, v_init_3209_);
v_tag_3223_ = 0;
struct lean_results_1 _res = {v___x_3222_, v_tag_3223_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg___boxed(lean_object* v_init_3224_, lean_object* v_x_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v_res_3227_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg(v_init_3224_, v_x_3225_);
v_res_3227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3227_, 0, _res.v0);
}
return v_res_3227_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(uint8_t v___x_3228_, lean_object* v_x1_3229_, lean_object* v_x2_3230_){
_start:
{
lean_object* v_fst_3231_; lean_object* v_fst_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; uint8_t v___x_3235_; 
v_fst_3231_ = lean_ctor_get(v_x1_3229_, 0);
lean_inc(v_fst_3231_);
lean_dec_ref(v_x1_3229_);
v_fst_3232_ = lean_ctor_get(v_x2_3230_, 0);
lean_inc(v_fst_3232_);
lean_dec_ref(v_x2_3230_);
v___x_3233_ = l_Lean_Name_toString(v_fst_3231_, v___x_3228_);
v___x_3234_ = l_Lean_Name_toString(v_fst_3232_, v___x_3228_);
v___x_3235_ = lean_string_dec_lt(v___x_3233_, v___x_3234_);
lean_dec_ref(v___x_3234_);
lean_dec_ref(v___x_3233_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0___boxed(lean_object* v___x_3236_, lean_object* v_x1_3237_, lean_object* v_x2_3238_){
_start:
{
uint8_t v___x_15602__boxed_3239_; uint8_t v_res_3240_; lean_object* v_r_3241_; 
v___x_15602__boxed_3239_ = lean_unbox(v___x_3236_);
v_res_3240_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(v___x_15602__boxed_3239_, v_x1_3237_, v_x2_3238_);
v_r_3241_ = lean_box(v_res_3240_);
return v_r_3241_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg(lean_object* v_as_3242_, size_t v_lo_3243_, size_t v_hi_3244_, size_t v_i_3245_, size_t v_k_3246_){
_start:
{
uint8_t v___x_3247_; 
v___x_3247_ = lean_usize_dec_lt(v_k_3246_, v_hi_3244_);
if (v___x_3247_ == 0)
{
uint8_t v___x_3248_; 
v___x_3248_ = lean_usize_dec_eq(v_lo_3243_, v_hi_3244_);
if (v___x_3248_ == 0)
{
lean_object* v_as_3249_; uint8_t v___x_3250_; 
v_as_3249_ = lean_array_uswap(v_as_3242_, v_i_3245_, v_hi_3244_);
v___x_3250_ = lean_usize_dec_le(v_hi_3244_, v_i_3245_);
if (v___x_3250_ == 0)
{
lean_object* v___x_3251_; size_t v___x_3252_; size_t v___x_3253_; 
v___x_3251_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg(v_as_3249_, v_lo_3243_, v_i_3245_, v_lo_3243_, v_lo_3243_);
v___x_3252_ = ((size_t)1ULL);
v___x_3253_ = lean_usize_add(v_i_3245_, v___x_3252_);
v_as_3242_ = v___x_3251_;
v_lo_3243_ = v___x_3253_;
v_i_3245_ = v___x_3253_;
v_k_3246_ = v___x_3253_;
goto _start;
}
else
{
return v_as_3249_;
}
}
else
{
return v_as_3242_;
}
}
else
{
lean_object* v___y_3256_; uint8_t v___x_3268_; 
v___x_3268_ = lean_usize_dec_eq(v_k_3246_, v_lo_3243_);
if (v___x_3268_ == 0)
{
v___y_3256_ = v_as_3242_;
goto v___jp_3255_;
}
else
{
size_t v___x_3269_; size_t v___x_3270_; size_t v___x_3271_; size_t v_mid_3272_; lean_object* v___y_3274_; lean_object* v___y_3280_; lean_object* v___x_3285_; lean_object* v___x_3286_; uint8_t v___x_3287_; 
v___x_3269_ = lean_usize_sub(v_hi_3244_, v_lo_3243_);
v___x_3270_ = ((size_t)1ULL);
v___x_3271_ = lean_usize_shift_right(v___x_3269_, v___x_3270_);
v_mid_3272_ = lean_usize_add(v_lo_3243_, v___x_3271_);
v___x_3285_ = lean_array_uget_borrowed(v_as_3242_, v_mid_3272_);
v___x_3286_ = lean_array_uget_borrowed(v_as_3242_, v_lo_3243_);
lean_inc(v___x_3286_);
lean_inc(v___x_3285_);
v___x_3287_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(v___x_3247_, v___x_3285_, v___x_3286_);
if (v___x_3287_ == 0)
{
v___y_3280_ = v_as_3242_;
goto v___jp_3279_;
}
else
{
lean_object* v___x_3288_; 
v___x_3288_ = lean_array_uswap(v_as_3242_, v_lo_3243_, v_mid_3272_);
v___y_3280_ = v___x_3288_;
goto v___jp_3279_;
}
v___jp_3273_:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; uint8_t v___x_3277_; 
v___x_3275_ = lean_array_uget_borrowed(v___y_3274_, v_mid_3272_);
v___x_3276_ = lean_array_uget_borrowed(v___y_3274_, v_hi_3244_);
lean_inc(v___x_3276_);
lean_inc(v___x_3275_);
v___x_3277_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(v___x_3247_, v___x_3275_, v___x_3276_);
if (v___x_3277_ == 0)
{
v___y_3256_ = v___y_3274_;
goto v___jp_3255_;
}
else
{
lean_object* v___x_3278_; 
v___x_3278_ = lean_array_uswap(v___y_3274_, v_mid_3272_, v_hi_3244_);
v___y_3256_ = v___x_3278_;
goto v___jp_3255_;
}
}
v___jp_3279_:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; uint8_t v___x_3283_; 
v___x_3281_ = lean_array_uget_borrowed(v___y_3280_, v_hi_3244_);
v___x_3282_ = lean_array_uget_borrowed(v___y_3280_, v_lo_3243_);
lean_inc(v___x_3282_);
lean_inc(v___x_3281_);
v___x_3283_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(v___x_3247_, v___x_3281_, v___x_3282_);
if (v___x_3283_ == 0)
{
v___y_3274_ = v___y_3280_;
goto v___jp_3273_;
}
else
{
lean_object* v___x_3284_; 
v___x_3284_ = lean_array_uswap(v___y_3280_, v_lo_3243_, v_hi_3244_);
v___y_3274_ = v___x_3284_;
goto v___jp_3273_;
}
}
}
v___jp_3255_:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3257_ = lean_array_uget_borrowed(v___y_3256_, v_k_3246_);
v___x_3258_ = lean_array_uget_borrowed(v___y_3256_, v_hi_3244_);
lean_inc(v___x_3258_);
lean_inc(v___x_3257_);
v___x_3259_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___lam__0(v___x_3247_, v___x_3257_, v___x_3258_);
if (v___x_3259_ == 0)
{
size_t v___x_3260_; size_t v___x_3261_; 
v___x_3260_ = ((size_t)1ULL);
v___x_3261_ = lean_usize_add(v_k_3246_, v___x_3260_);
v_as_3242_ = v___y_3256_;
v_k_3246_ = v___x_3261_;
goto _start;
}
else
{
lean_object* v___x_3263_; size_t v___x_3264_; size_t v___x_3265_; size_t v___x_3266_; 
v___x_3263_ = lean_array_uswap(v___y_3256_, v_i_3245_, v_k_3246_);
v___x_3264_ = ((size_t)1ULL);
v___x_3265_ = lean_usize_add(v_i_3245_, v___x_3264_);
v___x_3266_ = lean_usize_add(v_k_3246_, v___x_3264_);
v_as_3242_ = v___x_3263_;
v_i_3245_ = v___x_3265_;
v_k_3246_ = v___x_3266_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg___boxed(lean_object* v_as_3289_, lean_object* v_lo_3290_, lean_object* v_hi_3291_, lean_object* v_i_3292_, lean_object* v_k_3293_){
_start:
{
size_t v_lo_boxed_3294_; size_t v_hi_boxed_3295_; size_t v_i_boxed_3296_; size_t v_k_boxed_3297_; lean_object* v_res_3298_; 
v_lo_boxed_3294_ = lean_unbox_usize(v_lo_3290_);
lean_dec(v_lo_3290_);
v_hi_boxed_3295_ = lean_unbox_usize(v_hi_3291_);
lean_dec(v_hi_3291_);
v_i_boxed_3296_ = lean_unbox_usize(v_i_3292_);
lean_dec(v_i_3292_);
v_k_boxed_3297_ = lean_unbox_usize(v_k_3293_);
lean_dec(v_k_3293_);
v_res_3298_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg(v_as_3289_, v_lo_boxed_3294_, v_hi_boxed_3295_, v_i_boxed_3296_, v_k_boxed_3297_);
return v_res_3298_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22(lean_object* v_init_3299_, lean_object* v_x_3300_){
_start:
{
if (!lean_is_scalar(v_x_3300_))
{
lean_object* v_k_3301_; lean_object* v_v_3302_; lean_object* v_l_3303_; lean_object* v_r_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; 
v_k_3301_ = lean_ctor_get(v_x_3300_, 1);
v_v_3302_ = lean_ctor_get(v_x_3300_, 2);
v_l_3303_ = lean_ctor_get(v_x_3300_, 3);
v_r_3304_ = lean_ctor_get(v_x_3300_, 4);
v___x_3305_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22(v_init_3299_, v_l_3303_);
lean_inc(v_v_3302_);
lean_inc(v_k_3301_);
v___x_3306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3306_, 0, v_k_3301_);
lean_ctor_set(v___x_3306_, 1, v_v_3302_);
v___x_3307_ = lean_array_push(v___x_3305_, v___x_3306_);
v_init_3299_ = v___x_3307_;
v_x_3300_ = v_r_3304_;
goto _start;
}
else
{
return v_init_3299_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22___boxed(lean_object* v_init_3309_, lean_object* v_x_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22(v_init_3309_, v_x_3310_);
lean_dec(v_x_3310_);
return v_res_3311_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___lam__0(lean_object* v_x1_3312_, lean_object* v_x2_3313_){
_start:
{
lean_object* v_fst_3314_; lean_object* v_fst_3315_; uint8_t v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; uint8_t v___x_3319_; 
v_fst_3314_ = lean_ctor_get(v_x1_3312_, 0);
lean_inc(v_fst_3314_);
lean_dec_ref(v_x1_3312_);
v_fst_3315_ = lean_ctor_get(v_x2_3313_, 0);
lean_inc(v_fst_3315_);
lean_dec_ref(v_x2_3313_);
v___x_3316_ = 1;
v___x_3317_ = l_Lean_Name_toString(v_fst_3314_, v___x_3316_);
v___x_3318_ = l_Lean_Name_toString(v_fst_3315_, v___x_3316_);
v___x_3319_ = lean_string_dec_lt(v___x_3317_, v___x_3318_);
lean_dec_ref(v___x_3318_);
lean_dec_ref(v___x_3317_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___lam__0___boxed(lean_object* v_x1_3320_, lean_object* v_x2_3321_){
_start:
{
uint8_t v_res_3322_; lean_object* v_r_3323_; 
v_res_3322_ = l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___lam__0(v_x1_3320_, v_x2_3321_);
v_r_3323_ = lean_box(v_res_3322_);
return v_r_3323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg(lean_object* v_as_3324_, size_t v_sz_3325_, size_t v_i_3326_, lean_object* v_b_3327_){
_start:
{
uint8_t v___x_3329_; 
v___x_3329_ = lean_usize_dec_lt(v_i_3326_, v_sz_3325_);
if (v___x_3329_ == 0)
{
uint8_t v_tag_3330_; 
v_tag_3330_ = 0;
struct lean_results_1 _res = {v_b_3327_, v_tag_3330_};
return _res;
}
else
{
lean_object* v_a_3331_; lean_object* v_fst_3332_; lean_object* v_snd_3333_; lean_object* v_found_3334_; size_t v___x_3335_; size_t v___x_3336_; 
v_a_3331_ = lean_array_uget_borrowed(v_as_3324_, v_i_3326_);
v_fst_3332_ = lean_ctor_get(v_a_3331_, 0);
v_snd_3333_ = lean_ctor_get(v_a_3331_, 1);
lean_inc(v_snd_3333_);
lean_inc(v_fst_3332_);
v_found_3334_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3332_, v_snd_3333_, v_b_3327_);
v___x_3335_ = ((size_t)1ULL);
v___x_3336_ = lean_usize_add(v_i_3326_, v___x_3335_);
v_i_3326_ = v___x_3336_;
v_b_3327_ = v_found_3334_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg___boxed(lean_object* v_as_3339_, lean_object* v_sz_3340_, lean_object* v_i_3341_, lean_object* v_b_3342_, lean_object* v___y_3343_){
_start:
{
size_t v_sz_boxed_3344_; size_t v_i_boxed_3345_; lean_object* v_res_3346_; 
v_sz_boxed_3344_ = lean_unbox_usize(v_sz_3340_);
lean_dec(v_sz_3340_);
v_i_boxed_3345_ = lean_unbox_usize(v_i_3341_);
lean_dec(v_i_3341_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg(v_as_3339_, v_sz_boxed_3344_, v_i_boxed_3345_, v_b_3342_);
v_res_3346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3346_, 0, _res.v0);
}
lean_dec_ref(v_as_3339_);
return v_res_3346_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__18(lean_object* v_as_3347_, size_t v_sz_3348_, size_t v_i_3349_, lean_object* v_b_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
uint8_t v___x_3354_; 
v___x_3354_ = lean_usize_dec_lt(v_i_3349_, v_sz_3348_);
if (v___x_3354_ == 0)
{
uint8_t v_tag_3355_; 
v_tag_3355_ = 0;
struct lean_results_1 _res = {v_b_3350_, v_tag_3355_};
return _res;
}
else
{
lean_object* v_a_3356_; size_t v_sz_3357_; size_t v___x_3358_; lean_object* v___y_3359_; uint8_t v___y_3360_; 
v_a_3356_ = lean_array_uget_borrowed(v_as_3347_, v_i_3349_);
v_sz_3357_ = lean_array_size(v_a_3356_);
v___x_3358_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg(v_a_3356_, v_sz_3357_, v___x_3358_, v_b_3350_);
v___y_3359_ = _res.v0;
v___y_3360_ = _res.v1;
}
if (v___y_3360_ == 0)
{
size_t v___x_3361_; size_t v___x_3362_; 
v___x_3361_ = ((size_t)1ULL);
v___x_3362_ = lean_usize_add(v_i_3349_, v___x_3361_);
v_i_3349_ = v___x_3362_;
v_b_3350_ = v___y_3359_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3359_, v___y_3360_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__18___boxed(lean_object* v_as_3365_, lean_object* v_sz_3366_, lean_object* v_i_3367_, lean_object* v_b_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_){
_start:
{
size_t v_sz_boxed_3372_; size_t v_i_boxed_3373_; lean_object* v_res_3374_; 
v_sz_boxed_3372_ = lean_unbox_usize(v_sz_3366_);
lean_dec(v_sz_3366_);
v_i_boxed_3373_ = lean_unbox_usize(v_i_3367_);
lean_dec(v_i_3367_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__18(v_as_3365_, v_sz_boxed_3372_, v_i_boxed_3373_, v_b_3368_, v___y_3369_, v___y_3370_);
v_res_3374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3374_, 0, _res.v0);
}
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec_ref(v_as_3365_);
return v_res_3374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10(lean_object* v___y_3378_, lean_object* v___y_3379_){
_start:
{
lean_object* v___y_3382_; lean_object* v___f_3385_; lean_object* v___y_3387_; lean_object* v___y_3388_; lean_object* v___y_3389_; lean_object* v___y_3390_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v_env_3407_; lean_object* v___x_3408_; lean_object* v_toEnvExtension_3409_; lean_object* v_asyncMode_3410_; lean_object* v___x_3411_; uint8_t v___x_3412_; lean_object* v___x_3413_; lean_object* v_importedEntries_3414_; lean_object* v_state_3415_; lean_object* v_a_3417_; lean_object* v___y_3431_; uint8_t v___y_3432_; lean_object* v_a_3433_; 
v___f_3385_ = ((lean_object*)(l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__0));
v___x_3404_ = lean_box(1);
v___x_3405_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_3406_ = lean_st_ref_get(v___y_3379_);
v_env_3407_ = lean_ctor_get(v___x_3406_, 0);
lean_inc_ref(v_env_3407_);
lean_dec(v___x_3406_);
v___x_3408_ = l_Lean_Parser_Tactic_Doc_knownTacticTagExt;
v_toEnvExtension_3409_ = lean_ctor_get(v___x_3408_, 0);
v_asyncMode_3410_ = lean_ctor_get(v_toEnvExtension_3409_, 2);
v___x_3411_ = lean_box(0);
v___x_3412_ = 0;
v___x_3413_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3405_, v_toEnvExtension_3409_, v_env_3407_, v_asyncMode_3410_, v___x_3411_, v___x_3412_);
lean_dec_ref(v_env_3407_);
v_importedEntries_3414_ = lean_ctor_get(v___x_3413_, 0);
lean_inc_ref(v_importedEntries_3414_);
v_state_3415_ = lean_ctor_get(v___x_3413_, 1);
lean_inc(v_state_3415_);
lean_dec(v___x_3413_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg(v___x_3404_, v_state_3415_);
v___y_3431_ = _res.v0;
v___y_3432_ = _res.v1;
}
v_a_3433_ = lean_ctor_get(v___y_3431_, 0);
lean_inc(v_a_3433_);
lean_dec(v___y_3431_);
v_a_3417_ = v_a_3433_;
goto v___jp_3416_;
v___jp_3381_:
{
lean_object* v___x_3383_; uint8_t v_tag_3384_; 
v___x_3383_ = lean_array_to_list(v___y_3382_);
v_tag_3384_ = 0;
struct lean_results_1 _res = {v___x_3383_, v_tag_3384_};
return _res;
}
v___jp_3386_:
{
size_t v___x_3391_; lean_object* v___x_3392_; uint8_t v___x_3393_; 
v___x_3391_ = lean_usize_of_nat(v___y_3389_);
v___x_3392_ = lean_usize_to_nat(v___x_3391_);
v___x_3393_ = lean_nat_dec_eq(v___x_3392_, v___y_3389_);
lean_dec(v___x_3392_);
if (v___x_3393_ == 0)
{
lean_object* v___x_3394_; 
v___x_3394_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3385_, v___y_3389_, v___y_3388_, v___y_3387_, v___y_3390_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3390_);
lean_dec(v___y_3389_);
v___y_3382_ = v___x_3394_;
goto v___jp_3381_;
}
else
{
size_t v_lo_3395_; size_t v_hi_3396_; lean_object* v___x_3397_; 
lean_dec(v___y_3389_);
v_lo_3395_ = lean_usize_of_nat(v___y_3387_);
lean_dec(v___y_3387_);
v_hi_3396_ = lean_usize_of_nat(v___y_3390_);
lean_dec(v___y_3390_);
v___x_3397_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg(v___y_3388_, v_lo_3395_, v_hi_3396_, v_lo_3395_, v_lo_3395_);
v___y_3382_ = v___x_3397_;
goto v___jp_3381_;
}
}
v___jp_3398_:
{
uint8_t v___x_3403_; 
v___x_3403_ = lean_nat_dec_le(v___y_3402_, v___y_3399_);
if (v___x_3403_ == 0)
{
lean_dec(v___y_3399_);
lean_inc(v___y_3402_);
v___y_3387_ = v___y_3402_;
v___y_3388_ = v___y_3400_;
v___y_3389_ = v___y_3401_;
v___y_3390_ = v___y_3402_;
goto v___jp_3386_;
}
else
{
v___y_3387_ = v___y_3402_;
v___y_3388_ = v___y_3400_;
v___y_3389_ = v___y_3401_;
v___y_3390_ = v___y_3399_;
goto v___jp_3386_;
}
}
v___jp_3416_:
{
size_t v_sz_3418_; size_t v___x_3419_; lean_object* v___y_3420_; uint8_t v___y_3421_; 
v_sz_3418_ = lean_array_size(v_importedEntries_3414_);
v___x_3419_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__18(v_importedEntries_3414_, v_sz_3418_, v___x_3419_, v_a_3417_, v___y_3378_, v___y_3379_);
v___y_3420_ = _res.v0;
v___y_3421_ = _res.v1;
}
lean_dec_ref(v_importedEntries_3414_);
if (v___y_3421_ == 0)
{
lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v_arr_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3422_ = lean_unsigned_to_nat(0u);
v___x_3423_ = ((lean_object*)(l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___closed__1));
v_arr_3424_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22(v___x_3423_, v___y_3420_);
lean_dec(v___y_3420_);
v___x_3425_ = lean_array_get_size(v_arr_3424_);
v___x_3426_ = lean_nat_dec_eq(v___x_3425_, v___x_3422_);
if (v___x_3426_ == 0)
{
lean_object* v___x_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; 
v___x_3427_ = lean_unsigned_to_nat(1u);
v___x_3428_ = lean_nat_sub(v___x_3425_, v___x_3427_);
v___x_3429_ = lean_nat_dec_le(v___x_3422_, v___x_3428_);
if (v___x_3429_ == 0)
{
lean_inc(v___x_3428_);
v___y_3399_ = v___x_3428_;
v___y_3400_ = v_arr_3424_;
v___y_3401_ = v___x_3425_;
v___y_3402_ = v___x_3428_;
goto v___jp_3398_;
}
else
{
v___y_3399_ = v___x_3428_;
v___y_3400_ = v_arr_3424_;
v___y_3401_ = v___x_3425_;
v___y_3402_ = v___x_3422_;
goto v___jp_3398_;
}
}
else
{
v___y_3382_ = v_arr_3424_;
goto v___jp_3381_;
}
}
else
{
uint8_t v_tag_3430_; 
v_tag_3430_ = 1;
struct lean_results_1 _res = {v___y_3420_, v_tag_3430_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10___boxed(lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_){
_start:
{
lean_object* v_res_3437_; 
{
struct lean_results_1 _res = l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10(v___y_3434_, v___y_3435_);
v_res_3437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3437_, 0, _res.v0);
}
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
return v_res_3437_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(lean_object* v_t_3438_, lean_object* v_k_3439_, lean_object* v_fallback_3440_){
_start:
{
if (!lean_is_scalar(v_t_3438_))
{
lean_object* v_k_3441_; lean_object* v_v_3442_; lean_object* v_l_3443_; lean_object* v_r_3444_; uint8_t v___x_3445_; 
v_k_3441_ = lean_ctor_get(v_t_3438_, 1);
v_v_3442_ = lean_ctor_get(v_t_3438_, 2);
v_l_3443_ = lean_ctor_get(v_t_3438_, 3);
v_r_3444_ = lean_ctor_get(v_t_3438_, 4);
v___x_3445_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_3439_, v_k_3441_);
switch(v___x_3445_)
{
case 0:
{
v_t_3438_ = v_l_3443_;
goto _start;
}
case 1:
{
lean_inc(v_v_3442_);
return v_v_3442_;
}
case 2:
{
v_t_3438_ = v_r_3444_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_3440_);
return v_fallback_3440_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg___boxed(lean_object* v_t_3448_, lean_object* v_k_3449_, lean_object* v_fallback_3450_){
_start:
{
lean_object* v_res_3451_; 
v_res_3451_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(v_t_3448_, v_k_3449_, v_fallback_3450_);
lean_dec(v_fallback_3450_);
lean_dec(v_k_3449_);
lean_dec(v_t_3448_);
return v_res_3451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg(lean_object* v_as_3452_, size_t v_sz_3453_, size_t v_i_3454_, lean_object* v_b_3455_){
_start:
{
uint8_t v___x_3457_; 
v___x_3457_ = lean_usize_dec_lt(v_i_3454_, v_sz_3453_);
if (v___x_3457_ == 0)
{
uint8_t v_tag_3458_; 
v_tag_3458_ = 0;
struct lean_results_1 _res = {v_b_3455_, v_tag_3458_};
return _res;
}
else
{
lean_object* v_a_3459_; lean_object* v_fst_3460_; lean_object* v_snd_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; size_t v___x_3466_; size_t v___x_3467_; 
v_a_3459_ = lean_array_uget_borrowed(v_as_3452_, v_i_3454_);
v_fst_3460_ = lean_ctor_get(v_a_3459_, 0);
v_snd_3461_ = lean_ctor_get(v_a_3459_, 1);
v___x_3462_ = l_Lean_NameSet_empty;
v___x_3463_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(v_b_3455_, v_snd_3461_, v___x_3462_);
lean_inc(v_fst_3460_);
v___x_3464_ = l_Lean_NameSet_insert(v___x_3463_, v_fst_3460_);
lean_inc(v_snd_3461_);
v___x_3465_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_snd_3461_, v___x_3464_, v_b_3455_);
v___x_3466_ = ((size_t)1ULL);
v___x_3467_ = lean_usize_add(v_i_3454_, v___x_3466_);
v_i_3454_ = v___x_3467_;
v_b_3455_ = v___x_3465_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg___boxed(lean_object* v_as_3470_, lean_object* v_sz_3471_, lean_object* v_i_3472_, lean_object* v_b_3473_, lean_object* v___y_3474_){
_start:
{
size_t v_sz_boxed_3475_; size_t v_i_boxed_3476_; lean_object* v_res_3477_; 
v_sz_boxed_3475_ = lean_unbox_usize(v_sz_3471_);
lean_dec(v_sz_3471_);
v_i_boxed_3476_ = lean_unbox_usize(v_i_3472_);
lean_dec(v_i_3472_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg(v_as_3470_, v_sz_boxed_3475_, v_i_boxed_3476_, v_b_3473_);
v_res_3477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3477_, 0, _res.v0);
}
lean_dec_ref(v_as_3470_);
return v_res_3477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__2(lean_object* v_as_3478_, size_t v_sz_3479_, size_t v_i_3480_, lean_object* v_b_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
uint8_t v___x_3485_; 
v___x_3485_ = lean_usize_dec_lt(v_i_3480_, v_sz_3479_);
if (v___x_3485_ == 0)
{
uint8_t v_tag_3486_; 
v_tag_3486_ = 0;
struct lean_results_1 _res = {v_b_3481_, v_tag_3486_};
return _res;
}
else
{
lean_object* v_a_3487_; size_t v_sz_3488_; size_t v___x_3489_; lean_object* v___y_3490_; uint8_t v___y_3491_; 
v_a_3487_ = lean_array_uget_borrowed(v_as_3478_, v_i_3480_);
v_sz_3488_ = lean_array_size(v_a_3487_);
v___x_3489_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg(v_a_3487_, v_sz_3488_, v___x_3489_, v_b_3481_);
v___y_3490_ = _res.v0;
v___y_3491_ = _res.v1;
}
if (v___y_3491_ == 0)
{
size_t v___x_3492_; size_t v___x_3493_; 
v___x_3492_ = ((size_t)1ULL);
v___x_3493_ = lean_usize_add(v_i_3480_, v___x_3492_);
v_i_3480_ = v___x_3493_;
v_b_3481_ = v___y_3490_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3490_, v___y_3491_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__2___boxed(lean_object* v_as_3496_, lean_object* v_sz_3497_, lean_object* v_i_3498_, lean_object* v_b_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_){
_start:
{
size_t v_sz_boxed_3503_; size_t v_i_boxed_3504_; lean_object* v_res_3505_; 
v_sz_boxed_3503_ = lean_unbox_usize(v_sz_3497_);
lean_dec(v_sz_3497_);
v_i_boxed_3504_ = lean_unbox_usize(v_i_3498_);
lean_dec(v_i_3498_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__2(v_as_3496_, v_sz_boxed_3503_, v_i_boxed_3504_, v_b_3499_, v___y_3500_, v___y_3501_);
v_res_3505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3505_, 0, _res.v0);
}
lean_dec(v___y_3501_);
lean_dec_ref(v___y_3500_);
lean_dec_ref(v_as_3496_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__3(lean_object* v_as_3506_, size_t v_i_3507_, size_t v_stop_3508_, lean_object* v_b_3509_){
_start:
{
uint8_t v___x_3510_; 
v___x_3510_ = lean_usize_dec_eq(v_i_3507_, v_stop_3508_);
if (v___x_3510_ == 0)
{
lean_object* v___x_3511_; lean_object* v_fst_3512_; lean_object* v_snd_3513_; lean_object* v___x_3514_; size_t v___x_3515_; size_t v___x_3516_; 
v___x_3511_ = lean_array_uget_borrowed(v_as_3506_, v_i_3507_);
v_fst_3512_ = lean_ctor_get(v___x_3511_, 0);
v_snd_3513_ = lean_ctor_get(v___x_3511_, 1);
lean_inc(v_snd_3513_);
lean_inc(v_fst_3512_);
v___x_3514_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3512_, v_snd_3513_, v_b_3509_);
v___x_3515_ = ((size_t)1ULL);
v___x_3516_ = lean_usize_add(v_i_3507_, v___x_3515_);
v_i_3507_ = v___x_3516_;
v_b_3509_ = v___x_3514_;
goto _start;
}
else
{
return v_b_3509_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__3___boxed(lean_object* v_as_3518_, lean_object* v_i_3519_, lean_object* v_stop_3520_, lean_object* v_b_3521_){
_start:
{
size_t v_i_boxed_3522_; size_t v_stop_boxed_3523_; lean_object* v_res_3524_; 
v_i_boxed_3522_ = lean_unbox_usize(v_i_3519_);
lean_dec(v_i_3519_);
v_stop_boxed_3523_ = lean_unbox_usize(v_stop_3520_);
lean_dec(v_stop_3520_);
v_res_3524_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__3(v_as_3518_, v_i_boxed_3522_, v_stop_boxed_3523_, v_b_3521_);
lean_dec_ref(v_as_3518_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5(lean_object* v_as_3525_, size_t v_i_3526_, size_t v_stop_3527_, lean_object* v_b_3528_){
_start:
{
lean_object* v___y_3530_; uint8_t v___x_3534_; 
v___x_3534_ = lean_usize_dec_eq(v_i_3526_, v_stop_3527_);
if (v___x_3534_ == 0)
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; uint8_t v___x_3538_; 
v___x_3535_ = lean_array_uget_borrowed(v_as_3525_, v_i_3526_);
v___x_3536_ = lean_unsigned_to_nat(0u);
v___x_3537_ = lean_array_get_size(v___x_3535_);
v___x_3538_ = lean_nat_dec_lt(v___x_3536_, v___x_3537_);
if (v___x_3538_ == 0)
{
v___y_3530_ = v_b_3528_;
goto v___jp_3529_;
}
else
{
size_t v___x_3539_; size_t v___x_3540_; lean_object* v___x_3541_; 
v___x_3539_ = ((size_t)0ULL);
v___x_3540_ = lean_usize_of_nat(v___x_3537_);
v___x_3541_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__3(v___x_3535_, v___x_3539_, v___x_3540_, v_b_3528_);
v___y_3530_ = v___x_3541_;
goto v___jp_3529_;
}
}
else
{
return v_b_3528_;
}
v___jp_3529_:
{
size_t v___x_3531_; size_t v___x_3532_; 
v___x_3531_ = ((size_t)1ULL);
v___x_3532_ = lean_usize_add(v_i_3526_, v___x_3531_);
v_i_3526_ = v___x_3532_;
v_b_3528_ = v___y_3530_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5___boxed(lean_object* v_as_3542_, lean_object* v_i_3543_, lean_object* v_stop_3544_, lean_object* v_b_3545_){
_start:
{
size_t v_i_boxed_3546_; size_t v_stop_boxed_3547_; lean_object* v_res_3548_; 
v_i_boxed_3546_ = lean_unbox_usize(v_i_3543_);
lean_dec(v_i_3543_);
v_stop_boxed_3547_ = lean_unbox_usize(v_stop_3544_);
lean_dec(v_stop_3544_);
v_res_3548_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5(v_as_3542_, v_i_boxed_3546_, v_stop_boxed_3547_, v_b_3545_);
lean_dec_ref(v_as_3542_);
return v_res_3548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg(lean_object* v_keys_3549_, lean_object* v_vals_3550_, lean_object* v_k_3551_, lean_object* v_miss_3552_, size_t v_i_3553_){
_start:
{
size_t v___x_3554_; uint8_t v___x_3555_; 
v___x_3554_ = lean_array_size(v_keys_3549_);
v___x_3555_ = lean_usize_dec_lt(v_i_3553_, v___x_3554_);
if (v___x_3555_ == 0)
{
lean_inc(v_miss_3552_);
return v_miss_3552_;
}
else
{
lean_object* v_key_3556_; uint8_t v___x_3557_; 
v_key_3556_ = lean_array_uget_borrowed(v_keys_3549_, v_i_3553_);
v___x_3557_ = lean_name_eq(v_k_3551_, v_key_3556_);
if (v___x_3557_ == 0)
{
size_t v___x_3558_; size_t v___x_3559_; 
v___x_3558_ = ((size_t)1ULL);
v___x_3559_ = lean_usize_add(v_i_3553_, v___x_3558_);
v_i_3553_ = v___x_3559_;
goto _start;
}
else
{
lean_object* v___x_3561_; lean_object* v___x_3562_; 
v___x_3561_ = lean_array_uget_borrowed(v_vals_3550_, v_i_3553_);
lean_inc(v___x_3561_);
v___x_3562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3562_, 0, v___x_3561_);
return v___x_3562_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg___boxed(lean_object* v_keys_3563_, lean_object* v_vals_3564_, lean_object* v_k_3565_, lean_object* v_miss_3566_, lean_object* v_i_3567_){
_start:
{
size_t v_i_boxed_3568_; lean_object* v_res_3569_; 
v_i_boxed_3568_ = lean_unbox_usize(v_i_3567_);
lean_dec(v_i_3567_);
v_res_3569_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg(v_keys_3563_, v_vals_3564_, v_k_3565_, v_miss_3566_, v_i_boxed_3568_);
lean_dec(v_miss_3566_);
lean_dec(v_k_3565_);
lean_dec_ref(v_vals_3564_);
lean_dec_ref(v_keys_3563_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg(lean_object* v_x_3570_, size_t v_x_3571_, lean_object* v_x_3572_){
_start:
{
if (lean_ptr_tag(v_x_3570_) == 0)
{
lean_object* v_es_3573_; lean_object* v___x_3574_; size_t v___x_3575_; size_t v___x_3576_; lean_object* v_j_3577_; lean_object* v___x_3578_; 
v_es_3573_ = lean_ctor_get(v_x_3570_, 0);
v___x_3574_ = lean_box(2);
v___x_3575_ = ((size_t)31ULL);
v___x_3576_ = lean_usize_land(v_x_3571_, v___x_3575_);
v_j_3577_ = lean_usize_to_nat(v___x_3576_);
v___x_3578_ = lean_array_get_borrowed(v___x_3574_, v_es_3573_, v_j_3577_);
lean_dec(v_j_3577_);
switch(lean_obj_tag(v___x_3578_))
{
case 0:
{
lean_object* v_key_3579_; lean_object* v_val_3580_; uint8_t v___x_3581_; 
v_key_3579_ = lean_ctor_get(v___x_3578_, 0);
v_val_3580_ = lean_ctor_get(v___x_3578_, 1);
v___x_3581_ = lean_name_eq(v_x_3572_, v_key_3579_);
if (v___x_3581_ == 0)
{
lean_object* v___x_3582_; 
v___x_3582_ = lean_box(0);
return v___x_3582_;
}
else
{
lean_object* v___x_3583_; 
lean_inc(v_val_3580_);
v___x_3583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3583_, 0, v_val_3580_);
return v___x_3583_;
}
}
case 1:
{
lean_object* v_node_3584_; size_t v___x_3585_; size_t v___x_3586_; 
v_node_3584_ = lean_ctor_get(v___x_3578_, 0);
v___x_3585_ = ((size_t)5ULL);
v___x_3586_ = lean_usize_shift_right(v_x_3571_, v___x_3585_);
v_x_3570_ = v_node_3584_;
v_x_3571_ = v___x_3586_;
goto _start;
}
case 2:
{
lean_object* v___x_3588_; 
v___x_3588_ = lean_box(0);
return v___x_3588_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3589_; lean_object* v_vs_3590_; lean_object* v___x_3591_; size_t v_i_3592_; lean_object* v___x_3593_; 
v_ks_3589_ = lean_ctor_get(v_x_3570_, 0);
v_vs_3590_ = lean_ctor_get(v_x_3570_, 1);
v___x_3591_ = lean_box(0);
v_i_3592_ = ((size_t)0ULL);
v___x_3593_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg(v_ks_3589_, v_vs_3590_, v_x_3572_, v___x_3591_, v_i_3592_);
return v___x_3593_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_x_3594_, lean_object* v_x_3595_, lean_object* v_x_3596_){
_start:
{
size_t v_x_16036__boxed_3597_; lean_object* v_res_3598_; 
v_x_16036__boxed_3597_ = lean_unbox_usize(v_x_3595_);
lean_dec(v_x_3595_);
v_res_3598_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg(v_x_3594_, v_x_16036__boxed_3597_, v_x_3596_);
lean_dec(v_x_3596_);
lean_dec_ref(v_x_3594_);
return v_res_3598_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(lean_object* v_x_3599_, lean_object* v_x_3600_){
_start:
{
uint64_t v___y_3602_; 
if (lean_obj_tag(v_x_3600_) == 0)
{
uint64_t v___x_3605_; 
v___x_3605_ = 1723ULL;
v___y_3602_ = v___x_3605_;
goto v___jp_3601_;
}
else
{
uint64_t v_hash_3606_; 
v_hash_3606_ = lean_ctor_get_uint64(v_x_3600_, sizeof(void*)*2);
v___y_3602_ = v_hash_3606_;
goto v___jp_3601_;
}
v___jp_3601_:
{
size_t v___x_3603_; lean_object* v___x_3604_; 
v___x_3603_ = lean_uint64_to_usize(v___y_3602_);
v___x_3604_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg(v_x_3599_, v___x_3603_, v_x_3600_);
return v___x_3604_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg___boxed(lean_object* v_x_3607_, lean_object* v_x_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(v_x_3607_, v_x_3608_);
lean_dec(v_x_3608_);
lean_dec_ref(v_x_3607_);
return v_res_3609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg(lean_object* v___y_3610_){
_start:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v_env_3616_; lean_object* v___x_3617_; lean_object* v_ext_3618_; lean_object* v_toEnvExtension_3619_; lean_object* v_asyncMode_3620_; uint8_t v___x_3621_; lean_object* v___x_3622_; lean_object* v_categories_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3612_ = lean_box(1);
v___x_3613_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_3614_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3615_ = lean_st_ref_get(v___y_3610_);
v_env_3616_ = lean_ctor_get(v___x_3615_, 0);
lean_inc_ref(v_env_3616_);
lean_dec(v___x_3615_);
v___x_3617_ = l_Lean_Parser_parserExtension;
v_ext_3618_ = lean_ctor_get(v___x_3617_, 1);
v_toEnvExtension_3619_ = lean_ctor_get(v_ext_3618_, 0);
v_asyncMode_3620_ = lean_ctor_get(v_toEnvExtension_3619_, 2);
v___x_3621_ = 0;
v___x_3622_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3614_, v___x_3617_, v_env_3616_, v_asyncMode_3620_, v___x_3621_);
v_categories_3623_ = lean_ctor_get(v___x_3622_, 2);
lean_inc_ref(v_categories_3623_);
lean_dec(v___x_3622_);
v___x_3624_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1));
v___x_3625_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(v_categories_3623_, v___x_3624_);
lean_dec_ref(v_categories_3623_);
if (lean_obj_tag(v___x_3625_) == 1)
{
lean_object* v_val_3626_; lean_object* v___y_3628_; lean_object* v___x_3635_; lean_object* v_toEnvExtension_3636_; lean_object* v_exportEntriesFn_3637_; lean_object* v_asyncMode_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v_importedEntries_3641_; lean_object* v_state_3642_; lean_object* v___x_3643_; lean_object* v_exported_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; uint8_t v___x_3648_; 
v_val_3626_ = lean_ctor_get(v___x_3625_, 0);
lean_inc(v_val_3626_);
lean_dec_ref_known(v___x_3625_, 1);
v___x_3635_ = l_Lean_Parser_Tactic_Doc_tacticNameExt;
v_toEnvExtension_3636_ = lean_ctor_get(v___x_3635_, 0);
v_exportEntriesFn_3637_ = lean_ctor_get(v___x_3635_, 4);
v_asyncMode_3638_ = lean_ctor_get(v_toEnvExtension_3636_, 2);
v___x_3639_ = lean_box(0);
v___x_3640_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3613_, v_toEnvExtension_3636_, v_env_3616_, v_asyncMode_3638_, v___x_3639_, v___x_3621_);
v_importedEntries_3641_ = lean_ctor_get(v___x_3640_, 0);
lean_inc_ref(v_importedEntries_3641_);
v_state_3642_ = lean_ctor_get(v___x_3640_, 1);
lean_inc(v_state_3642_);
lean_dec(v___x_3640_);
lean_inc_ref(v_exportEntriesFn_3637_);
v___x_3643_ = lean_apply_2(v_exportEntriesFn_3637_, v_env_3616_, v_state_3642_);
v_exported_3644_ = lean_ctor_get(v___x_3643_, 0);
lean_inc(v_exported_3644_);
lean_dec_ref(v___x_3643_);
v___x_3645_ = lean_array_push(v_importedEntries_3641_, v_exported_3644_);
v___x_3646_ = lean_unsigned_to_nat(0u);
v___x_3647_ = lean_array_get_size(v___x_3645_);
v___x_3648_ = lean_nat_dec_lt(v___x_3646_, v___x_3647_);
if (v___x_3648_ == 0)
{
lean_dec_ref(v___x_3645_);
v___y_3628_ = v___x_3612_;
goto v___jp_3627_;
}
else
{
size_t v___x_3649_; size_t v___x_3650_; lean_object* v___x_3651_; 
v___x_3649_ = ((size_t)0ULL);
v___x_3650_ = lean_usize_of_nat(v___x_3647_);
v___x_3651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5(v___x_3645_, v___x_3649_, v___x_3650_, v___x_3612_);
lean_dec_ref(v___x_3645_);
v___y_3628_ = v___x_3651_;
goto v___jp_3627_;
}
v___jp_3627_:
{
lean_object* v_tables_3629_; lean_object* v_leadingTable_3630_; lean_object* v_trailingTable_3631_; lean_object* v_firstTokens_3632_; lean_object* v_firstTokens_3633_; uint8_t v_tag_3634_; 
v_tables_3629_ = lean_ctor_get(v_val_3626_, 2);
v_leadingTable_3630_ = lean_ctor_get(v_tables_3629_, 0);
v_trailingTable_3631_ = lean_ctor_get(v_tables_3629_, 2);
lean_inc(v_trailingTable_3631_);
lean_inc(v_leadingTable_3630_);
lean_inc(v_val_3626_);
v_firstTokens_3632_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(v_val_3626_, v_leadingTable_3630_, v___y_3628_);
v_firstTokens_3633_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(v_val_3626_, v_trailingTable_3631_, v_firstTokens_3632_);
v_tag_3634_ = 0;
struct lean_results_1 _res = {v_firstTokens_3633_, v_tag_3634_};
return _res;
}
}
else
{
uint8_t v_tag_3652_; 
lean_dec(v___x_3625_);
lean_dec_ref(v_env_3616_);
v_tag_3652_ = 0;
struct lean_results_1 _res = {v___x_3612_, v_tag_3652_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg___boxed(lean_object* v___y_3653_, lean_object* v___y_3654_){
_start:
{
lean_object* v_res_3655_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg(v___y_3653_);
v_res_3655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3655_, 0, _res.v0);
}
lean_dec(v___y_3653_);
return v_res_3655_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__1(void){
_start:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; 
v___x_3657_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__0));
v___x_3658_ = l_Lean_stringToMessageData(v___x_3657_);
return v___x_3658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg(lean_object* v_a_3659_, lean_object* v_a_3660_){
_start:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v_env_3665_; lean_object* v___x_3666_; lean_object* v_env_3667_; lean_object* v___x_3668_; lean_object* v_env_3669_; lean_object* v___x_3670_; lean_object* v_toEnvExtension_3671_; lean_object* v_exportEntriesFn_3672_; lean_object* v_asyncMode_3673_; lean_object* v___x_3674_; uint8_t v___x_3675_; lean_object* v___x_3676_; lean_object* v_importedEntries_3677_; lean_object* v___x_3679_; uint8_t v_isShared_3680_; uint8_t v_isSharedCheck_3717_; 
v___x_3662_ = lean_box(1);
v___x_3663_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_3664_ = lean_st_ref_get(v_a_3660_);
v_env_3665_ = lean_ctor_get(v___x_3664_, 0);
lean_inc_ref(v_env_3665_);
lean_dec(v___x_3664_);
v___x_3666_ = lean_st_ref_get(v_a_3660_);
v_env_3667_ = lean_ctor_get(v___x_3666_, 0);
lean_inc_ref(v_env_3667_);
lean_dec(v___x_3666_);
v___x_3668_ = lean_st_ref_get(v_a_3660_);
v_env_3669_ = lean_ctor_get(v___x_3668_, 0);
lean_inc_ref(v_env_3669_);
lean_dec(v___x_3668_);
v___x_3670_ = l_Lean_Parser_Tactic_Doc_tacticTagExt;
v_toEnvExtension_3671_ = lean_ctor_get(v___x_3670_, 0);
v_exportEntriesFn_3672_ = lean_ctor_get(v___x_3670_, 4);
v_asyncMode_3673_ = lean_ctor_get(v_toEnvExtension_3671_, 2);
v___x_3674_ = lean_box(0);
v___x_3675_ = 0;
v___x_3676_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3663_, v_toEnvExtension_3671_, v_env_3665_, v_asyncMode_3673_, v___x_3674_, v___x_3675_);
lean_dec_ref(v_env_3665_);
v_importedEntries_3677_ = lean_ctor_get(v___x_3676_, 0);
v_isSharedCheck_3717_ = !lean_is_exclusive(v___x_3676_);
if (v_isSharedCheck_3717_ == 0)
{
lean_object* v_unused_3718_; 
v_unused_3718_ = lean_ctor_get(v___x_3676_, 1);
lean_dec(v_unused_3718_);
v___x_3679_ = v___x_3676_;
v_isShared_3680_ = v_isSharedCheck_3717_;
goto v_resetjp_3678_;
}
else
{
lean_inc(v_importedEntries_3677_);
lean_dec(v___x_3676_);
v___x_3679_ = lean_box(0);
v_isShared_3680_ = v_isSharedCheck_3717_;
goto v_resetjp_3678_;
}
v_resetjp_3678_:
{
lean_object* v___x_3681_; lean_object* v_state_3682_; lean_object* v___x_3684_; uint8_t v_isShared_3685_; uint8_t v_isSharedCheck_3715_; 
v___x_3681_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3663_, v_toEnvExtension_3671_, v_env_3669_, v_asyncMode_3673_, v___x_3674_, v___x_3675_);
lean_dec_ref(v_env_3669_);
v_state_3682_ = lean_ctor_get(v___x_3681_, 1);
v_isSharedCheck_3715_ = !lean_is_exclusive(v___x_3681_);
if (v_isSharedCheck_3715_ == 0)
{
lean_object* v_unused_3716_; 
v_unused_3716_ = lean_ctor_get(v___x_3681_, 0);
lean_dec(v_unused_3716_);
v___x_3684_ = v___x_3681_;
v_isShared_3685_ = v_isSharedCheck_3715_;
goto v_resetjp_3683_;
}
else
{
lean_inc(v_state_3682_);
lean_dec(v___x_3681_);
v___x_3684_ = lean_box(0);
v_isShared_3685_ = v_isSharedCheck_3715_;
goto v_resetjp_3683_;
}
v_resetjp_3683_:
{
lean_object* v___x_3686_; lean_object* v_exported_3687_; lean_object* v___x_3688_; size_t v_sz_3689_; size_t v___x_3690_; lean_object* v___y_3691_; uint8_t v___y_3692_; 
lean_inc_ref(v_exportEntriesFn_3672_);
v___x_3686_ = lean_apply_2(v_exportEntriesFn_3672_, v_env_3667_, v_state_3682_);
v_exported_3687_ = lean_ctor_get(v___x_3686_, 0);
lean_inc(v_exported_3687_);
lean_dec_ref(v___x_3686_);
v___x_3688_ = lean_array_push(v_importedEntries_3677_, v_exported_3687_);
v_sz_3689_ = lean_array_size(v___x_3688_);
v___x_3690_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__2(v___x_3688_, v_sz_3689_, v___x_3690_, v___x_3662_, v_a_3659_, v_a_3660_);
v___y_3691_ = _res.v0;
v___y_3692_ = _res.v1;
}
lean_dec_ref(v___x_3688_);
if (v___y_3692_ == 0)
{
lean_object* v___y_3693_; uint8_t v___y_3694_; lean_object* v___y_3695_; uint8_t v___y_3696_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg(v_a_3660_);
v___y_3693_ = _res.v0;
v___y_3694_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10(v_a_3659_, v_a_3660_);
v___y_3695_ = _res.v0;
v___y_3696_ = _res.v1;
}
if (v___y_3696_ == 0)
{
lean_object* v___x_3697_; lean_object* v___y_3698_; uint8_t v___y_3699_; 
v___x_3697_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__11(v___y_3693_, v___y_3691_, v___y_3695_, v___x_3697_, v_a_3659_, v_a_3660_);
v___y_3698_ = _res.v0;
v___y_3699_ = _res.v1;
}
lean_dec(v___y_3691_);
lean_dec(v___y_3693_);
if (v___y_3699_ == 0)
{
lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3704_; 
v___x_3700_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__1, &l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___closed__1);
v___x_3701_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_docCommentMarkdown_spec__0_spec__0_spec__1_spec__7_spec__18___closed__0));
v___x_3702_ = l_Lean_MessageData_joinSep(v___y_3698_, v___x_3701_);
if (v_isShared_3685_ == 0)
{
lean_ctor_set_tag(v___x_3684_, 8);
lean_ctor_set(v___x_3684_, 1, v___x_3702_);
lean_ctor_set(v___x_3684_, 0, v___x_3701_);
v___x_3704_ = v___x_3684_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v___x_3701_);
lean_ctor_set(v_reuseFailAlloc_3711_, 1, v___x_3702_);
v___x_3704_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
lean_object* v___x_3705_; lean_object* v___x_3707_; 
v___x_3705_ = l_Lean_MessageData_nestD(v___x_3704_);
if (v_isShared_3680_ == 0)
{
lean_ctor_set_tag(v___x_3679_, 8);
lean_ctor_set(v___x_3679_, 1, v___x_3705_);
lean_ctor_set(v___x_3679_, 0, v___x_3700_);
v___x_3707_ = v___x_3679_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3710_; 
v_reuseFailAlloc_3710_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3710_, 0, v___x_3700_);
lean_ctor_set(v_reuseFailAlloc_3710_, 1, v___x_3705_);
v___x_3707_ = v_reuseFailAlloc_3710_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return l_Lean_logInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__12(v___x_3707_, v_a_3659_, v_a_3660_);
}
}
}
else
{
uint8_t v_tag_3712_; 
lean_del_object(v___x_3684_);
lean_del_object(v___x_3679_);
v_tag_3712_ = 1;
struct lean_results_1 _res = {v___y_3698_, v_tag_3712_};
return _res;
}
}
else
{
uint8_t v_tag_3713_; 
lean_dec(v___y_3693_);
lean_dec(v___y_3691_);
lean_del_object(v___x_3684_);
lean_del_object(v___x_3679_);
v_tag_3713_ = 1;
struct lean_results_1 _res = {v___y_3695_, v_tag_3713_};
return _res;
}
}
else
{
uint8_t v_tag_3714_; 
lean_del_object(v___x_3684_);
lean_del_object(v___x_3679_);
v_tag_3714_ = 1;
struct lean_results_1 _res = {v___y_3691_, v_tag_3714_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg___boxed(lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_){
_start:
{
lean_object* v_res_3722_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg(v_a_3719_, v_a_3720_);
v_res_3722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3722_, 0, _res.v0);
}
lean_dec(v_a_3720_);
lean_dec_ref(v_a_3719_);
return v_res_3722_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_elabPrintTacTags(lean_object* v___stx_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_){
_start:
{
return l_Lean_Elab_Tactic_Doc_elabPrintTacTags___redArg(v_a_3724_, v_a_3725_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_elabPrintTacTags___boxed(lean_object* v___stx_3729_, lean_object* v_a_3730_, lean_object* v_a_3731_, lean_object* v_a_3732_){
_start:
{
lean_object* v_res_3733_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_elabPrintTacTags(v___stx_3729_, v_a_3730_, v_a_3731_);
v_res_3733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3733_, 0, _res.v0);
}
lean_dec(v_a_3731_);
lean_dec_ref(v_a_3730_);
lean_dec(v___stx_3729_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0(lean_object* v_00_u03b4_3734_, lean_object* v_t_3735_, lean_object* v_k_3736_, lean_object* v_fallback_3737_){
_start:
{
lean_object* v___x_3738_; 
v___x_3738_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(v_t_3735_, v_k_3736_, v_fallback_3737_);
return v___x_3738_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___boxed(lean_object* v_00_u03b4_3739_, lean_object* v_t_3740_, lean_object* v_k_3741_, lean_object* v_fallback_3742_){
_start:
{
lean_object* v_res_3743_; 
v_res_3743_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0(v_00_u03b4_3739_, v_t_3740_, v_k_3741_, v_fallback_3742_);
lean_dec(v_fallback_3742_);
lean_dec(v_k_3741_);
lean_dec(v_t_3740_);
return v_res_3743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1(lean_object* v_as_3744_, size_t v_sz_3745_, size_t v_i_3746_, lean_object* v_b_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___redArg(v_as_3744_, v_sz_3745_, v_i_3746_, v_b_3747_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1___boxed(lean_object* v_as_3753_, lean_object* v_sz_3754_, lean_object* v_i_3755_, lean_object* v_b_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
size_t v_sz_boxed_3760_; size_t v_i_boxed_3761_; lean_object* v_res_3762_; 
v_sz_boxed_3760_ = lean_unbox_usize(v_sz_3754_);
lean_dec(v_sz_3754_);
v_i_boxed_3761_ = lean_unbox_usize(v_i_3755_);
lean_dec(v_i_3755_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__1(v_as_3753_, v_sz_boxed_3760_, v_i_boxed_3761_, v_b_3756_, v___y_3757_, v___y_3758_);
v_res_3762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3762_, 0, _res.v0);
}
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec_ref(v_as_3753_);
return v_res_3762_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3(lean_object* v___y_3763_, lean_object* v___y_3764_){
_start:
{
return l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___redArg(v___y_3764_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3___boxed(lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_){
_start:
{
lean_object* v_res_3771_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3(v___y_3768_, v___y_3769_);
v_res_3771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3771_, 0, _res.v0);
}
lean_dec(v___y_3769_);
lean_dec_ref(v___y_3768_);
return v_res_3771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5(lean_object* v_val_3772_, lean_object* v___x_3773_, lean_object* v___x_3774_, lean_object* v_inst_3775_, lean_object* v_R_3776_, lean_object* v_a_3777_, lean_object* v_b_3778_){
_start:
{
lean_object* v___x_3779_; 
v___x_3779_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___redArg(v_val_3772_, v___x_3773_, v___x_3774_, v_a_3777_, v_b_3778_);
return v___x_3779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5___boxed(lean_object* v_val_3780_, lean_object* v___x_3781_, lean_object* v___x_3782_, lean_object* v_inst_3783_, lean_object* v_R_3784_, lean_object* v_a_3785_, lean_object* v_b_3786_){
_start:
{
lean_object* v_res_3787_; 
v_res_3787_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__5(v_val_3780_, v___x_3781_, v___x_3782_, v_inst_3783_, v_R_3784_, v_a_3785_, v_b_3786_);
lean_dec_ref(v___x_3781_);
lean_dec_ref(v_val_3780_);
return v_res_3787_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8(lean_object* v_init_3788_, lean_object* v_t_3789_){
_start:
{
lean_object* v___x_3790_; 
v___x_3790_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__14(v_init_3788_, v_t_3789_);
return v___x_3790_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9(lean_object* v_n_3791_, lean_object* v_as_3792_, size_t v_lo_3793_, size_t v_hi_3794_, size_t v_i_3795_, size_t v_k_3796_, lean_object* v_hli_3797_, lean_object* v_hik_3798_, lean_object* v_hkh_3799_, lean_object* v_hhn_3800_){
_start:
{
lean_object* v___x_3801_; 
v___x_3801_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___redArg(v_as_3792_, v_lo_3793_, v_hi_3794_, v_i_3795_, v_k_3796_);
return v___x_3801_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9___boxed(lean_object* v_n_3802_, lean_object* v_as_3803_, lean_object* v_lo_3804_, lean_object* v_hi_3805_, lean_object* v_i_3806_, lean_object* v_k_3807_, lean_object* v_hli_3808_, lean_object* v_hik_3809_, lean_object* v_hkh_3810_, lean_object* v_hhn_3811_){
_start:
{
size_t v_lo_boxed_3812_; size_t v_hi_boxed_3813_; size_t v_i_boxed_3814_; size_t v_k_boxed_3815_; lean_object* v_res_3816_; 
v_lo_boxed_3812_ = lean_unbox_usize(v_lo_3804_);
lean_dec(v_lo_3804_);
v_hi_boxed_3813_ = lean_unbox_usize(v_hi_3805_);
lean_dec(v_hi_3805_);
v_i_boxed_3814_ = lean_unbox_usize(v_i_3806_);
lean_dec(v_i_3806_);
v_k_boxed_3815_ = lean_unbox_usize(v_k_3807_);
lean_dec(v_k_3807_);
v_res_3816_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__9(v_n_3802_, v_as_3803_, v_lo_boxed_3812_, v_hi_boxed_3813_, v_i_boxed_3814_, v_k_boxed_3815_, v_hli_3808_, v_hik_3809_, v_hkh_3810_, v_hhn_3811_);
lean_dec(v_n_3802_);
return v_res_3816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4(lean_object* v_00_u03b2_3817_, lean_object* v_x_3818_, lean_object* v_x_3819_){
_start:
{
lean_object* v___x_3820_; 
v___x_3820_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(v_x_3818_, v_x_3819_);
return v___x_3820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___boxed(lean_object* v_00_u03b2_3821_, lean_object* v_x_3822_, lean_object* v_x_3823_){
_start:
{
lean_object* v_res_3824_; 
v_res_3824_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4(v_00_u03b2_3821_, v_x_3822_, v_x_3823_);
lean_dec(v_x_3823_);
lean_dec_ref(v_x_3822_);
return v_res_3824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9(lean_object* v_tac_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_){
_start:
{
return l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___redArg(v_tac_3825_, v___y_3827_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9___boxed(lean_object* v_tac_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_){
_start:
{
lean_object* v_res_3835_; 
{
struct lean_results_1 _res = l_Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9(v_tac_3831_, v___y_3832_, v___y_3833_);
v_res_3835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3835_, 0, _res.v0);
}
lean_dec(v___y_3833_);
lean_dec_ref(v___y_3832_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10(lean_object* v_00_u03b4_3836_, lean_object* v_t_3837_, lean_object* v_k_3838_){
_start:
{
lean_object* v___x_3839_; 
v___x_3839_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg(v_t_3837_, v_k_3838_);
return v___x_3839_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___boxed(lean_object* v_00_u03b4_3840_, lean_object* v_t_3841_, lean_object* v_k_3842_){
_start:
{
lean_object* v_res_3843_; 
v_res_3843_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10(v_00_u03b4_3840_, v_t_3841_, v_k_3842_);
lean_dec(v_k_3842_);
lean_dec(v_t_3841_);
return v_res_3843_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17(lean_object* v_as_3844_, size_t v_sz_3845_, size_t v_i_3846_, lean_object* v_b_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___redArg(v_as_3844_, v_sz_3845_, v_i_3846_, v_b_3847_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17___boxed(lean_object* v_as_3853_, lean_object* v_sz_3854_, lean_object* v_i_3855_, lean_object* v_b_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_){
_start:
{
size_t v_sz_boxed_3860_; size_t v_i_boxed_3861_; lean_object* v_res_3862_; 
v_sz_boxed_3860_ = lean_unbox_usize(v_sz_3854_);
lean_dec(v_sz_3854_);
v_i_boxed_3861_ = lean_unbox_usize(v_i_3855_);
lean_dec(v_i_3855_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__17(v_as_3853_, v_sz_boxed_3860_, v_i_boxed_3861_, v_b_3856_, v___y_3857_, v___y_3858_);
v_res_3862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3862_, 0, _res.v0);
}
lean_dec(v___y_3858_);
lean_dec_ref(v___y_3857_);
lean_dec_ref(v_as_3853_);
return v_res_3862_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19(lean_object* v_init_3863_, lean_object* v_t_3864_){
_start:
{
lean_object* v___x_3865_; 
v___x_3865_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19_spec__22(v_init_3863_, v_t_3864_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19___boxed(lean_object* v_init_3866_, lean_object* v_t_3867_){
_start:
{
lean_object* v_res_3868_; 
v_res_3868_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__19(v_init_3866_, v_t_3867_);
lean_dec(v_t_3867_);
return v_res_3868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20(lean_object* v_n_3869_, lean_object* v_as_3870_, size_t v_lo_3871_, size_t v_hi_3872_, size_t v_i_3873_, size_t v_k_3874_, lean_object* v_hli_3875_, lean_object* v_hik_3876_, lean_object* v_hkh_3877_, lean_object* v_hhn_3878_){
_start:
{
lean_object* v___x_3879_; 
v___x_3879_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___redArg(v_as_3870_, v_lo_3871_, v_hi_3872_, v_i_3873_, v_k_3874_);
return v___x_3879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20___boxed(lean_object* v_n_3880_, lean_object* v_as_3881_, lean_object* v_lo_3882_, lean_object* v_hi_3883_, lean_object* v_i_3884_, lean_object* v_k_3885_, lean_object* v_hli_3886_, lean_object* v_hik_3887_, lean_object* v_hkh_3888_, lean_object* v_hhn_3889_){
_start:
{
size_t v_lo_boxed_3890_; size_t v_hi_boxed_3891_; size_t v_i_boxed_3892_; size_t v_k_boxed_3893_; lean_object* v_res_3894_; 
v_lo_boxed_3890_ = lean_unbox_usize(v_lo_3882_);
lean_dec(v_lo_3882_);
v_hi_boxed_3891_ = lean_unbox_usize(v_hi_3883_);
lean_dec(v_hi_3883_);
v_i_boxed_3892_ = lean_unbox_usize(v_i_3884_);
lean_dec(v_i_3884_);
v_k_boxed_3893_ = lean_unbox_usize(v_k_3885_);
lean_dec(v_k_3885_);
v_res_3894_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__20(v_n_3880_, v_as_3881_, v_lo_boxed_3890_, v_hi_boxed_3891_, v_i_boxed_3892_, v_k_boxed_3893_, v_hli_3886_, v_hik_3887_, v_hkh_3888_, v_hhn_3889_);
lean_dec(v_n_3880_);
return v_res_3894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21(lean_object* v_init_3895_, lean_object* v_x_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___redArg(v_init_3895_, v_x_3896_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21___boxed(lean_object* v_init_3902_, lean_object* v_x_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_){
_start:
{
lean_object* v_res_3907_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Parser_Tactic_Doc_allTagsWithInfo___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__10_spec__21(v_init_3902_, v_x_3903_, v___y_3904_, v___y_3905_);
v_res_3907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3907_, 0, _res.v0);
}
lean_dec(v___y_3905_);
lean_dec_ref(v___y_3904_);
return v_res_3907_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_3908_, lean_object* v_x_3909_, size_t v_x_3910_, lean_object* v_x_3911_){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___redArg(v_x_3909_, v_x_3910_, v_x_3911_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3913_, lean_object* v_x_3914_, lean_object* v_x_3915_, lean_object* v_x_3916_){
_start:
{
size_t v_x_16407__boxed_3917_; lean_object* v_res_3918_; 
v_x_16407__boxed_3917_ = lean_unbox_usize(v_x_3915_);
lean_dec(v_x_3915_);
v_res_3918_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6(v_00_u03b2_3913_, v_x_3914_, v_x_16407__boxed_3917_, v_x_3916_);
lean_dec(v_x_3916_);
lean_dec_ref(v_x_3914_);
return v_res_3918_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11(lean_object* v_as_3919_, lean_object* v_k_3920_, lean_object* v_x_3921_, lean_object* v_x_3922_, lean_object* v_x_3923_){
_start:
{
lean_object* v___x_3924_; 
v___x_3924_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___redArg(v_as_3919_, v_k_3920_, v_x_3921_, v_x_3922_);
return v___x_3924_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11___boxed(lean_object* v_as_3925_, lean_object* v_k_3926_, lean_object* v_x_3927_, lean_object* v_x_3928_, lean_object* v_x_3929_){
_start:
{
lean_object* v_res_3930_; 
v_res_3930_ = l_Array_binSearchAux___at___00Lean_Parser_Tactic_Doc_customTacticName___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__9_spec__11(v_as_3925_, v_k_3926_, v_x_3927_, v_x_3928_, v_x_3929_);
lean_dec_ref(v_k_3926_);
lean_dec_ref(v_as_3925_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15(lean_object* v_00_u03b2_3931_, lean_object* v_keys_3932_, lean_object* v_vals_3933_, lean_object* v_heq_3934_, lean_object* v_k_3935_, lean_object* v_miss_3936_, size_t v_i_3937_){
_start:
{
lean_object* v___x_3938_; 
v___x_3938_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___redArg(v_keys_3932_, v_vals_3933_, v_k_3935_, v_miss_3936_, v_i_3937_);
return v___x_3938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15___boxed(lean_object* v_00_u03b2_3939_, lean_object* v_keys_3940_, lean_object* v_vals_3941_, lean_object* v_heq_3942_, lean_object* v_k_3943_, lean_object* v_miss_3944_, lean_object* v_i_3945_){
_start:
{
size_t v_i_boxed_3946_; lean_object* v_res_3947_; 
v_i_boxed_3946_ = lean_unbox_usize(v_i_3945_);
lean_dec(v_i_3945_);
v_res_3947_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4_spec__6_spec__15(v_00_u03b2_3939_, v_keys_3940_, v_vals_3941_, v_heq_3942_, v_k_3943_, v_miss_3944_, v_i_boxed_3946_);
lean_dec(v_miss_3944_);
lean_dec(v_k_3943_);
lean_dec_ref(v_vals_3941_);
lean_dec_ref(v_keys_3940_);
return v_res_3947_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1(){
_start:
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; 
v___x_3962_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_3963_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__1));
v___x_3964_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3));
v___x_3965_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_elabPrintTacTags___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3962_, v___x_3963_, v___x_3964_, v___x_3965_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___boxed(lean_object* v_a_3968_){
_start:
{
lean_object* v_res_3969_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1();
v_res_3969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3969_, 0, _res.v0);
}
return v_res_3969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3(){
_start:
{
lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3972_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3));
v___x_3973_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___closed__0));
return l_Lean_addBuiltinDocString(v___x_3972_, v___x_3973_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___boxed(lean_object* v_a_3976_){
_start:
{
lean_object* v_res_3977_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3();
v_res_3977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3977_, 0, _res.v0);
}
return v_res_3977_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5(){
_start:
{
lean_object* v___x_4004_; lean_object* v___x_4005_; 
v___x_4004_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___closed__3));
v___x_4005_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4004_, v___x_4005_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___boxed(lean_object* v_a_4008_){
_start:
{
lean_object* v_res_4009_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5();
v_res_4009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4009_, 0, _res.v0);
}
return v_res_4009_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_allTacticDocs___lam__0(lean_object* v_env_4010_, lean_object* v___x_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_, uint8_t v_includeUnnamed_4014_, lean_object* v_x_4015_, lean_object* v_____s_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_){
_start:
{
lean_object* v_fst_4022_; lean_object* v___x_4024_; uint8_t v_isShared_4025_; uint8_t v_isSharedCheck_4064_; 
v_fst_4022_ = lean_ctor_get(v_x_4015_, 0);
v_isSharedCheck_4064_ = !lean_is_exclusive(v_x_4015_);
if (v_isSharedCheck_4064_ == 0)
{
lean_object* v_unused_4065_; 
v_unused_4065_ = lean_ctor_get(v_x_4015_, 1);
lean_dec(v_unused_4065_);
v___x_4024_ = v_x_4015_;
v_isShared_4025_ = v_isSharedCheck_4064_;
goto v_resetjp_4023_;
}
else
{
lean_inc(v_fst_4022_);
lean_dec(v_x_4015_);
v___x_4024_ = lean_box(0);
v_isShared_4025_ = v_isSharedCheck_4064_;
goto v_resetjp_4023_;
}
v_resetjp_4023_:
{
lean_object* v_userName_4027_; lean_object* v___y_4028_; lean_object* v___x_4049_; 
lean_inc(v_fst_4022_);
v___x_4049_ = l_Lean_Parser_Tactic_Doc_alternativeOfTactic(v_env_4010_, v_fst_4022_);
if (lean_obj_tag(v___x_4049_) == 1)
{
lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4057_; 
lean_del_object(v___x_4024_);
lean_dec(v_fst_4022_);
lean_dec(v___x_4011_);
lean_dec_ref(v_env_4010_);
v_isSharedCheck_4057_ = !lean_is_exclusive(v___x_4049_);
if (v_isSharedCheck_4057_ == 0)
{
lean_object* v_unused_4058_; 
v_unused_4058_ = lean_ctor_get(v___x_4049_, 0);
lean_dec(v_unused_4058_);
v___x_4051_ = v___x_4049_;
v_isShared_4052_ = v_isSharedCheck_4057_;
goto v_resetjp_4050_;
}
else
{
lean_dec(v___x_4049_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4057_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v___x_4054_; 
if (v_isShared_4052_ == 0)
{
lean_ctor_set(v___x_4051_, 0, v_____s_4016_);
v___x_4054_ = v___x_4051_;
goto v_reusejp_4053_;
}
else
{
lean_object* v_reuseFailAlloc_4056_; 
v_reuseFailAlloc_4056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4056_, 0, v_____s_4016_);
v___x_4054_ = v_reuseFailAlloc_4056_;
goto v_reusejp_4053_;
}
v_reusejp_4053_:
{
uint8_t v_tag_4055_; 
v_tag_4055_ = 0;
struct lean_results_1 _res = {v___x_4054_, v_tag_4055_};
return _res;
}
}
}
else
{
lean_object* v___x_4059_; 
lean_dec(v___x_4049_);
v___x_4059_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_showParserName___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__6_spec__10___redArg(v_a_4013_, v_fst_4022_);
if (lean_obj_tag(v___x_4059_) == 1)
{
lean_object* v_val_4060_; 
v_val_4060_ = lean_ctor_get(v___x_4059_, 0);
lean_inc(v_val_4060_);
lean_dec_ref_known(v___x_4059_, 1);
v_userName_4027_ = v_val_4060_;
v___y_4028_ = v___y_4019_;
goto v___jp_4026_;
}
else
{
lean_dec(v___x_4059_);
if (v_includeUnnamed_4014_ == 0)
{
lean_object* v___x_4061_; uint8_t v_tag_4062_; 
lean_del_object(v___x_4024_);
lean_dec(v_fst_4022_);
lean_dec(v___x_4011_);
lean_dec_ref(v_env_4010_);
v___x_4061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4061_, 0, v_____s_4016_);
v_tag_4062_ = 0;
struct lean_results_1 _res = {v___x_4061_, v_tag_4062_};
return _res;
}
else
{
lean_object* v___x_4063_; 
lean_inc(v_fst_4022_);
v___x_4063_ = l_Lean_Name_toString(v_fst_4022_, v_includeUnnamed_4014_);
v_userName_4027_ = v___x_4063_;
v___y_4028_ = v___y_4019_;
goto v___jp_4026_;
}
}
}
v___jp_4026_:
{
lean_object* v_ref_4029_; uint8_t v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___y_4033_; uint8_t v___y_4034_; 
v_ref_4029_ = lean_ctor_get(v___y_4028_, 2);
v___x_4030_ = 1;
v___x_4031_ = l_Lean_Options_empty;
v___x_4032_ = lean_box(0);
lean_inc(v_fst_4022_);
lean_inc_ref(v_env_4010_);
{
struct lean_results_1 _res = l_Lean_findDocString_x3f(v_env_4010_, v_fst_4022_, v___x_4030_, v___x_4031_, v___x_4011_, v___x_4032_);
v___y_4033_ = _res.v0;
v___y_4034_ = _res.v1;
}
if (v___y_4034_ == 0)
{
lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; uint8_t v_tag_4041_; 
lean_del_object(v___x_4024_);
v___x_4035_ = l_Lean_NameSet_empty;
v___x_4036_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(v_a_4012_, v_fst_4022_, v___x_4035_);
lean_inc(v_fst_4022_);
v___x_4037_ = l_Lean_Parser_Tactic_Doc_getTacticExtensions(v_env_4010_, v_fst_4022_);
lean_dec_ref(v_env_4010_);
v___x_4038_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4038_, 0, v_fst_4022_);
lean_ctor_set(v___x_4038_, 1, v_userName_4027_);
lean_ctor_set(v___x_4038_, 2, v___x_4036_);
lean_ctor_set(v___x_4038_, 3, v___y_4033_);
lean_ctor_set(v___x_4038_, 4, v___x_4037_);
v___x_4039_ = lean_array_push(v_____s_4016_, v___x_4038_);
v___x_4040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
v_tag_4041_ = 0;
struct lean_results_1 _res = {v___x_4040_, v_tag_4041_};
return _res;
}
else
{
lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4046_; 
lean_dec_ref(v_userName_4027_);
lean_dec(v_fst_4022_);
lean_dec_ref(v_____s_4016_);
lean_dec_ref(v_env_4010_);
v___x_4042_ = lean_io_error_to_string(v___y_4033_);
v___x_4043_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4042_);
v___x_4044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4044_, 0, v___x_4043_);
lean_inc(v_ref_4029_);
if (v_isShared_4025_ == 0)
{
lean_ctor_set(v___x_4024_, 1, v___x_4044_);
lean_ctor_set(v___x_4024_, 0, v_ref_4029_);
v___x_4046_ = v___x_4024_;
goto v_reusejp_4045_;
}
else
{
lean_object* v_reuseFailAlloc_4048_; 
v_reuseFailAlloc_4048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4048_, 0, v_ref_4029_);
lean_ctor_set(v_reuseFailAlloc_4048_, 1, v___x_4044_);
v___x_4046_ = v_reuseFailAlloc_4048_;
goto v_reusejp_4045_;
}
v_reusejp_4045_:
{
uint8_t v_tag_4047_; 
v_tag_4047_ = 1;
struct lean_results_1 _res = {v___x_4046_, v_tag_4047_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_allTacticDocs___lam__0___boxed(lean_object* v_env_4066_, lean_object* v___x_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_includeUnnamed_4070_, lean_object* v_x_4071_, lean_object* v_____s_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_){
_start:
{
uint8_t v_includeUnnamed_boxed_4078_; lean_object* v_res_4079_; 
v_includeUnnamed_boxed_4078_ = lean_unbox(v_includeUnnamed_4070_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_allTacticDocs___lam__0(v_env_4066_, v___x_4067_, v_a_4068_, v_a_4069_, v_includeUnnamed_boxed_4078_, v_x_4071_, v_____s_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_);
v_res_4079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4079_, 0, _res.v0);
}
lean_dec(v___y_4076_);
lean_dec_ref(v___y_4075_);
lean_dec(v___y_4074_);
lean_dec_ref(v___y_4073_);
lean_dec(v_a_4069_);
lean_dec(v_a_4068_);
return v_res_4079_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg(lean_object* v_as_4080_, size_t v_sz_4081_, size_t v_i_4082_, lean_object* v_b_4083_){
_start:
{
uint8_t v___x_4085_; 
v___x_4085_ = lean_usize_dec_lt(v_i_4082_, v_sz_4081_);
if (v___x_4085_ == 0)
{
uint8_t v_tag_4086_; 
v_tag_4086_ = 0;
struct lean_results_1 _res = {v_b_4083_, v_tag_4086_};
return _res;
}
else
{
lean_object* v_a_4087_; lean_object* v_fst_4088_; lean_object* v_snd_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; size_t v___x_4094_; size_t v___x_4095_; 
v_a_4087_ = lean_array_uget_borrowed(v_as_4080_, v_i_4082_);
v_fst_4088_ = lean_ctor_get(v_a_4087_, 0);
v_snd_4089_ = lean_ctor_get(v_a_4087_, 1);
v___x_4090_ = l_Lean_NameSet_empty;
v___x_4091_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__0___redArg(v_b_4083_, v_fst_4088_, v___x_4090_);
lean_inc(v_snd_4089_);
v___x_4092_ = l_Lean_NameSet_insert(v___x_4091_, v_snd_4089_);
lean_inc(v_fst_4088_);
v___x_4093_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_4088_, v___x_4092_, v_b_4083_);
v___x_4094_ = ((size_t)1ULL);
v___x_4095_ = lean_usize_add(v_i_4082_, v___x_4094_);
v_i_4082_ = v___x_4095_;
v_b_4083_ = v___x_4093_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg___boxed(lean_object* v_as_4098_, lean_object* v_sz_4099_, lean_object* v_i_4100_, lean_object* v_b_4101_, lean_object* v___y_4102_){
_start:
{
size_t v_sz_boxed_4103_; size_t v_i_boxed_4104_; lean_object* v_res_4105_; 
v_sz_boxed_4103_ = lean_unbox_usize(v_sz_4099_);
lean_dec(v_sz_4099_);
v_i_boxed_4104_ = lean_unbox_usize(v_i_4100_);
lean_dec(v_i_4100_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg(v_as_4098_, v_sz_boxed_4103_, v_i_boxed_4104_, v_b_4101_);
v_res_4105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4105_, 0, _res.v0);
}
lean_dec_ref(v_as_4098_);
return v_res_4105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__1(lean_object* v_as_4106_, size_t v_sz_4107_, size_t v_i_4108_, lean_object* v_b_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_){
_start:
{
uint8_t v___x_4115_; 
v___x_4115_ = lean_usize_dec_lt(v_i_4108_, v_sz_4107_);
if (v___x_4115_ == 0)
{
uint8_t v_tag_4116_; 
v_tag_4116_ = 0;
struct lean_results_1 _res = {v_b_4109_, v_tag_4116_};
return _res;
}
else
{
lean_object* v_a_4117_; size_t v_sz_4118_; size_t v___x_4119_; lean_object* v___y_4120_; uint8_t v___y_4121_; 
v_a_4117_ = lean_array_uget_borrowed(v_as_4106_, v_i_4108_);
v_sz_4118_ = lean_array_size(v_a_4117_);
v___x_4119_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg(v_a_4117_, v_sz_4118_, v___x_4119_, v_b_4109_);
v___y_4120_ = _res.v0;
v___y_4121_ = _res.v1;
}
if (v___y_4121_ == 0)
{
size_t v___x_4122_; size_t v___x_4123_; 
v___x_4122_ = ((size_t)1ULL);
v___x_4123_ = lean_usize_add(v_i_4108_, v___x_4122_);
v_i_4108_ = v___x_4123_;
v_b_4109_ = v___y_4120_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4120_, v___y_4121_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__1___boxed(lean_object* v_as_4126_, lean_object* v_sz_4127_, lean_object* v_i_4128_, lean_object* v_b_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_){
_start:
{
size_t v_sz_boxed_4135_; size_t v_i_boxed_4136_; lean_object* v_res_4137_; 
v_sz_boxed_4135_ = lean_unbox_usize(v_sz_4127_);
lean_dec(v_sz_4127_);
v_i_boxed_4136_ = lean_unbox_usize(v_i_4128_);
lean_dec(v_i_4128_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__1(v_as_4126_, v_sz_boxed_4135_, v_i_boxed_4136_, v_b_4129_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_);
v_res_4137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4137_, 0, _res.v0);
}
lean_dec(v___y_4133_);
lean_dec_ref(v___y_4132_);
lean_dec(v___y_4131_);
lean_dec_ref(v___y_4130_);
lean_dec_ref(v_as_4126_);
return v_res_4137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg(lean_object* v_f_4138_, lean_object* v_keys_4139_, lean_object* v_vals_4140_, lean_object* v_i_4141_, lean_object* v_acc_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_){
_start:
{
lean_object* v___x_4148_; uint8_t v___x_4149_; 
v___x_4148_ = lean_array_get_size(v_keys_4139_);
v___x_4149_ = lean_nat_dec_lt(v_i_4141_, v___x_4148_);
if (v___x_4149_ == 0)
{
lean_object* v___x_4150_; uint8_t v_tag_4151_; 
lean_dec(v_i_4141_);
lean_dec_ref(v_f_4138_);
v___x_4150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4150_, 0, v_acc_4142_);
v_tag_4151_ = 0;
struct lean_results_1 _res = {v___x_4150_, v_tag_4151_};
return _res;
}
else
{
lean_object* v_k_4152_; lean_object* v_v_4153_; lean_object* v___x_4154_; 
v_k_4152_ = lean_array_fget_borrowed(v_keys_4139_, v_i_4141_);
v_v_4153_ = lean_array_fget_borrowed(v_vals_4140_, v_i_4141_);
lean_inc_ref(v_f_4138_);
lean_inc(v___y_4146_);
lean_inc_ref(v___y_4145_);
lean_inc(v___y_4144_);
lean_inc_ref(v___y_4143_);
lean_inc(v_v_4153_);
lean_inc(v_k_4152_);
v___x_4154_ = lean_apply_8(v_f_4138_, v_acc_4142_, v_k_4152_, v_v_4153_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, lean_box(0));
if (lean_ptr_tag(v___x_4154_) == 0)
{
lean_object* v_a_4155_; 
v_a_4155_ = lean_ctor_get(v___x_4154_, 0);
lean_inc(v_a_4155_);
if (lean_obj_tag(v_a_4155_) == 0)
{
lean_dec_ref_known(v_a_4155_, 1);
lean_dec(v_i_4141_);
lean_dec_ref(v_f_4138_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4154_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4154_);
lean_dec_ref(v___x_4154_);
return _res;
}
else
{
lean_object* v_a_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; 
lean_dec_ref_known(v___x_4154_, 1);
v_a_4156_ = lean_ctor_get(v_a_4155_, 0);
lean_inc(v_a_4156_);
lean_dec_ref_known(v_a_4155_, 1);
v___x_4157_ = lean_unsigned_to_nat(1u);
v___x_4158_ = lean_nat_add(v_i_4141_, v___x_4157_);
lean_dec(v_i_4141_);
v_i_4141_ = v___x_4158_;
v_acc_4142_ = v_a_4156_;
goto _start;
}
}
else
{
lean_dec(v_i_4141_);
lean_dec_ref(v_f_4138_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4154_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4154_);
lean_dec_ref(v___x_4154_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_f_4161_, lean_object* v_keys_4162_, lean_object* v_vals_4163_, lean_object* v_i_4164_, lean_object* v_acc_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_){
_start:
{
lean_object* v_res_4171_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4161_, v_keys_4162_, v_vals_4163_, v_i_4164_, v_acc_4165_, v___y_4166_, v___y_4167_, v___y_4168_, v___y_4169_);
v_res_4171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4171_, 0, _res.v0);
}
lean_dec(v___y_4169_);
lean_dec_ref(v___y_4168_);
lean_dec(v___y_4167_);
lean_dec_ref(v___y_4166_);
lean_dec_ref(v_vals_4163_);
lean_dec_ref(v_keys_4162_);
return v_res_4171_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg(lean_object* v_f_4172_, lean_object* v_as_4173_, size_t v_i_4174_, size_t v_stop_4175_, lean_object* v_b_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_){
_start:
{
lean_object* v_a_4183_; lean_object* v___y_4189_; uint8_t v___x_4192_; 
v___x_4192_ = lean_usize_dec_eq(v_i_4174_, v_stop_4175_);
if (v___x_4192_ == 0)
{
lean_object* v___x_4193_; 
v___x_4193_ = lean_array_uget_borrowed(v_as_4173_, v_i_4174_);
switch(lean_obj_tag(v___x_4193_))
{
case 0:
{
lean_object* v_key_4194_; lean_object* v_val_4195_; lean_object* v___x_4196_; 
v_key_4194_ = lean_ctor_get(v___x_4193_, 0);
v_val_4195_ = lean_ctor_get(v___x_4193_, 1);
lean_inc_ref(v_f_4172_);
lean_inc(v___y_4180_);
lean_inc_ref(v___y_4179_);
lean_inc(v___y_4178_);
lean_inc_ref(v___y_4177_);
lean_inc(v_val_4195_);
lean_inc(v_key_4194_);
v___x_4196_ = lean_apply_8(v_f_4172_, v_b_4176_, v_key_4194_, v_val_4195_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_, lean_box(0));
v___y_4189_ = v___x_4196_;
goto v___jp_4188_;
}
case 1:
{
lean_object* v_node_4197_; lean_object* v___x_4198_; 
v_node_4197_ = lean_ctor_get(v___x_4193_, 0);
lean_inc(v_node_4197_);
lean_inc_ref(v_f_4172_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(v_f_4172_, v_node_4197_, v_b_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_);
v___x_4198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4198_, 0, _res.v0);
}
v___y_4189_ = v___x_4198_;
goto v___jp_4188_;
}
case 2:
{
v_a_4183_ = v_b_4176_;
goto v___jp_4182_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4199_; uint8_t v_tag_4200_; 
lean_dec_ref(v_f_4172_);
v___x_4199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4199_, 0, v_b_4176_);
v_tag_4200_ = 0;
struct lean_results_1 _res = {v___x_4199_, v_tag_4200_};
return _res;
}
v___jp_4182_:
{
size_t v___x_4184_; size_t v___x_4185_; 
v___x_4184_ = ((size_t)1ULL);
v___x_4185_ = lean_usize_add(v_i_4174_, v___x_4184_);
v_i_4174_ = v___x_4185_;
v_b_4176_ = v_a_4183_;
goto _start;
}
v___jp_4188_:
{
if (lean_ptr_tag(v___y_4189_) == 0)
{
lean_object* v_a_4190_; 
v_a_4190_ = lean_ctor_get(v___y_4189_, 0);
if (lean_obj_tag(v_a_4190_) == 0)
{
lean_dec_ref(v_f_4172_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4189_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4189_);
lean_dec_ref(v___y_4189_);
return _res;
}
else
{
lean_object* v_a_4191_; 
lean_inc_ref(v_a_4190_);
lean_dec_ref_known(v___y_4189_, 1);
v_a_4191_ = lean_ctor_get(v_a_4190_, 0);
lean_inc(v_a_4191_);
lean_dec_ref_known(v_a_4190_, 1);
v_a_4183_ = v_a_4191_;
goto v___jp_4182_;
}
}
else
{
lean_dec_ref(v_f_4172_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4189_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4189_);
lean_dec_ref(v___y_4189_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(lean_object* v_f_4201_, lean_object* v_x_4202_, lean_object* v_x_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_){
_start:
{
if (lean_ptr_tag(v_x_4202_) == 0)
{
lean_object* v_es_4209_; lean_object* v___x_4211_; uint8_t v_isShared_4212_; uint8_t v_isSharedCheck_4224_; 
v_es_4209_ = lean_ctor_get(v_x_4202_, 0);
v_isSharedCheck_4224_ = !lean_is_exclusive(v_x_4202_);
if (v_isSharedCheck_4224_ == 0)
{
v___x_4211_ = v_x_4202_;
v_isShared_4212_ = v_isSharedCheck_4224_;
goto v_resetjp_4210_;
}
else
{
lean_inc(v_es_4209_);
lean_dec(v_x_4202_);
v___x_4211_ = lean_box(0);
v_isShared_4212_ = v_isSharedCheck_4224_;
goto v_resetjp_4210_;
}
v_resetjp_4210_:
{
lean_object* v___x_4213_; lean_object* v___x_4214_; uint8_t v___x_4215_; 
v___x_4213_ = lean_unsigned_to_nat(0u);
v___x_4214_ = lean_array_get_size(v_es_4209_);
v___x_4215_ = lean_nat_dec_lt(v___x_4213_, v___x_4214_);
if (v___x_4215_ == 0)
{
lean_object* v___x_4217_; 
lean_dec_ref(v_es_4209_);
lean_dec_ref(v_f_4201_);
if (v_isShared_4212_ == 0)
{
lean_ctor_set_tag(v___x_4211_, 1);
lean_ctor_set(v___x_4211_, 0, v_x_4203_);
v___x_4217_ = v___x_4211_;
goto v_reusejp_4216_;
}
else
{
lean_object* v_reuseFailAlloc_4219_; 
v_reuseFailAlloc_4219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4219_, 0, v_x_4203_);
v___x_4217_ = v_reuseFailAlloc_4219_;
goto v_reusejp_4216_;
}
v_reusejp_4216_:
{
uint8_t v_tag_4218_; 
v_tag_4218_ = 0;
struct lean_results_1 _res = {v___x_4217_, v_tag_4218_};
return _res;
}
}
else
{
size_t v___x_4220_; size_t v___x_4221_; lean_object* v___y_4222_; uint8_t v___y_4223_; 
lean_del_object(v___x_4211_);
v___x_4220_ = ((size_t)0ULL);
v___x_4221_ = lean_usize_of_nat(v___x_4214_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4201_, v_es_4209_, v___x_4220_, v___x_4221_, v_x_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_);
v___y_4222_ = _res.v0;
v___y_4223_ = _res.v1;
}
lean_dec_ref(v_es_4209_);
struct lean_results_1 _res = {v___y_4222_, v___y_4223_};
return _res;
}
}
}
else
{
lean_object* v_ks_4225_; lean_object* v_vs_4226_; lean_object* v___x_4227_; lean_object* v___y_4228_; uint8_t v___y_4229_; 
v_ks_4225_ = lean_ctor_get(v_x_4202_, 0);
lean_inc_ref(v_ks_4225_);
v_vs_4226_ = lean_ctor_get(v_x_4202_, 1);
lean_inc_ref(v_vs_4226_);
lean_dec_ref_known(v_x_4202_, 2);
v___x_4227_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4201_, v_ks_4225_, v_vs_4226_, v___x_4227_, v_x_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_);
v___y_4228_ = _res.v0;
v___y_4229_ = _res.v1;
}
lean_dec_ref(v_vs_4226_);
lean_dec_ref(v_ks_4225_);
struct lean_results_1 _res = {v___y_4228_, v___y_4229_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_f_4230_, lean_object* v_x_4231_, lean_object* v_x_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_){
_start:
{
lean_object* v_res_4238_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(v_f_4230_, v_x_4231_, v_x_4232_, v___y_4233_, v___y_4234_, v___y_4235_, v___y_4236_);
v_res_4238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4238_, 0, _res.v0);
}
lean_dec(v___y_4236_);
lean_dec_ref(v___y_4235_);
lean_dec(v___y_4234_);
lean_dec_ref(v___y_4233_);
return v_res_4238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_f_4239_, lean_object* v_as_4240_, lean_object* v_i_4241_, lean_object* v_stop_4242_, lean_object* v_b_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_){
_start:
{
size_t v_i_boxed_4249_; size_t v_stop_boxed_4250_; lean_object* v_res_4251_; 
v_i_boxed_4249_ = lean_unbox_usize(v_i_4241_);
lean_dec(v_i_4241_);
v_stop_boxed_4250_ = lean_unbox_usize(v_stop_4242_);
lean_dec(v_stop_4242_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4239_, v_as_4240_, v_i_boxed_4249_, v_stop_boxed_4250_, v_b_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_);
v_res_4251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4251_, 0, _res.v0);
}
lean_dec(v___y_4247_);
lean_dec_ref(v___y_4246_);
lean_dec(v___y_4245_);
lean_dec_ref(v___y_4244_);
lean_dec_ref(v_as_4240_);
return v_res_4251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___lam__0(lean_object* v_f_4252_, lean_object* v_s_4253_, lean_object* v_a_4254_, lean_object* v_b_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_){
_start:
{
lean_object* v___x_4261_; lean_object* v___x_4262_; 
v___x_4261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4261_, 0, v_a_4254_);
lean_ctor_set(v___x_4261_, 1, v_b_4255_);
lean_inc(v___y_4259_);
lean_inc_ref(v___y_4258_);
lean_inc(v___y_4257_);
lean_inc_ref(v___y_4256_);
v___x_4262_ = lean_apply_7(v_f_4252_, v___x_4261_, v_s_4253_, v___y_4256_, v___y_4257_, v___y_4258_, v___y_4259_, lean_box(0));
if (lean_ptr_tag(v___x_4262_) == 0)
{
lean_object* v_a_4263_; 
v_a_4263_ = lean_ctor_get(v___x_4262_, 0);
lean_inc(v_a_4263_);
lean_dec_ref_known(v___x_4262_, 1);
if (lean_obj_tag(v_a_4263_) == 0)
{
lean_object* v_a_4264_; lean_object* v___x_4266_; uint8_t v_isShared_4267_; uint8_t v_isSharedCheck_4272_; 
v_a_4264_ = lean_ctor_get(v_a_4263_, 0);
v_isSharedCheck_4272_ = !lean_is_exclusive(v_a_4263_);
if (v_isSharedCheck_4272_ == 0)
{
v___x_4266_ = v_a_4263_;
v_isShared_4267_ = v_isSharedCheck_4272_;
goto v_resetjp_4265_;
}
else
{
lean_inc(v_a_4264_);
lean_dec(v_a_4263_);
v___x_4266_ = lean_box(0);
v_isShared_4267_ = v_isSharedCheck_4272_;
goto v_resetjp_4265_;
}
v_resetjp_4265_:
{
lean_object* v___x_4269_; 
if (v_isShared_4267_ == 0)
{
v___x_4269_ = v___x_4266_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v_a_4264_);
v___x_4269_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
uint8_t v_tag_4270_; 
v_tag_4270_ = 0;
struct lean_results_1 _res = {v___x_4269_, v_tag_4270_};
return _res;
}
}
}
else
{
lean_object* v_a_4273_; lean_object* v___x_4275_; uint8_t v_isShared_4276_; uint8_t v_isSharedCheck_4281_; 
v_a_4273_ = lean_ctor_get(v_a_4263_, 0);
v_isSharedCheck_4281_ = !lean_is_exclusive(v_a_4263_);
if (v_isSharedCheck_4281_ == 0)
{
v___x_4275_ = v_a_4263_;
v_isShared_4276_ = v_isSharedCheck_4281_;
goto v_resetjp_4274_;
}
else
{
lean_inc(v_a_4273_);
lean_dec(v_a_4263_);
v___x_4275_ = lean_box(0);
v_isShared_4276_ = v_isSharedCheck_4281_;
goto v_resetjp_4274_;
}
v_resetjp_4274_:
{
lean_object* v___x_4278_; 
if (v_isShared_4276_ == 0)
{
v___x_4278_ = v___x_4275_;
goto v_reusejp_4277_;
}
else
{
lean_object* v_reuseFailAlloc_4280_; 
v_reuseFailAlloc_4280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4280_, 0, v_a_4273_);
v___x_4278_ = v_reuseFailAlloc_4280_;
goto v_reusejp_4277_;
}
v_reusejp_4277_:
{
uint8_t v_tag_4279_; 
v_tag_4279_ = 0;
struct lean_results_1 _res = {v___x_4278_, v_tag_4279_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4282_; uint8_t v_tag_4283_; 
v_a_4282_ = lean_ctor_get(v___x_4262_, 0);
lean_inc(v_a_4282_);
lean_dec_ref_known(v___x_4262_, 1);
v_tag_4283_ = 1;
struct lean_results_1 _res = {v_a_4282_, v_tag_4283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___lam__0___boxed(lean_object* v_f_4284_, lean_object* v_s_4285_, lean_object* v_a_4286_, lean_object* v_b_4287_, lean_object* v___y_4288_, lean_object* v___y_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_){
_start:
{
lean_object* v_res_4293_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___lam__0(v_f_4284_, v_s_4285_, v_a_4286_, v_b_4287_, v___y_4288_, v___y_4289_, v___y_4290_, v___y_4291_);
v_res_4293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4293_, 0, _res.v0);
}
lean_dec(v___y_4291_);
lean_dec_ref(v___y_4290_);
lean_dec(v___y_4289_);
lean_dec_ref(v___y_4288_);
return v_res_4293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg(lean_object* v_map_4294_, lean_object* v_init_4295_, lean_object* v_f_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_){
_start:
{
lean_object* v___f_4302_; lean_object* v___y_4303_; uint8_t v___y_4304_; 
v___f_4302_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4302_, 0, v_f_4296_);
lean_inc_ref(v_map_4294_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(v___f_4302_, v_map_4294_, v_init_4295_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
v___y_4303_ = _res.v0;
v___y_4304_ = _res.v1;
}
if (v___y_4304_ == 0)
{
lean_object* v_a_4305_; uint8_t v_tag_4306_; 
v_a_4305_ = lean_ctor_get(v___y_4303_, 0);
lean_inc(v_a_4305_);
lean_dec(v___y_4303_);
v_tag_4306_ = 0;
struct lean_results_1 _res = {v_a_4305_, v_tag_4306_};
return _res;
}
else
{
uint8_t v_tag_4307_; 
v_tag_4307_ = 1;
struct lean_results_1 _res = {v___y_4303_, v_tag_4307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg___boxed(lean_object* v_map_4308_, lean_object* v_init_4309_, lean_object* v_f_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_){
_start:
{
lean_object* v_res_4316_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg(v_map_4308_, v_init_4309_, v_f_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_);
v_res_4316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4316_, 0, _res.v0);
}
lean_dec(v___y_4314_);
lean_dec_ref(v___y_4313_);
lean_dec(v___y_4312_);
lean_dec_ref(v___y_4311_);
lean_dec_ref(v_map_4308_);
return v_res_4316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg(lean_object* v___y_4317_){
_start:
{
lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v_env_4323_; lean_object* v___x_4324_; lean_object* v_ext_4325_; lean_object* v_toEnvExtension_4326_; lean_object* v_asyncMode_4327_; uint8_t v___x_4328_; lean_object* v___x_4329_; lean_object* v_categories_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; 
v___x_4319_ = lean_box(1);
v___x_4320_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_4321_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_4322_ = lean_st_ref_get(v___y_4317_);
v_env_4323_ = lean_ctor_get(v___x_4322_, 0);
lean_inc_ref(v_env_4323_);
lean_dec(v___x_4322_);
v___x_4324_ = l_Lean_Parser_parserExtension;
v_ext_4325_ = lean_ctor_get(v___x_4324_, 1);
v_toEnvExtension_4326_ = lean_ctor_get(v_ext_4325_, 0);
v_asyncMode_4327_ = lean_ctor_get(v_toEnvExtension_4326_, 2);
v___x_4328_ = 0;
v___x_4329_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_4321_, v___x_4324_, v_env_4323_, v_asyncMode_4327_, v___x_4328_);
v_categories_4330_ = lean_ctor_get(v___x_4329_, 2);
lean_inc_ref(v_categories_4330_);
lean_dec(v___x_4329_);
v___x_4331_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1));
v___x_4332_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(v_categories_4330_, v___x_4331_);
lean_dec_ref(v_categories_4330_);
if (lean_obj_tag(v___x_4332_) == 1)
{
lean_object* v_val_4333_; lean_object* v___y_4335_; lean_object* v___x_4342_; lean_object* v_toEnvExtension_4343_; lean_object* v_exportEntriesFn_4344_; lean_object* v_asyncMode_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v_importedEntries_4348_; lean_object* v_state_4349_; lean_object* v___x_4350_; lean_object* v_exported_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; uint8_t v___x_4355_; 
v_val_4333_ = lean_ctor_get(v___x_4332_, 0);
lean_inc(v_val_4333_);
lean_dec_ref_known(v___x_4332_, 1);
v___x_4342_ = l_Lean_Parser_Tactic_Doc_tacticNameExt;
v_toEnvExtension_4343_ = lean_ctor_get(v___x_4342_, 0);
v_exportEntriesFn_4344_ = lean_ctor_get(v___x_4342_, 4);
v_asyncMode_4345_ = lean_ctor_get(v_toEnvExtension_4343_, 2);
v___x_4346_ = lean_box(0);
v___x_4347_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4320_, v_toEnvExtension_4343_, v_env_4323_, v_asyncMode_4345_, v___x_4346_, v___x_4328_);
v_importedEntries_4348_ = lean_ctor_get(v___x_4347_, 0);
lean_inc_ref(v_importedEntries_4348_);
v_state_4349_ = lean_ctor_get(v___x_4347_, 1);
lean_inc(v_state_4349_);
lean_dec(v___x_4347_);
lean_inc_ref(v_exportEntriesFn_4344_);
v___x_4350_ = lean_apply_2(v_exportEntriesFn_4344_, v_env_4323_, v_state_4349_);
v_exported_4351_ = lean_ctor_get(v___x_4350_, 0);
lean_inc(v_exported_4351_);
lean_dec_ref(v___x_4350_);
v___x_4352_ = lean_array_push(v_importedEntries_4348_, v_exported_4351_);
v___x_4353_ = lean_unsigned_to_nat(0u);
v___x_4354_ = lean_array_get_size(v___x_4352_);
v___x_4355_ = lean_nat_dec_lt(v___x_4353_, v___x_4354_);
if (v___x_4355_ == 0)
{
lean_dec_ref(v___x_4352_);
v___y_4335_ = v___x_4319_;
goto v___jp_4334_;
}
else
{
size_t v___x_4356_; size_t v___x_4357_; lean_object* v___x_4358_; 
v___x_4356_ = ((size_t)0ULL);
v___x_4357_ = lean_usize_of_nat(v___x_4354_);
v___x_4358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__5(v___x_4352_, v___x_4356_, v___x_4357_, v___x_4319_);
lean_dec_ref(v___x_4352_);
v___y_4335_ = v___x_4358_;
goto v___jp_4334_;
}
v___jp_4334_:
{
lean_object* v_tables_4336_; lean_object* v_leadingTable_4337_; lean_object* v_trailingTable_4338_; lean_object* v_firstTokens_4339_; lean_object* v_firstTokens_4340_; uint8_t v_tag_4341_; 
v_tables_4336_ = lean_ctor_get(v_val_4333_, 2);
v_leadingTable_4337_ = lean_ctor_get(v_tables_4336_, 0);
v_trailingTable_4338_ = lean_ctor_get(v_tables_4336_, 2);
lean_inc(v_trailingTable_4338_);
lean_inc(v_leadingTable_4337_);
lean_inc(v_val_4333_);
v_firstTokens_4339_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(v_val_4333_, v_leadingTable_4337_, v___y_4335_);
v_firstTokens_4340_ = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_firstTacticTokens_addFirstTokens(v_val_4333_, v_trailingTable_4338_, v_firstTokens_4339_);
v_tag_4341_ = 0;
struct lean_results_1 _res = {v_firstTokens_4340_, v_tag_4341_};
return _res;
}
}
else
{
uint8_t v_tag_4359_; 
lean_dec(v___x_4332_);
lean_dec_ref(v_env_4323_);
v_tag_4359_ = 0;
struct lean_results_1 _res = {v___x_4319_, v_tag_4359_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg___boxed(lean_object* v___y_4360_, lean_object* v___y_4361_){
_start:
{
lean_object* v_res_4362_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg(v___y_4360_);
v_res_4362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4362_, 0, _res.v0);
}
lean_dec(v___y_4360_);
return v_res_4362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_allTacticDocs(uint8_t v_includeUnnamed_4365_, lean_object* v_a_4366_, lean_object* v_a_4367_, lean_object* v_a_4368_, lean_object* v_a_4369_){
_start:
{
lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v_env_4375_; lean_object* v___x_4376_; lean_object* v_toEnvExtension_4377_; lean_object* v_exportEntriesFn_4378_; lean_object* v_asyncMode_4379_; lean_object* v___x_4380_; uint8_t v___x_4381_; lean_object* v___x_4382_; lean_object* v_importedEntries_4383_; lean_object* v_state_4384_; lean_object* v___x_4385_; lean_object* v_exported_4386_; lean_object* v___x_4387_; size_t v_sz_4388_; size_t v___x_4389_; lean_object* v___y_4390_; uint8_t v___y_4391_; 
v___x_4371_ = lean_box(1);
v___x_4372_ = lean_obj_once(&l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2, &l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___closed__2);
v___x_4373_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_4374_ = lean_st_ref_get(v_a_4369_);
v_env_4375_ = lean_ctor_get(v___x_4374_, 0);
lean_inc_ref_n(v_env_4375_, 2);
lean_dec(v___x_4374_);
v___x_4376_ = l_Lean_Parser_Tactic_Doc_tacticTagExt;
v_toEnvExtension_4377_ = lean_ctor_get(v___x_4376_, 0);
v_exportEntriesFn_4378_ = lean_ctor_get(v___x_4376_, 4);
v_asyncMode_4379_ = lean_ctor_get(v_toEnvExtension_4377_, 2);
v___x_4380_ = lean_box(0);
v___x_4381_ = 0;
v___x_4382_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4372_, v_toEnvExtension_4377_, v_env_4375_, v_asyncMode_4379_, v___x_4380_, v___x_4381_);
v_importedEntries_4383_ = lean_ctor_get(v___x_4382_, 0);
lean_inc_ref(v_importedEntries_4383_);
v_state_4384_ = lean_ctor_get(v___x_4382_, 1);
lean_inc(v_state_4384_);
lean_dec(v___x_4382_);
lean_inc_ref(v_exportEntriesFn_4378_);
v___x_4385_ = lean_apply_2(v_exportEntriesFn_4378_, v_env_4375_, v_state_4384_);
v_exported_4386_ = lean_ctor_get(v___x_4385_, 0);
lean_inc(v_exported_4386_);
lean_dec_ref(v___x_4385_);
v___x_4387_ = lean_array_push(v_importedEntries_4383_, v_exported_4386_);
v_sz_4388_ = lean_array_size(v___x_4387_);
v___x_4389_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__1(v___x_4387_, v_sz_4388_, v___x_4389_, v___x_4371_, v_a_4366_, v_a_4367_, v_a_4368_, v_a_4369_);
v___y_4390_ = _res.v0;
v___y_4391_ = _res.v1;
}
lean_dec_ref(v___x_4387_);
if (v___y_4391_ == 0)
{
lean_object* v___x_4392_; lean_object* v_ext_4393_; lean_object* v_toEnvExtension_4394_; lean_object* v_asyncMode_4395_; lean_object* v___x_4396_; lean_object* v_categories_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4400_; 
v___x_4392_ = l_Lean_Parser_parserExtension;
v_ext_4393_ = lean_ctor_get(v___x_4392_, 1);
v_toEnvExtension_4394_ = lean_ctor_get(v_ext_4393_, 0);
v_asyncMode_4395_ = lean_ctor_get(v_toEnvExtension_4394_, 2);
v___x_4396_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_4373_, v___x_4392_, v_env_4375_, v_asyncMode_4395_, v___x_4381_);
v_categories_4397_ = lean_ctor_get(v___x_4396_, 2);
lean_inc_ref(v_categories_4397_);
lean_dec(v___x_4396_);
v___x_4398_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_allTacticDocs___closed__0));
v___x_4399_ = ((lean_object*)(l_Lean_Elab_Tactic_Doc_firstTacticTokens___redArg___lam__2___closed__1));
v___x_4400_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__3_spec__4___redArg(v_categories_4397_, v___x_4399_);
lean_dec_ref(v_categories_4397_);
if (lean_obj_tag(v___x_4400_) == 1)
{
lean_object* v_val_4401_; lean_object* v___y_4402_; uint8_t v___y_4403_; lean_object* v_kinds_4404_; lean_object* v___x_4405_; lean_object* v___f_4406_; lean_object* v___y_4407_; uint8_t v___y_4408_; 
v_val_4401_ = lean_ctor_get(v___x_4400_, 0);
lean_inc(v_val_4401_);
lean_dec_ref_known(v___x_4400_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg(v_a_4369_);
v___y_4402_ = _res.v0;
v___y_4403_ = _res.v1;
}
v_kinds_4404_ = lean_ctor_get(v_val_4401_, 1);
lean_inc_ref(v_kinds_4404_);
lean_dec(v_val_4401_);
v___x_4405_ = lean_box(v_includeUnnamed_4365_);
v___f_4406_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Doc_allTacticDocs___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4406_, 0, v_env_4375_);
lean_closure_set(v___f_4406_, 1, v___x_4380_);
lean_closure_set(v___f_4406_, 2, v___y_4390_);
lean_closure_set(v___f_4406_, 3, v___y_4402_);
lean_closure_set(v___f_4406_, 4, v___x_4405_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg(v_kinds_4404_, v___x_4398_, v___f_4406_, v_a_4366_, v_a_4367_, v_a_4368_, v_a_4369_);
v___y_4407_ = _res.v0;
v___y_4408_ = _res.v1;
}
lean_dec_ref(v_kinds_4404_);
struct lean_results_1 _res = {v___y_4407_, v___y_4408_};
return _res;
}
else
{
uint8_t v_tag_4409_; 
lean_dec(v___x_4400_);
lean_dec(v___y_4390_);
lean_dec_ref(v_env_4375_);
v_tag_4409_ = 0;
struct lean_results_1 _res = {v___x_4398_, v_tag_4409_};
return _res;
}
}
else
{
uint8_t v_tag_4410_; 
lean_dec_ref(v_env_4375_);
v_tag_4410_ = 1;
struct lean_results_1 _res = {v___y_4390_, v_tag_4410_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_allTacticDocs___boxed(lean_object* v_includeUnnamed_4411_, lean_object* v_a_4412_, lean_object* v_a_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_){
_start:
{
uint8_t v_includeUnnamed_boxed_4417_; lean_object* v_res_4418_; 
v_includeUnnamed_boxed_4417_ = lean_unbox(v_includeUnnamed_4411_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_allTacticDocs(v_includeUnnamed_boxed_4417_, v_a_4412_, v_a_4413_, v_a_4414_, v_a_4415_);
v_res_4418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4418_, 0, _res.v0);
}
lean_dec(v_a_4415_);
lean_dec_ref(v_a_4414_);
lean_dec(v_a_4413_);
lean_dec_ref(v_a_4412_);
return v_res_4418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0(lean_object* v_as_4419_, size_t v_sz_4420_, size_t v_i_4421_, lean_object* v_b_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___redArg(v_as_4419_, v_sz_4420_, v_i_4421_, v_b_4422_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0___boxed(lean_object* v_as_4430_, lean_object* v_sz_4431_, lean_object* v_i_4432_, lean_object* v_b_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_){
_start:
{
size_t v_sz_boxed_4439_; size_t v_i_boxed_4440_; lean_object* v_res_4441_; 
v_sz_boxed_4439_ = lean_unbox_usize(v_sz_4431_);
lean_dec(v_sz_4431_);
v_i_boxed_4440_ = lean_unbox_usize(v_i_4432_);
lean_dec(v_i_4432_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__0(v_as_4430_, v_sz_boxed_4439_, v_i_boxed_4440_, v_b_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___y_4437_);
v_res_4441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4441_, 0, _res.v0);
}
lean_dec(v___y_4437_);
lean_dec_ref(v___y_4436_);
lean_dec(v___y_4435_);
lean_dec_ref(v___y_4434_);
lean_dec_ref(v_as_4430_);
return v_res_4441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2(lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_){
_start:
{
return l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___redArg(v___y_4445_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2___boxed(lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_, lean_object* v___y_4453_){
_start:
{
lean_object* v_res_4454_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_firstTacticTokens___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__2(v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_);
v_res_4454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4454_, 0, _res.v0);
}
lean_dec(v___y_4452_);
lean_dec_ref(v___y_4451_);
lean_dec(v___y_4450_);
lean_dec_ref(v___y_4449_);
return v_res_4454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3(lean_object* v_00_u03c3_4455_, lean_object* v_00_u03b2_4456_, lean_object* v_map_4457_, lean_object* v_init_4458_, lean_object* v_f_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_){
_start:
{
return l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___redArg(v_map_4457_, v_init_4458_, v_f_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3___boxed(lean_object* v_00_u03c3_4467_, lean_object* v_00_u03b2_4468_, lean_object* v_map_4469_, lean_object* v_init_4470_, lean_object* v_f_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_){
_start:
{
lean_object* v_res_4477_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3(v_00_u03c3_4467_, v_00_u03b2_4468_, v_map_4469_, v_init_4470_, v_f_4471_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_);
v_res_4477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4477_, 0, _res.v0);
}
lean_dec(v___y_4475_);
lean_dec_ref(v___y_4474_);
lean_dec(v___y_4473_);
lean_dec_ref(v___y_4472_);
lean_dec_ref(v_map_4469_);
return v_res_4477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___redArg(lean_object* v_map_4478_, lean_object* v_f_4479_, lean_object* v_init_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(v_f_4479_, v_map_4478_, v_init_4480_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___redArg___boxed(lean_object* v_map_4488_, lean_object* v_f_4489_, lean_object* v_init_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_){
_start:
{
lean_object* v_res_4496_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___redArg(v_map_4488_, v_f_4489_, v_init_4490_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_);
v_res_4496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4496_, 0, _res.v0);
}
lean_dec(v___y_4494_);
lean_dec_ref(v___y_4493_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
return v_res_4496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3(lean_object* v_00_u03c3_4497_, lean_object* v_00_u03c3_4498_, lean_object* v_00_u03b2_4499_, lean_object* v_map_4500_, lean_object* v_f_4501_, lean_object* v_init_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_, lean_object* v___y_4506_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(v_f_4501_, v_map_4500_, v_init_4502_, v___y_4503_, v___y_4504_, v___y_4505_, v___y_4506_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3___boxed(lean_object* v_00_u03c3_4510_, lean_object* v_00_u03c3_4511_, lean_object* v_00_u03b2_4512_, lean_object* v_map_4513_, lean_object* v_f_4514_, lean_object* v_init_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_){
_start:
{
lean_object* v_res_4521_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3(v_00_u03c3_4510_, v_00_u03c3_4511_, v_00_u03b2_4512_, v_map_4513_, v_f_4514_, v_init_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_);
v_res_4521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4521_, 0, _res.v0);
}
lean_dec(v___y_4519_);
lean_dec_ref(v___y_4518_);
lean_dec(v___y_4517_);
lean_dec_ref(v___y_4516_);
return v_res_4521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4(lean_object* v_00_u03c3_4522_, lean_object* v_00_u03c3_4523_, lean_object* v_00_u03b1_4524_, lean_object* v_00_u03b2_4525_, lean_object* v_f_4526_, lean_object* v_x_4527_, lean_object* v_x_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___redArg(v_f_4526_, v_x_4527_, v_x_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4___boxed(lean_object* v_00_u03c3_4536_, lean_object* v_00_u03c3_4537_, lean_object* v_00_u03b1_4538_, lean_object* v_00_u03b2_4539_, lean_object* v_f_4540_, lean_object* v_x_4541_, lean_object* v_x_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_){
_start:
{
lean_object* v_res_4548_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4(v_00_u03c3_4536_, v_00_u03c3_4537_, v_00_u03b1_4538_, v_00_u03b2_4539_, v_f_4540_, v_x_4541_, v_x_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
v_res_4548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4548_, 0, _res.v0);
}
lean_dec(v___y_4546_);
lean_dec_ref(v___y_4545_);
lean_dec(v___y_4544_);
lean_dec_ref(v___y_4543_);
return v_res_4548_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b1_4549_, lean_object* v_00_u03b2_4550_, lean_object* v_00_u03c3_4551_, lean_object* v_00_u03c3_4552_, lean_object* v_f_4553_, lean_object* v_as_4554_, size_t v_i_4555_, size_t v_stop_4556_, lean_object* v_b_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4553_, v_as_4554_, v_i_4555_, v_stop_4556_, v_b_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4565_, lean_object* v_00_u03b2_4566_, lean_object* v_00_u03c3_4567_, lean_object* v_00_u03c3_4568_, lean_object* v_f_4569_, lean_object* v_as_4570_, lean_object* v_i_4571_, lean_object* v_stop_4572_, lean_object* v_b_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_){
_start:
{
size_t v_i_boxed_4579_; size_t v_stop_boxed_4580_; lean_object* v_res_4581_; 
v_i_boxed_4579_ = lean_unbox_usize(v_i_4571_);
lean_dec(v_i_4571_);
v_stop_boxed_4580_ = lean_unbox_usize(v_stop_4572_);
lean_dec(v_stop_4572_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__5(v_00_u03b1_4565_, v_00_u03b2_4566_, v_00_u03c3_4567_, v_00_u03c3_4568_, v_f_4569_, v_as_4570_, v_i_boxed_4579_, v_stop_boxed_4580_, v_b_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_);
v_res_4581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4581_, 0, _res.v0);
}
lean_dec(v___y_4577_);
lean_dec_ref(v___y_4576_);
lean_dec(v___y_4575_);
lean_dec_ref(v___y_4574_);
lean_dec_ref(v_as_4570_);
return v_res_4581_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6(lean_object* v_00_u03c3_4582_, lean_object* v_00_u03c3_4583_, lean_object* v_00_u03b1_4584_, lean_object* v_00_u03b2_4585_, lean_object* v_f_4586_, lean_object* v_keys_4587_, lean_object* v_vals_4588_, lean_object* v_heq_4589_, lean_object* v_i_4590_, lean_object* v_acc_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4586_, v_keys_4587_, v_vals_4588_, v_i_4590_, v_acc_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03c3_4599_, lean_object* v_00_u03c3_4600_, lean_object* v_00_u03b1_4601_, lean_object* v_00_u03b2_4602_, lean_object* v_f_4603_, lean_object* v_keys_4604_, lean_object* v_vals_4605_, lean_object* v_heq_4606_, lean_object* v_i_4607_, lean_object* v_acc_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_){
_start:
{
lean_object* v_res_4614_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Elab_Tactic_Doc_allTacticDocs_spec__3_spec__3_spec__4_spec__6(v_00_u03c3_4599_, v_00_u03c3_4600_, v_00_u03b1_4601_, v_00_u03b2_4602_, v_f_4603_, v_keys_4604_, v_vals_4605_, v_heq_4606_, v_i_4607_, v_acc_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_);
v_res_4614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4614_, 0, _res.v0);
}
lean_dec(v___y_4612_);
lean_dec_ref(v___y_4611_);
lean_dec(v___y_4610_);
lean_dec_ref(v___y_4609_);
lean_dec_ref(v_vals_4605_);
lean_dec_ref(v_keys_4604_);
return v_res_4614_;
}
}
lean_object* runtime_initialize_Lean_DocString(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Add(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_DocString(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Tactic_Doc(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Doc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabTacticExtension___regBuiltin_Lean_Elab_Tactic_Doc_elabTacticExtension_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabRegisterTacticTag___regBuiltin_Lean_Elab_Tactic_Doc_elabRegisterTacticTag_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_docString__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Doc_0__Lean_Elab_Tactic_Doc_elabPrintTacTags___regBuiltin_Lean_Elab_Tactic_Doc_elabPrintTacTags_declRange__5___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Doc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_DocString(uint8_t builtin);
lean_object* initialize_Lean_DocString_Add(uint8_t builtin);
lean_object* initialize_Lean_Elab_DocString(uint8_t builtin);
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Parser_Tactic_Doc(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Doc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Doc(builtin);
}
#ifdef __cplusplus
}
#endif
