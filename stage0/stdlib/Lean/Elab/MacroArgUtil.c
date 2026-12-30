// Lean compiler output
// Module: Lean.Elab.MacroArgUtil
// Imports: public import Lean.Elab.Syntax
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_mkAntiquotNode(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Parser_getParserAliasInfo(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabParserName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
struct lean_results_1 l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_mkAntiquotSuffixSpliceNode(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Lean_Elab_Term_expandMacrosReportingDeprecated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesIdent(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_strLitToPattern___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Syntax"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cat"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 91, 11, 245, 227, 176, 7, 196)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "unary"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 77, 42, 108, 13, 102, 39, 65)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "precedence"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__8_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__8_value),LEAN_SCALAR_PTR_LITERAL(69, 243, 176, 51, 48, 112, 202, 160)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__0 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 185, 174, 62, 133, 84, 210, 196)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1_value;
static const lean_array_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "strLit"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__3 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__3_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__4 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__7 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__7_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "unknown parser declaration/category/alias `"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__8 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__9;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__10 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__10_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__0 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1(lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__3;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__4_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__5_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__6_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__7;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__9;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__10 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__10_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__10_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__11 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__11_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__12;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__13_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__14;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__15 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__15_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__16;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__19_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__20_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "atom"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__0 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 22, 146, 169, 39, 242, 124, 88)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "nonReserved"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__2 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 78, 166, 169, 121, 44, 215, 226)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__4 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__4_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sepBy"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__9 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__9_value),LEAN_SCALAR_PTR_LITERAL(195, 96, 22, 193, 32, 12, 216, 27)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "sepBy1"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__11 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value_aux_2),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__11_value),LEAN_SCALAR_PTR_LITERAL(61, 224, 0, 238, 204, 234, 239, 47)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__9_value),LEAN_SCALAR_PTR_LITERAL(196, 56, 254, 223, 11, 70, 55, 147)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__14 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__14_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__15 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__15_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__16 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__16_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__17 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__17_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optional"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__19 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__19_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__19_value),LEAN_SCALAR_PTR_LITERAL(233, 141, 154, 50, 143, 135, 42, 252)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__20 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__20_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "many"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__21 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__21_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__21_value),LEAN_SCALAR_PTR_LITERAL(41, 35, 40, 86, 189, 97, 244, 31)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__22 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__22_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "many1"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__23 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__23_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__23_value),LEAN_SCALAR_PTR_LITERAL(55, 136, 52, 6, 12, 19, 78, 239)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__24 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__24_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "interpolatedStr"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__25 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__25_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__25_value),LEAN_SCALAR_PTR_LITERAL(156, 58, 177, 246, 99, 11, 16, 252)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__26 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__26_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "withPosition"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__27 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__27_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__27_value),LEAN_SCALAR_PTR_LITERAL(246, 171, 180, 145, 132, 143, 108, 238)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__28 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__28_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__29;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__30 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__30_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__30_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__31 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__31_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "interpolatedStrKind"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__32 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__32_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__32_value),LEAN_SCALAR_PTR_LITERAL(239, 118, 32, 248, 73, 51, 110, 198)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__33 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__33_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__34 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__34_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "token_antiquot"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__35 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__35_value;
static const lean_ctor_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__35_value),LEAN_SCALAR_PTR_LITERAL(33, 159, 231, 44, 235, 156, 55, 135)}};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__36 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__36_value;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "%"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__37 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__37_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38;
static const lean_string_object l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "$"};
static const lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__39 = (const lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__39_value;
static lean_once_cell_t l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_expandMacroArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__7_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Command_expandMacroArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Command_expandMacroArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_expandMacroArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_Command_expandMacroArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_expandMacroArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Command_expandMacroArg___closed__0 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_expandMacroArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___closed__1 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_expandMacroArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "macroArg"};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___closed__2 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(198, 202, 94, 136, 146, 138, 176, 98)}};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___closed__3 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__3_value;
static const lean_string_object l_Lean_Elab_Command_expandMacroArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___closed__4 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Command_expandMacroArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_expandMacroArg___closed__5;
static const lean_ctor_object l_Lean_Elab_Command_expandMacroArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Elab_Command_expandMacroArg___closed__6 = (const lean_object*)&l_Lean_Elab_Command_expandMacroArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_expandMacroArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_expandMacroArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = lean_nat_dec_eq(v_val_6_, v_val_7_);
return v___x_8_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(v_x_9_, v_x_10_);
lean_dec(v_x_10_);
lean_dec(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0(lean_object* v_00___16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
return v___x_17_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(lean_object* v_id_18_, lean_object* v___x_19_, uint8_t v___x_20_, uint8_t v___x_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v___x_26_; lean_object* v___y_27_; uint8_t v___y_28_; 
v___x_26_ = l_Lean_TSyntax_getId(v_id_18_);
{
struct lean_results_1 _res = l_Lean_Parser_getParserAliasInfo(v___x_26_);
v___y_27_ = _res.v0;
v___y_28_ = _res.v1;
}
lean_dec(v___x_26_);
if (v___y_28_ == 0)
{
lean_object* v_stackSz_x3f_29_; lean_object* v___x_30_; uint8_t v___x_31_; 
v_stackSz_x3f_29_ = lean_ctor_get(v___y_27_, 1);
lean_inc(v_stackSz_x3f_29_);
lean_dec(v___y_27_);
v___x_30_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_30_, 0, v___x_19_);
v___x_31_ = l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(v_stackSz_x3f_29_, v___x_30_);
lean_dec_ref_known(v___x_30_, 1);
lean_dec(v_stackSz_x3f_29_);
if (v___x_31_ == 0)
{
uint8_t v_tag_32_; lean_object* v___x_33_; 
v_tag_32_ = 0;
v___x_33_ = lean_box(v___x_20_);
struct lean_results_1 _res = {v___x_33_, v_tag_32_};
return _res;
}
else
{
uint8_t v_tag_34_; lean_object* v___x_35_; 
v_tag_34_ = 0;
v___x_35_ = lean_box(v___x_21_);
struct lean_results_1 _res = {v___x_35_, v_tag_34_};
return _res;
}
}
else
{
lean_object* v_ref_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v_tag_41_; 
lean_dec(v___x_19_);
v_ref_36_ = lean_ctor_get(v___y_23_, 7);
v___x_37_ = lean_io_error_to_string(v___y_27_);
v___x_38_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_inc(v_ref_36_);
v___x_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_40_, 0, v_ref_36_);
lean_ctor_set(v___x_40_, 1, v___x_39_);
v_tag_41_ = 1;
struct lean_results_1 _res = {v___x_40_, v_tag_41_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0___boxed(lean_object* v_id_42_, lean_object* v___x_43_, lean_object* v___x_44_, lean_object* v___x_45_, lean_object* v_x_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
uint8_t v___x_11777__boxed_50_; uint8_t v___x_11778__boxed_51_; lean_object* v_res_52_; 
v___x_11777__boxed_50_ = lean_unbox(v___x_44_);
v___x_11778__boxed_51_ = lean_unbox(v___x_45_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_42_, v___x_43_, v___x_11777__boxed_50_, v___x_11778__boxed_51_, v_x_46_, v___y_47_, v___y_48_);
v_res_52_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_52_, 0, _res.v0);
}
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec(v_id_42_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4(uint8_t v___x_75_, lean_object* v_as_76_, size_t v_i_77_, size_t v_stop_78_, lean_object* v_b_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_a_84_; uint8_t v___x_89_; 
v___x_89_ = lean_usize_dec_eq(v_i_77_, v_stop_78_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___y_97_; uint8_t v___x_102_; 
v___x_90_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4));
v___x_91_ = lean_unsigned_to_nat(0u);
v___x_92_ = lean_unsigned_to_nat(1u);
v___x_93_ = lean_array_uget_borrowed(v_as_76_, v_i_77_);
lean_inc(v___x_93_);
v___x_102_ = l_Lean_Syntax_isOfKind(v___x_93_, v___x_90_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6));
lean_inc(v___x_93_);
v___x_104_ = l_Lean_Syntax_isOfKind(v___x_93_, v___x_103_);
if (v___x_104_ == 0)
{
goto v___jp_94_;
}
else
{
lean_object* v_id_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_id_105_ = l_Lean_Syntax_getArg(v___x_93_, v___x_91_);
v___x_106_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_105_);
v___x_107_ = l_Lean_Syntax_isOfKind(v_id_105_, v___x_106_);
if (v___x_107_ == 0)
{
lean_dec(v_id_105_);
goto v___jp_94_;
}
else
{
lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_108_ = lean_unsigned_to_nat(2u);
v___x_109_ = l_Lean_Syntax_getArg(v___x_93_, v___x_108_);
v___x_110_ = l_Lean_Syntax_matchesNull(v___x_109_, v___x_92_);
if (v___x_110_ == 0)
{
lean_dec(v_id_105_);
goto v___jp_94_;
}
else
{
lean_object* v___x_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
v___x_111_ = l_Lean_TSyntax_getId(v_id_105_);
lean_dec(v_id_105_);
{
struct lean_results_1 _res = l_Lean_Parser_getParserAliasInfo(v___x_111_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
lean_dec(v___x_111_);
if (v___y_113_ == 0)
{
lean_object* v_stackSz_x3f_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v_stackSz_x3f_114_ = lean_ctor_get(v___y_112_, 1);
lean_inc(v_stackSz_x3f_114_);
lean_dec(v___y_112_);
v___x_115_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__7));
v___x_116_ = l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(v_stackSz_x3f_114_, v___x_115_);
lean_dec(v_stackSz_x3f_114_);
if (v___x_116_ == 0)
{
goto v___jp_94_;
}
else
{
v_a_84_ = v_b_79_;
goto v___jp_83_;
}
}
else
{
lean_object* v_ref_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v_tag_122_; 
lean_dec_ref(v_b_79_);
v_ref_117_ = lean_ctor_get(v___y_80_, 7);
v___x_118_ = lean_io_error_to_string(v___y_112_);
v___x_119_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
v___x_120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_120_, 0, v___x_119_);
lean_inc(v_ref_117_);
v___x_121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_121_, 0, v_ref_117_);
lean_ctor_set(v___x_121_, 1, v___x_120_);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___x_121_, v_tag_122_};
return _res;
}
}
}
}
}
else
{
lean_object* v_id_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v_id_123_ = l_Lean_Syntax_getArg(v___x_93_, v___x_91_);
v___x_124_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_123_);
v___x_125_ = l_Lean_Syntax_isOfKind(v_id_123_, v___x_124_);
if (v___x_125_ == 0)
{
lean_dec(v_id_123_);
goto v___jp_94_;
}
else
{
lean_object* v___x_126_; uint8_t v___x_127_; 
v___x_126_ = l_Lean_Syntax_getArg(v___x_93_, v___x_92_);
v___x_127_ = l_Lean_Syntax_isNone(v___x_126_);
if (v___x_127_ == 0)
{
uint8_t v___x_128_; 
lean_inc(v___x_126_);
v___x_128_ = l_Lean_Syntax_matchesNull(v___x_126_, v___x_92_);
if (v___x_128_ == 0)
{
lean_dec(v___x_126_);
lean_dec(v_id_123_);
goto v___jp_94_;
}
else
{
lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_129_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9));
v___x_130_ = l_Lean_Syntax_getArg(v___x_126_, v___x_91_);
lean_dec(v___x_126_);
v___x_131_ = l_Lean_Syntax_isOfKind(v___x_130_, v___x_129_);
if (v___x_131_ == 0)
{
lean_dec(v_id_123_);
goto v___jp_94_;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_132_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_123_, v___x_91_, v___x_102_, v___x_75_, v___x_132_, v___y_80_, v___y_81_);
v___x_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_133_, 0, _res.v0);
}
lean_dec(v_id_123_);
v___y_97_ = v___x_133_;
goto v___jp_96_;
}
}
}
else
{
lean_object* v___x_134_; lean_object* v___x_135_; 
lean_dec(v___x_126_);
v___x_134_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_123_, v___x_91_, v___x_102_, v___x_75_, v___x_134_, v___y_80_, v___y_81_);
v___x_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_135_, 0, _res.v0);
}
lean_dec(v_id_123_);
v___y_97_ = v___x_135_;
goto v___jp_96_;
}
}
}
v___jp_94_:
{
lean_object* v___x_95_; 
lean_inc(v___x_93_);
v___x_95_ = lean_array_push(v_b_79_, v___x_93_);
v_a_84_ = v___x_95_;
goto v___jp_83_;
}
v___jp_96_:
{
if (lean_ptr_tag(v___y_97_) == 0)
{
lean_object* v_a_98_; uint8_t v___x_99_; 
v_a_98_ = lean_ctor_get(v___y_97_, 0);
lean_inc(v_a_98_);
lean_dec_ref_known(v___y_97_, 1);
v___x_99_ = lean_unbox(v_a_98_);
lean_dec(v_a_98_);
if (v___x_99_ == 0)
{
v_a_84_ = v_b_79_;
goto v___jp_83_;
}
else
{
goto v___jp_94_;
}
}
else
{
lean_object* v_a_100_; uint8_t v_tag_101_; 
lean_dec_ref(v_b_79_);
v_a_100_ = lean_ctor_get(v___y_97_, 0);
lean_inc(v_a_100_);
lean_dec_ref_known(v___y_97_, 1);
v_tag_101_ = 1;
struct lean_results_1 _res = {v_a_100_, v_tag_101_};
return _res;
}
}
}
else
{
uint8_t v_tag_136_; 
v_tag_136_ = 0;
struct lean_results_1 _res = {v_b_79_, v_tag_136_};
return _res;
}
v___jp_83_:
{
size_t v___x_85_; size_t v___x_86_; 
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_add(v_i_77_, v___x_85_);
v_i_77_ = v___x_86_;
v_b_79_ = v_a_84_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___boxed(lean_object* v___x_137_, lean_object* v_as_138_, lean_object* v_i_139_, lean_object* v_stop_140_, lean_object* v_b_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
uint8_t v___x_11882__boxed_145_; size_t v_i_boxed_146_; size_t v_stop_boxed_147_; lean_object* v_res_148_; 
v___x_11882__boxed_145_ = lean_unbox(v___x_137_);
v_i_boxed_146_ = lean_unbox_usize(v_i_139_);
lean_dec(v_i_139_);
v_stop_boxed_147_ = lean_unbox_usize(v_stop_140_);
lean_dec(v_stop_140_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4(v___x_11882__boxed_145_, v_as_138_, v_i_boxed_146_, v_stop_boxed_147_, v_b_141_, v___y_142_, v___y_143_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec_ref(v_as_138_);
return v_res_148_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3(uint8_t v___x_149_, lean_object* v_as_150_, size_t v_i_151_, size_t v_stop_152_, lean_object* v_b_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
lean_object* v_a_158_; uint8_t v___x_163_; 
v___x_163_ = lean_usize_dec_eq(v_i_151_, v_stop_152_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___y_171_; uint8_t v___x_176_; 
v___x_164_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4));
v___x_165_ = lean_unsigned_to_nat(0u);
v___x_166_ = lean_unsigned_to_nat(1u);
v___x_167_ = lean_array_uget_borrowed(v_as_150_, v_i_151_);
lean_inc(v___x_167_);
v___x_176_ = l_Lean_Syntax_isOfKind(v___x_167_, v___x_164_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6));
lean_inc(v___x_167_);
v___x_178_ = l_Lean_Syntax_isOfKind(v___x_167_, v___x_177_);
if (v___x_178_ == 0)
{
goto v___jp_168_;
}
else
{
lean_object* v_id_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_id_179_ = l_Lean_Syntax_getArg(v___x_167_, v___x_165_);
v___x_180_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_179_);
v___x_181_ = l_Lean_Syntax_isOfKind(v_id_179_, v___x_180_);
if (v___x_181_ == 0)
{
lean_dec(v_id_179_);
goto v___jp_168_;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_182_ = lean_unsigned_to_nat(2u);
v___x_183_ = l_Lean_Syntax_getArg(v___x_167_, v___x_182_);
v___x_184_ = l_Lean_Syntax_matchesNull(v___x_183_, v___x_166_);
if (v___x_184_ == 0)
{
lean_dec(v_id_179_);
goto v___jp_168_;
}
else
{
lean_object* v___x_185_; lean_object* v___y_186_; uint8_t v___y_187_; 
v___x_185_ = l_Lean_TSyntax_getId(v_id_179_);
lean_dec(v_id_179_);
{
struct lean_results_1 _res = l_Lean_Parser_getParserAliasInfo(v___x_185_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
lean_dec(v___x_185_);
if (v___y_187_ == 0)
{
lean_object* v_stackSz_x3f_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
v_stackSz_x3f_188_ = lean_ctor_get(v___y_186_, 1);
lean_inc(v_stackSz_x3f_188_);
lean_dec(v___y_186_);
v___x_189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__7));
v___x_190_ = l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(v_stackSz_x3f_188_, v___x_189_);
lean_dec(v_stackSz_x3f_188_);
if (v___x_190_ == 0)
{
goto v___jp_168_;
}
else
{
v_a_158_ = v_b_153_;
goto v___jp_157_;
}
}
else
{
lean_object* v_ref_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v_tag_196_; 
lean_dec_ref(v_b_153_);
v_ref_191_ = lean_ctor_get(v___y_154_, 7);
v___x_192_ = lean_io_error_to_string(v___y_186_);
v___x_193_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
v___x_194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
lean_inc(v_ref_191_);
v___x_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_195_, 0, v_ref_191_);
lean_ctor_set(v___x_195_, 1, v___x_194_);
v_tag_196_ = 1;
struct lean_results_1 _res = {v___x_195_, v_tag_196_};
return _res;
}
}
}
}
}
else
{
lean_object* v_id_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v_id_197_ = l_Lean_Syntax_getArg(v___x_167_, v___x_165_);
v___x_198_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_197_);
v___x_199_ = l_Lean_Syntax_isOfKind(v_id_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_dec(v_id_197_);
goto v___jp_168_;
}
else
{
lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = l_Lean_Syntax_getArg(v___x_167_, v___x_166_);
v___x_201_ = l_Lean_Syntax_isNone(v___x_200_);
if (v___x_201_ == 0)
{
uint8_t v___x_202_; 
lean_inc(v___x_200_);
v___x_202_ = l_Lean_Syntax_matchesNull(v___x_200_, v___x_166_);
if (v___x_202_ == 0)
{
lean_dec(v___x_200_);
lean_dec(v_id_197_);
goto v___jp_168_;
}
else
{
lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_203_ = l_Lean_Syntax_getArg(v___x_200_, v___x_165_);
lean_dec(v___x_200_);
v___x_204_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9));
v___x_205_ = l_Lean_Syntax_isOfKind(v___x_203_, v___x_204_);
if (v___x_205_ == 0)
{
lean_dec(v_id_197_);
goto v___jp_168_;
}
else
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_197_, v___x_165_, v___x_176_, v___x_149_, v___x_206_, v___y_154_, v___y_155_);
v___x_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_207_, 0, _res.v0);
}
lean_dec(v_id_197_);
v___y_171_ = v___x_207_;
goto v___jp_170_;
}
}
}
else
{
lean_object* v___x_208_; lean_object* v___x_209_; 
lean_dec(v___x_200_);
v___x_208_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_197_, v___x_165_, v___x_176_, v___x_149_, v___x_208_, v___y_154_, v___y_155_);
v___x_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_209_, 0, _res.v0);
}
lean_dec(v_id_197_);
v___y_171_ = v___x_209_;
goto v___jp_170_;
}
}
}
v___jp_168_:
{
lean_object* v___x_169_; 
lean_inc(v___x_167_);
v___x_169_ = lean_array_push(v_b_153_, v___x_167_);
v_a_158_ = v___x_169_;
goto v___jp_157_;
}
v___jp_170_:
{
if (lean_ptr_tag(v___y_171_) == 0)
{
lean_object* v_a_172_; uint8_t v___x_173_; 
v_a_172_ = lean_ctor_get(v___y_171_, 0);
lean_inc(v_a_172_);
lean_dec_ref_known(v___y_171_, 1);
v___x_173_ = lean_unbox(v_a_172_);
lean_dec(v_a_172_);
if (v___x_173_ == 0)
{
v_a_158_ = v_b_153_;
goto v___jp_157_;
}
else
{
goto v___jp_168_;
}
}
else
{
lean_object* v_a_174_; uint8_t v_tag_175_; 
lean_dec_ref(v_b_153_);
v_a_174_ = lean_ctor_get(v___y_171_, 0);
lean_inc(v_a_174_);
lean_dec_ref_known(v___y_171_, 1);
v_tag_175_ = 1;
struct lean_results_1 _res = {v_a_174_, v_tag_175_};
return _res;
}
}
}
else
{
uint8_t v_tag_210_; 
v_tag_210_ = 0;
struct lean_results_1 _res = {v_b_153_, v_tag_210_};
return _res;
}
v___jp_157_:
{
size_t v___x_159_; size_t v___x_160_; 
v___x_159_ = ((size_t)1ULL);
v___x_160_ = lean_usize_add(v_i_151_, v___x_159_);
v_i_151_ = v___x_160_;
v_b_153_ = v_a_158_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3___boxed(lean_object* v___x_211_, lean_object* v_as_212_, lean_object* v_i_213_, lean_object* v_stop_214_, lean_object* v_b_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
uint8_t v___x_12051__boxed_219_; size_t v_i_boxed_220_; size_t v_stop_boxed_221_; lean_object* v_res_222_; 
v___x_12051__boxed_219_ = lean_unbox(v___x_211_);
v_i_boxed_220_ = lean_unbox_usize(v_i_213_);
lean_dec(v_i_213_);
v_stop_boxed_221_ = lean_unbox_usize(v_stop_214_);
lean_dec(v_stop_214_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3(v___x_12051__boxed_219_, v_as_212_, v_i_boxed_220_, v_stop_boxed_221_, v_b_215_, v___y_216_, v___y_217_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v___y_217_);
lean_dec_ref(v___y_216_);
lean_dec_ref(v_as_212_);
return v_res_222_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__4(lean_object* v_opts_223_, lean_object* v_opt_224_){
_start:
{
lean_object* v_name_225_; lean_object* v_defValue_226_; lean_object* v_map_227_; lean_object* v___x_228_; 
v_name_225_ = lean_ctor_get(v_opt_224_, 0);
v_defValue_226_ = lean_ctor_get(v_opt_224_, 1);
v_map_227_ = lean_ctor_get(v_opts_223_, 0);
v___x_228_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_227_, v_name_225_);
if (!lean_is_scalar(v___x_228_))
{
lean_object* v_val_230_; 
v_val_230_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_val_230_);
lean_dec_ref_known(v___x_228_, 1);
if (lean_obj_tag(v_val_230_) == 1)
{
uint8_t v_v_231_; 
v_v_231_ = lean_ctor_get_uint8(v_val_230_, 0);
lean_dec_ref_known(v_val_230_, 0);
return v_v_231_;
}
else
{
uint8_t v___x_232_; 
lean_dec(v_val_230_);
v___x_232_ = lean_unbox(v_defValue_226_);
return v___x_232_;
}
}
else
{
uint8_t v___x_229_; 
v___x_229_ = lean_unbox(v_defValue_226_);
return v___x_229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__4___boxed(lean_object* v_opts_233_, lean_object* v_opt_234_){
_start:
{
uint8_t v_res_235_; lean_object* v_r_236_; 
v_res_235_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__4(v_opts_233_, v_opt_234_);
lean_dec_ref(v_opt_234_);
lean_dec_ref(v_opts_233_);
v_r_236_ = lean_box(v_res_235_);
return v_r_236_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5(lean_object* v_x_244_, lean_object* v_x_245_){
_start:
{
if (!lean_is_scalar(v_x_245_))
{
lean_object* v_head_246_; lean_object* v_tail_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_269_; 
v_head_246_ = lean_ctor_get(v_x_245_, 0);
v_tail_247_ = lean_ctor_get(v_x_245_, 1);
v_isSharedCheck_269_ = !lean_is_exclusive(v_x_245_);
if (v_isSharedCheck_269_ == 0)
{
v___x_249_ = v_x_245_;
v_isShared_250_ = v_isSharedCheck_269_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_tail_247_);
lean_inc(v_head_246_);
lean_dec(v_x_245_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_269_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v_before_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_267_; 
v_before_251_ = lean_ctor_get(v_head_246_, 0);
v_isSharedCheck_267_ = !lean_is_exclusive(v_head_246_);
if (v_isSharedCheck_267_ == 0)
{
lean_object* v_unused_268_; 
v_unused_268_ = lean_ctor_get(v_head_246_, 1);
lean_dec(v_unused_268_);
v___x_253_ = v_head_246_;
v_isShared_254_ = v_isSharedCheck_267_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_before_251_);
lean_dec(v_head_246_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_267_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_255_; lean_object* v___x_257_; 
v___x_255_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__0));
if (v_isShared_254_ == 0)
{
lean_ctor_set_tag(v___x_253_, 8);
lean_ctor_set(v___x_253_, 1, v___x_255_);
lean_ctor_set(v___x_253_, 0, v_x_244_);
v___x_257_ = v___x_253_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_x_244_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_255_);
v___x_257_ = v_reuseFailAlloc_266_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
lean_object* v___x_258_; lean_object* v___x_260_; 
v___x_258_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__3));
if (v_isShared_250_ == 0)
{
lean_ctor_set_tag(v___x_249_, 8);
lean_ctor_set(v___x_249_, 1, v___x_258_);
lean_ctor_set(v___x_249_, 0, v___x_257_);
v___x_260_ = v___x_249_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v___x_258_);
v___x_260_ = v_reuseFailAlloc_265_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_261_ = l_Lean_MessageData_ofSyntax(v_before_251_);
v___x_262_ = l_Lean_indentD(v___x_261_);
v___x_263_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_260_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v_x_244_ = v___x_263_;
v_x_245_ = v_tail_247_;
goto _start;
}
}
}
}
}
else
{
return v_x_244_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg(lean_object* v_msgData_275_, lean_object* v_macroStack_276_, lean_object* v___y_277_){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v_scopes_281_; lean_object* v___x_282_; lean_object* v_opts_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_279_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_280_ = lean_st_ref_get(v___y_277_);
v_scopes_281_ = lean_ctor_get(v___x_280_, 2);
lean_inc(v_scopes_281_);
lean_dec(v___x_280_);
v___x_282_ = l_List_head_x21___redArg(v___x_279_, v_scopes_281_);
lean_dec(v_scopes_281_);
v_opts_283_ = lean_ctor_get(v___x_282_, 1);
lean_inc_ref(v_opts_283_);
lean_dec(v___x_282_);
v___x_284_ = l_Lean_Elab_pp_macroStack;
v___x_285_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__4(v_opts_283_, v___x_284_);
lean_dec_ref(v_opts_283_);
if (v___x_285_ == 0)
{
uint8_t v_tag_286_; 
lean_dec(v_macroStack_276_);
v_tag_286_ = 0;
struct lean_results_1 _res = {v_msgData_275_, v_tag_286_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_276_))
{
lean_object* v_head_288_; lean_object* v_after_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_304_; 
v_head_288_ = lean_ctor_get(v_macroStack_276_, 0);
lean_inc(v_head_288_);
v_after_289_ = lean_ctor_get(v_head_288_, 1);
v_isSharedCheck_304_ = !lean_is_exclusive(v_head_288_);
if (v_isSharedCheck_304_ == 0)
{
lean_object* v_unused_305_; 
v_unused_305_ = lean_ctor_get(v_head_288_, 0);
lean_dec(v_unused_305_);
v___x_291_ = v_head_288_;
v_isShared_292_ = v_isSharedCheck_304_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_after_289_);
lean_dec(v_head_288_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_304_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5___closed__0));
if (v_isShared_292_ == 0)
{
lean_ctor_set_tag(v___x_291_, 8);
lean_ctor_set(v___x_291_, 1, v___x_293_);
lean_ctor_set(v___x_291_, 0, v_msgData_275_);
v___x_295_ = v___x_291_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v_msgData_275_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___x_293_);
v___x_295_ = v_reuseFailAlloc_303_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v_msgData_300_; lean_object* v___x_301_; uint8_t v_tag_302_; 
v___x_296_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___closed__2));
v___x_297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_295_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = l_Lean_MessageData_ofSyntax(v_after_289_);
v___x_299_ = l_Lean_indentD(v___x_298_);
v_msgData_300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_300_, 0, v___x_297_);
lean_ctor_set(v_msgData_300_, 1, v___x_299_);
v___x_301_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3_spec__5(v_msgData_300_, v_macroStack_276_);
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
}
}
else
{
uint8_t v_tag_287_; 
v_tag_287_ = 0;
struct lean_results_1 _res = {v_msgData_275_, v_tag_287_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg___boxed(lean_object* v_msgData_306_, lean_object* v_macroStack_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg(v_msgData_306_, v_macroStack_307_, v___y_308_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v___y_308_);
return v_res_310_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_311_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__0);
v___x_313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
return v___x_313_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_314_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1);
v___x_315_ = lean_unsigned_to_nat(0u);
v___x_316_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
lean_ctor_set(v___x_316_, 2, v___x_315_);
lean_ctor_set(v___x_316_, 3, v___x_315_);
lean_ctor_set(v___x_316_, 4, v___x_314_);
lean_ctor_set(v___x_316_, 5, v___x_314_);
lean_ctor_set(v___x_316_, 6, v___x_314_);
lean_ctor_set(v___x_316_, 7, v___x_314_);
lean_ctor_set(v___x_316_, 8, v___x_314_);
lean_ctor_set(v___x_316_, 9, v___x_314_);
lean_ctor_set(v___x_316_, 10, v___x_314_);
return v___x_316_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_317_ = lean_unsigned_to_nat(32u);
v___x_318_ = lean_mk_empty_array_with_capacity(v___x_317_);
v___x_319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
return v___x_319_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__4(void){
_start:
{
size_t v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_320_ = ((size_t)5ULL);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = lean_unsigned_to_nat(32u);
v___x_323_ = lean_mk_empty_array_with_capacity(v___x_322_);
v___x_324_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__3);
v___x_325_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_325_, 0, v___x_324_);
lean_ctor_set(v___x_325_, 1, v___x_323_);
lean_ctor_set(v___x_325_, 2, v___x_321_);
lean_ctor_set(v___x_325_, 3, v___x_321_);
lean_ctor_set_usize(v___x_325_, 4, v___x_320_);
return v___x_325_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_326_ = lean_box(1);
v___x_327_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__4);
v___x_328_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__1);
v___x_329_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set(v___x_329_, 1, v___x_327_);
lean_ctor_set(v___x_329_, 2, v___x_326_);
return v___x_329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg(lean_object* v_msgData_330_, lean_object* v___y_331_){
_start:
{
lean_object* v___x_333_; lean_object* v_env_334_; uint8_t v___x_335_; lean_object* v_env_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_scopes_339_; lean_object* v___x_340_; lean_object* v_opts_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; uint8_t v_tag_346_; 
v___x_333_ = lean_st_ref_get(v___y_331_);
v_env_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc_ref(v_env_334_);
lean_dec(v___x_333_);
v___x_335_ = 0;
v_env_336_ = l_Lean_Environment_setRecordingDeps(v_env_334_, v___x_335_);
v___x_337_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_338_ = lean_st_ref_get(v___y_331_);
v_scopes_339_ = lean_ctor_get(v___x_338_, 2);
lean_inc(v_scopes_339_);
lean_dec(v___x_338_);
v___x_340_ = l_List_head_x21___redArg(v___x_337_, v_scopes_339_);
lean_dec(v_scopes_339_);
v_opts_341_ = lean_ctor_get(v___x_340_, 1);
lean_inc_ref(v_opts_341_);
lean_dec(v___x_340_);
v___x_342_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__2);
v___x_343_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___closed__5);
v___x_344_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_344_, 0, v_env_336_);
lean_ctor_set(v___x_344_, 1, v___x_342_);
lean_ctor_set(v___x_344_, 2, v___x_343_);
lean_ctor_set(v___x_344_, 3, v_opts_341_);
v___x_345_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
lean_ctor_set(v___x_345_, 1, v_msgData_330_);
v_tag_346_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_346_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg___boxed(lean_object* v_msgData_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v_res_350_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg(v_msgData_347_, v___y_348_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec(v___y_348_);
return v_res_350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg(lean_object* v_msg_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v___y_355_; uint8_t v___y_356_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_352_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
lean_object* v_macroStack_357_; lean_object* v___x_358_; lean_object* v___y_359_; uint8_t v___y_360_; lean_object* v___y_361_; uint8_t v___y_362_; lean_object* v___x_363_; uint8_t v_tag_364_; 
v_macroStack_357_ = lean_ctor_get(v___y_352_, 4);
v___x_358_ = l_Lean_Elab_getBetterRef(v___y_355_, v_macroStack_357_);
lean_dec(v___y_355_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg(v_msg_351_, v___y_353_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
lean_inc(v_macroStack_357_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg(v___y_359_, v_macroStack_357_, v___y_353_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
v___x_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_358_);
lean_ctor_set(v___x_363_, 1, v___y_361_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___x_363_, v_tag_364_};
return _res;
}
else
{
uint8_t v_tag_365_; 
lean_dec_ref(v_msg_351_);
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_355_, v_tag_365_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg___boxed(lean_object* v_msg_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg(v_msg_366_, v___y_367_, v___y_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_370_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1(uint8_t v___x_371_, lean_object* v_as_372_, size_t v_i_373_, size_t v_stop_374_, lean_object* v_b_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v_a_380_; uint8_t v___x_385_; 
v___x_385_ = lean_usize_dec_eq(v_i_373_, v_stop_374_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___y_391_; uint8_t v___x_396_; 
v___x_386_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4));
v___x_387_ = lean_array_uget_borrowed(v_as_372_, v_i_373_);
lean_inc(v___x_387_);
v___x_396_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_386_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; uint8_t v___x_398_; 
v___x_397_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6));
lean_inc(v___x_387_);
v___x_398_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_397_);
if (v___x_398_ == 0)
{
goto v___jp_388_;
}
else
{
lean_object* v___x_399_; lean_object* v_id_400_; lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_399_ = lean_unsigned_to_nat(0u);
v_id_400_ = l_Lean_Syntax_getArg(v___x_387_, v___x_399_);
v___x_401_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_400_);
v___x_402_ = l_Lean_Syntax_isOfKind(v_id_400_, v___x_401_);
if (v___x_402_ == 0)
{
lean_dec(v_id_400_);
goto v___jp_388_;
}
else
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; uint8_t v___x_406_; 
v___x_403_ = lean_unsigned_to_nat(1u);
v___x_404_ = lean_unsigned_to_nat(2u);
v___x_405_ = l_Lean_Syntax_getArg(v___x_387_, v___x_404_);
v___x_406_ = l_Lean_Syntax_matchesNull(v___x_405_, v___x_403_);
if (v___x_406_ == 0)
{
lean_dec(v_id_400_);
goto v___jp_388_;
}
else
{
lean_object* v___x_407_; lean_object* v___y_408_; uint8_t v___y_409_; 
v___x_407_ = l_Lean_TSyntax_getId(v_id_400_);
lean_dec(v_id_400_);
{
struct lean_results_1 _res = l_Lean_Parser_getParserAliasInfo(v___x_407_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
lean_dec(v___x_407_);
if (v___y_409_ == 0)
{
lean_object* v_stackSz_x3f_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v_stackSz_x3f_410_ = lean_ctor_get(v___y_408_, 1);
lean_inc(v_stackSz_x3f_410_);
lean_dec(v___y_408_);
v___x_411_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__7));
v___x_412_ = l_instBEqOption_beq___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__0(v_stackSz_x3f_410_, v___x_411_);
lean_dec(v_stackSz_x3f_410_);
if (v___x_412_ == 0)
{
goto v___jp_388_;
}
else
{
v_a_380_ = v_b_375_;
goto v___jp_379_;
}
}
else
{
lean_object* v_ref_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v_tag_418_; 
lean_dec_ref(v_b_375_);
v_ref_413_ = lean_ctor_get(v___y_376_, 7);
v___x_414_ = lean_io_error_to_string(v___y_408_);
v___x_415_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
v___x_416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
lean_inc(v_ref_413_);
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v_ref_413_);
lean_ctor_set(v___x_417_, 1, v___x_416_);
v_tag_418_ = 1;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_419_; lean_object* v_id_420_; lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_419_ = lean_unsigned_to_nat(0u);
v_id_420_ = l_Lean_Syntax_getArg(v___x_387_, v___x_419_);
v___x_421_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_420_);
v___x_422_ = l_Lean_Syntax_isOfKind(v_id_420_, v___x_421_);
if (v___x_422_ == 0)
{
lean_dec(v_id_420_);
goto v___jp_388_;
}
else
{
lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = l_Lean_Syntax_getArg(v___x_387_, v___x_423_);
v___x_425_ = l_Lean_Syntax_isNone(v___x_424_);
if (v___x_425_ == 0)
{
uint8_t v___x_426_; 
lean_inc(v___x_424_);
v___x_426_ = l_Lean_Syntax_matchesNull(v___x_424_, v___x_423_);
if (v___x_426_ == 0)
{
lean_dec(v___x_424_);
lean_dec(v_id_420_);
goto v___jp_388_;
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_427_ = l_Lean_Syntax_getArg(v___x_424_, v___x_419_);
lean_dec(v___x_424_);
v___x_428_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9));
v___x_429_ = l_Lean_Syntax_isOfKind(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_dec(v_id_420_);
goto v___jp_388_;
}
else
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_420_, v___x_419_, v___x_396_, v___x_371_, v___x_430_, v___y_376_, v___y_377_);
v___x_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_431_, 0, _res.v0);
}
lean_dec(v_id_420_);
v___y_391_ = v___x_431_;
goto v___jp_390_;
}
}
}
else
{
lean_object* v___x_432_; lean_object* v___x_433_; 
lean_dec(v___x_424_);
v___x_432_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___lam__0(v_id_420_, v___x_419_, v___x_396_, v___x_371_, v___x_432_, v___y_376_, v___y_377_);
v___x_433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_433_, 0, _res.v0);
}
lean_dec(v_id_420_);
v___y_391_ = v___x_433_;
goto v___jp_390_;
}
}
}
v___jp_388_:
{
lean_object* v___x_389_; 
lean_inc(v___x_387_);
v___x_389_ = lean_array_push(v_b_375_, v___x_387_);
v_a_380_ = v___x_389_;
goto v___jp_379_;
}
v___jp_390_:
{
if (lean_ptr_tag(v___y_391_) == 0)
{
lean_object* v_a_392_; uint8_t v___x_393_; 
v_a_392_ = lean_ctor_get(v___y_391_, 0);
lean_inc(v_a_392_);
lean_dec_ref_known(v___y_391_, 1);
v___x_393_ = lean_unbox(v_a_392_);
lean_dec(v_a_392_);
if (v___x_393_ == 0)
{
v_a_380_ = v_b_375_;
goto v___jp_379_;
}
else
{
goto v___jp_388_;
}
}
else
{
lean_object* v_a_394_; uint8_t v_tag_395_; 
lean_dec_ref(v_b_375_);
v_a_394_ = lean_ctor_get(v___y_391_, 0);
lean_inc(v_a_394_);
lean_dec_ref_known(v___y_391_, 1);
v_tag_395_ = 1;
struct lean_results_1 _res = {v_a_394_, v_tag_395_};
return _res;
}
}
}
else
{
uint8_t v_tag_434_; 
v_tag_434_ = 0;
struct lean_results_1 _res = {v_b_375_, v_tag_434_};
return _res;
}
v___jp_379_:
{
size_t v___x_381_; size_t v___x_382_; 
v___x_381_ = ((size_t)1ULL);
v___x_382_ = lean_usize_add(v_i_373_, v___x_381_);
v_i_373_ = v___x_382_;
v_b_375_ = v_a_380_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1___boxed(lean_object* v___x_435_, lean_object* v_as_436_, lean_object* v_i_437_, lean_object* v_stop_438_, lean_object* v_b_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
uint8_t v___x_12500__boxed_443_; size_t v_i_boxed_444_; size_t v_stop_boxed_445_; lean_object* v_res_446_; 
v___x_12500__boxed_443_ = lean_unbox(v___x_435_);
v_i_boxed_444_ = lean_unbox_usize(v_i_437_);
lean_dec(v_i_437_);
v_stop_boxed_445_ = lean_unbox_usize(v_stop_438_);
lean_dec(v_stop_438_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1(v___x_12500__boxed_443_, v_as_436_, v_i_boxed_444_, v_stop_boxed_445_, v_b_439_, v___y_440_, v___y_441_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
lean_dec_ref(v_as_436_);
return v_res_446_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_box(0);
v___x_460_ = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0(v___x_459_);
return v___x_460_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__9(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_463_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__8));
v___x_464_ = l_Lean_stringToMessageData(v___x_463_);
return v___x_464_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__11(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__10));
v___x_467_ = l_Lean_stringToMessageData(v___x_466_);
return v___x_467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; uint8_t v___x_477_; 
v___x_473_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__0));
v___x_474_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__1));
v___x_475_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4));
lean_inc(v_a_468_);
v___x_476_ = l_Lean_Syntax_isOfKind(v_a_468_, v___x_475_);
v___x_477_ = 1;
if (v___x_476_ == 0)
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1));
lean_inc(v_a_468_);
v___x_485_ = l_Lean_Syntax_isOfKind(v_a_468_, v___x_484_);
if (v___x_485_ == 0)
{
lean_dec(v_a_468_);
goto v___jp_478_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v_a_491_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_486_ = lean_unsigned_to_nat(1u);
v___x_487_ = l_Lean_Syntax_getArg(v_a_468_, v___x_486_);
lean_dec(v_a_468_);
v___x_488_ = l_Lean_Syntax_getArgs(v___x_487_);
lean_dec(v___x_487_);
v___x_489_ = lean_unsigned_to_nat(0u);
v___x_497_ = lean_array_get_size(v___x_488_);
v___x_498_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2));
v___x_499_ = lean_nat_dec_lt(v___x_489_, v___x_497_);
if (v___x_499_ == 0)
{
lean_dec_ref(v___x_488_);
v_a_491_ = v___x_498_;
goto v___jp_490_;
}
else
{
size_t v___x_500_; size_t v___x_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v___x_500_ = ((size_t)0ULL);
v___x_501_ = lean_usize_of_nat(v___x_497_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__1(v___x_476_, v___x_488_, v___x_500_, v___x_501_, v___x_498_, v_a_470_, v_a_471_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
lean_dec_ref(v___x_488_);
if (v___y_503_ == 0)
{
v_a_491_ = v___y_502_;
goto v___jp_490_;
}
else
{
uint8_t v_tag_504_; 
lean_dec(v_a_469_);
v_tag_504_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_504_};
return _res;
}
}
v___jp_490_:
{
lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_492_ = lean_array_get_size(v_a_491_);
v___x_493_ = lean_nat_dec_eq(v___x_492_, v___x_486_);
if (v___x_493_ == 0)
{
lean_dec_ref(v_a_491_);
goto v___jp_478_;
}
else
{
lean_object* v___x_494_; 
v___x_494_ = lean_array_fget(v_a_491_, v___x_489_);
lean_dec_ref(v_a_491_);
v_a_468_ = v___x_494_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_505_; lean_object* v___y_517_; lean_object* v___y_523_; lean_object* v_id_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_505_ = lean_unsigned_to_nat(0u);
v_id_533_ = l_Lean_Syntax_getArg(v_a_468_, v___x_505_);
v___x_534_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__0));
v___x_535_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v_id_533_);
v___x_536_ = l_Lean_Syntax_isOfKind(v_id_533_, v___x_535_);
if (v___x_536_ == 0)
{
lean_object* v___x_537_; uint8_t v___x_538_; 
lean_dec(v_id_533_);
v___x_537_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1));
lean_inc(v_a_468_);
v___x_538_ = l_Lean_Syntax_isOfKind(v_a_468_, v___x_537_);
if (v___x_538_ == 0)
{
lean_dec(v_a_468_);
goto v___jp_528_;
}
else
{
lean_object* v___x_539_; lean_object* v_a_541_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_539_ = lean_unsigned_to_nat(1u);
v___x_547_ = l_Lean_Syntax_getArg(v_a_468_, v___x_539_);
lean_dec(v_a_468_);
v___x_548_ = l_Lean_Syntax_getArgs(v___x_547_);
lean_dec(v___x_547_);
v___x_549_ = lean_array_get_size(v___x_548_);
v___x_550_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2));
v___x_551_ = lean_nat_dec_lt(v___x_505_, v___x_549_);
if (v___x_551_ == 0)
{
lean_dec_ref(v___x_548_);
v_a_541_ = v___x_550_;
goto v___jp_540_;
}
else
{
size_t v___x_552_; size_t v___x_553_; lean_object* v___y_554_; uint8_t v___y_555_; 
v___x_552_ = ((size_t)0ULL);
v___x_553_ = lean_usize_of_nat(v___x_549_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3(v___x_536_, v___x_548_, v___x_552_, v___x_553_, v___x_550_, v_a_470_, v_a_471_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
lean_dec_ref(v___x_548_);
if (v___y_555_ == 0)
{
v_a_541_ = v___y_554_;
goto v___jp_540_;
}
else
{
uint8_t v_tag_556_; 
lean_dec(v_a_469_);
v_tag_556_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_556_};
return _res;
}
}
v___jp_540_:
{
lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_542_ = lean_array_get_size(v_a_541_);
v___x_543_ = lean_nat_dec_eq(v___x_542_, v___x_539_);
if (v___x_543_ == 0)
{
lean_dec_ref(v_a_541_);
goto v___jp_528_;
}
else
{
lean_object* v___x_544_; 
v___x_544_ = lean_array_fget(v_a_541_, v___x_505_);
lean_dec_ref(v_a_541_);
v_a_468_ = v___x_544_;
goto _start;
}
}
}
}
else
{
lean_object* v___y_558_; lean_object* v___y_559_; lean_object* v___x_626_; lean_object* v_a_628_; lean_object* v_a_635_; lean_object* v___x_641_; uint8_t v___x_642_; 
v___x_626_ = lean_unsigned_to_nat(1u);
v___x_641_ = l_Lean_Syntax_getArg(v_a_468_, v___x_626_);
v___x_642_ = l_Lean_Syntax_isNone(v___x_641_);
if (v___x_642_ == 0)
{
uint8_t v___x_643_; 
lean_inc(v___x_641_);
v___x_643_ = l_Lean_Syntax_matchesNull(v___x_641_, v___x_626_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; uint8_t v___x_645_; 
lean_dec(v_id_533_);
v___x_644_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1));
v___x_645_ = l_Lean_Syntax_isOfKind(v_a_468_, v___x_644_);
if (v___x_645_ == 0)
{
lean_dec(v___x_641_);
goto v___jp_511_;
}
else
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_646_ = l_Lean_Syntax_getArgs(v___x_641_);
lean_dec(v___x_641_);
v___x_647_ = lean_array_get_size(v___x_646_);
v___x_648_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2));
v___x_649_ = lean_nat_dec_lt(v___x_505_, v___x_647_);
if (v___x_649_ == 0)
{
lean_dec_ref(v___x_646_);
v_a_635_ = v___x_648_;
goto v___jp_634_;
}
else
{
size_t v___x_650_; size_t v___x_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v___x_650_ = ((size_t)0ULL);
v___x_651_ = lean_usize_of_nat(v___x_647_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__3(v___x_643_, v___x_646_, v___x_650_, v___x_651_, v___x_648_, v_a_470_, v_a_471_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
lean_dec_ref(v___x_646_);
if (v___y_653_ == 0)
{
v_a_635_ = v___y_652_;
goto v___jp_634_;
}
else
{
uint8_t v_tag_654_; 
lean_dec(v_a_469_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_654_};
return _res;
}
}
}
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_655_ = l_Lean_Syntax_getArg(v___x_641_, v___x_505_);
v___x_656_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__9));
v___x_657_ = l_Lean_Syntax_isOfKind(v___x_655_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; uint8_t v___x_659_; 
lean_dec(v_id_533_);
v___x_658_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__1));
v___x_659_ = l_Lean_Syntax_isOfKind(v_a_468_, v___x_658_);
if (v___x_659_ == 0)
{
lean_dec(v___x_641_);
goto v___jp_506_;
}
else
{
lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_660_ = l_Lean_Syntax_getArgs(v___x_641_);
lean_dec(v___x_641_);
v___x_661_ = lean_array_get_size(v___x_660_);
v___x_662_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__2));
v___x_663_ = lean_nat_dec_lt(v___x_505_, v___x_661_);
if (v___x_663_ == 0)
{
lean_dec_ref(v___x_660_);
v_a_628_ = v___x_662_;
goto v___jp_627_;
}
else
{
size_t v___x_664_; size_t v___x_665_; lean_object* v___y_666_; uint8_t v___y_667_; 
v___x_664_ = ((size_t)0ULL);
v___x_665_ = lean_usize_of_nat(v___x_661_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4(v___x_657_, v___x_660_, v___x_664_, v___x_665_, v___x_662_, v_a_470_, v_a_471_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
lean_dec_ref(v___x_660_);
if (v___y_667_ == 0)
{
v_a_628_ = v___y_666_;
goto v___jp_627_;
}
else
{
uint8_t v_tag_668_; 
lean_dec(v_a_469_);
v_tag_668_ = 1;
struct lean_results_1 _res = {v___y_666_, v_tag_668_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_641_);
lean_dec(v_a_468_);
v___y_558_ = v_a_470_;
v___y_559_ = v_a_471_;
goto v___jp_557_;
}
}
}
else
{
lean_dec(v___x_641_);
lean_dec(v_a_468_);
v___y_558_ = v_a_470_;
v___y_559_ = v_a_471_;
goto v___jp_557_;
}
v___jp_557_:
{
lean_object* v___x_560_; lean_object* v___y_561_; uint8_t v___y_562_; 
lean_inc(v_id_533_);
v___x_560_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabParserName_x3f___boxed), 8, 1);
lean_closure_set(v___x_560_, 0, v_id_533_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___x_560_, v___y_558_, v___y_559_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
if (lean_obj_tag(v___y_561_) == 1)
{
lean_object* v_val_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_617_; 
v_val_563_ = lean_ctor_get(v___y_561_, 0);
v_isSharedCheck_617_ = !lean_is_exclusive(v___y_561_);
if (v_isSharedCheck_617_ == 0)
{
v___x_565_ = v___y_561_;
v_isShared_566_ = v_isSharedCheck_617_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_val_563_);
lean_dec(v___y_561_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_617_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
switch(lean_obj_tag(v_val_563_))
{
case 0:
{
lean_object* v_cat_567_; lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v_tag_570_; 
lean_del_object(v___x_565_);
lean_dec(v_id_533_);
v_cat_567_ = lean_ctor_get(v_val_563_, 0);
lean_inc(v_cat_567_);
lean_dec_ref_known(v_val_563_, 1);
v___x_568_ = lean_box(0);
v___x_569_ = l_Lean_Syntax_mkAntiquotNode(v_cat_567_, v_a_469_, v___x_505_, v___x_568_, v___x_477_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
case 1:
{
lean_object* v_decl_571_; 
lean_del_object(v___x_565_);
lean_dec(v_id_533_);
v_decl_571_ = lean_ctor_get(v_val_563_, 0);
lean_inc(v_decl_571_);
lean_dec_ref_known(v_val_563_, 1);
if (lean_obj_tag(v_decl_571_) == 1)
{
lean_object* v_pre_572_; 
v_pre_572_ = lean_ctor_get(v_decl_571_, 0);
if (lean_obj_tag(v_pre_572_) == 1)
{
lean_object* v_pre_573_; 
v_pre_573_ = lean_ctor_get(v_pre_572_, 0);
if (lean_obj_tag(v_pre_573_) == 1)
{
lean_object* v_pre_574_; 
v_pre_574_ = lean_ctor_get(v_pre_573_, 0);
switch(lean_obj_tag(v_pre_574_))
{
case 0:
{
lean_object* v_str_575_; lean_object* v_str_576_; lean_object* v_str_577_; uint8_t v___x_578_; 
v_str_575_ = lean_ctor_get(v_decl_571_, 1);
v_str_576_ = lean_ctor_get(v_pre_572_, 1);
v_str_577_ = lean_ctor_get(v_pre_573_, 1);
v___x_578_ = lean_string_dec_eq(v_str_577_, v___x_473_);
if (v___x_578_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
uint8_t v___x_579_; 
v___x_579_ = lean_string_dec_eq(v_str_576_, v___x_474_);
if (v___x_579_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
uint8_t v___x_580_; 
v___x_580_ = lean_string_dec_eq(v_str_575_, v___x_534_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; uint8_t v___x_582_; 
v___x_581_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__3));
v___x_582_ = lean_string_dec_eq(v_str_575_, v___x_581_);
if (v___x_582_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
lean_object* v___x_583_; 
lean_dec_ref_known(v_decl_571_, 2);
v___x_583_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5));
v___y_523_ = v___x_583_;
goto v___jp_522_;
}
}
else
{
lean_object* v___x_584_; 
lean_dec_ref_known(v_decl_571_, 2);
v___x_584_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6);
v___y_523_ = v___x_584_;
goto v___jp_522_;
}
}
}
}
case 1:
{
lean_object* v_pre_585_; 
v_pre_585_ = lean_ctor_get(v_pre_574_, 0);
if (lean_obj_tag(v_pre_585_) == 0)
{
lean_object* v_str_586_; lean_object* v_str_587_; lean_object* v_str_588_; lean_object* v_str_589_; uint8_t v___x_590_; 
v_str_586_ = lean_ctor_get(v_decl_571_, 1);
v_str_587_ = lean_ctor_get(v_pre_572_, 1);
v_str_588_ = lean_ctor_get(v_pre_573_, 1);
v_str_589_ = lean_ctor_get(v_pre_574_, 1);
v___x_590_ = lean_string_dec_eq(v_str_589_, v___x_473_);
if (v___x_590_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
uint8_t v___x_591_; 
v___x_591_ = lean_string_dec_eq(v_str_588_, v___x_474_);
if (v___x_591_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_592_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__7));
v___x_593_ = lean_string_dec_eq(v_str_587_, v___x_592_);
if (v___x_593_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
uint8_t v___x_594_; 
v___x_594_ = lean_string_dec_eq(v_str_586_, v___x_534_);
if (v___x_594_ == 0)
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
else
{
lean_object* v___x_595_; 
lean_dec_ref_known(v_decl_571_, 2);
v___x_595_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__6);
v___y_523_ = v___x_595_;
goto v___jp_522_;
}
}
}
}
}
else
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
}
default: 
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
}
}
else
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
}
else
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
}
else
{
v___y_523_ = v_decl_571_;
goto v___jp_522_;
}
}
case 2:
{
lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_615_; 
v_isSharedCheck_615_ = !lean_is_exclusive(v_val_563_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; 
v_unused_616_ = lean_ctor_get(v_val_563_, 0);
lean_dec(v_unused_616_);
v___x_597_ = v_val_563_;
v_isShared_598_ = v_isSharedCheck_615_;
goto v_resetjp_596_;
}
else
{
lean_dec(v_val_563_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_615_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___y_601_; uint8_t v___y_602_; 
v___x_599_ = l_Lean_TSyntax_getId(v_id_533_);
lean_dec(v_id_533_);
v___x_600_ = l_Lean_Name_eraseMacroScopes(v___x_599_);
lean_dec(v___x_599_);
{
struct lean_results_1 _res = l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(v___x_600_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
lean_dec(v___x_600_);
if (v___y_602_ == 0)
{
lean_del_object(v___x_597_);
lean_del_object(v___x_565_);
if (!lean_is_scalar(v___y_601_))
{
lean_object* v_val_604_; 
v_val_604_ = lean_ctor_get(v___y_601_, 0);
lean_inc(v_val_604_);
lean_dec_ref_known(v___y_601_, 1);
v___y_517_ = v_val_604_;
goto v___jp_516_;
}
else
{
lean_object* v___x_603_; 
v___x_603_ = lean_box(0);
v___y_517_ = v___x_603_;
goto v___jp_516_;
}
}
else
{
lean_object* v_ref_605_; lean_object* v___x_606_; lean_object* v___x_608_; 
lean_dec(v_a_469_);
v_ref_605_ = lean_ctor_get(v___y_558_, 7);
v___x_606_ = lean_io_error_to_string(v___y_601_);
if (v_isShared_598_ == 0)
{
lean_ctor_set_tag(v___x_597_, 3);
lean_ctor_set(v___x_597_, 0, v___x_606_);
v___x_608_ = v___x_597_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_606_);
v___x_608_ = v_reuseFailAlloc_614_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___x_610_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set_tag(v___x_565_, 0);
lean_ctor_set(v___x_565_, 0, v___x_608_);
v___x_610_ = v___x_565_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_608_);
v___x_610_ = v_reuseFailAlloc_613_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
lean_object* v___x_611_; uint8_t v_tag_612_; 
lean_inc(v_ref_605_);
v___x_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_611_, 0, v_ref_605_);
lean_ctor_set(v___x_611_, 1, v___x_610_);
v_tag_612_ = 1;
struct lean_results_1 _res = {v___x_611_, v_tag_612_};
return _res;
}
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
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
lean_dec(v___y_561_);
lean_dec(v_a_469_);
v___x_618_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__9, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__9_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__9);
v___x_619_ = l_Lean_MessageData_ofSyntax(v_id_533_);
v___x_620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_618_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v___x_621_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__11, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__11_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__11);
v___x_622_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_620_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
return l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg(v___x_622_, v___y_558_, v___y_559_);
}
}
else
{
uint8_t v_tag_625_; 
lean_dec(v_id_533_);
lean_dec(v_a_469_);
v_tag_625_ = 1;
struct lean_results_1 _res = {v___y_561_, v_tag_625_};
return _res;
}
}
v___jp_627_:
{
lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_629_ = lean_array_get_size(v_a_628_);
v___x_630_ = lean_nat_dec_eq(v___x_629_, v___x_626_);
if (v___x_630_ == 0)
{
lean_dec_ref(v_a_628_);
goto v___jp_506_;
}
else
{
lean_object* v___x_631_; 
v___x_631_ = lean_array_fget(v_a_628_, v___x_505_);
lean_dec_ref(v_a_628_);
v_a_468_ = v___x_631_;
goto _start;
}
}
v___jp_634_:
{
lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_636_ = lean_array_get_size(v_a_635_);
v___x_637_ = lean_nat_dec_eq(v___x_636_, v___x_626_);
if (v___x_637_ == 0)
{
lean_dec_ref(v_a_635_);
goto v___jp_511_;
}
else
{
lean_object* v___x_638_; 
v___x_638_ = lean_array_fget(v_a_635_, v___x_505_);
lean_dec_ref(v_a_635_);
v_a_468_ = v___x_638_;
goto _start;
}
}
}
v___jp_506_:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v_tag_510_; 
v___x_507_ = lean_box(0);
v___x_508_ = lean_box(0);
v___x_509_ = l_Lean_Syntax_mkAntiquotNode(v___x_507_, v_a_469_, v___x_505_, v___x_508_, v___x_477_);
v_tag_510_ = 0;
struct lean_results_1 _res = {v___x_509_, v_tag_510_};
return _res;
}
v___jp_511_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v_tag_515_; 
v___x_512_ = lean_box(0);
v___x_513_ = lean_box(0);
v___x_514_ = l_Lean_Syntax_mkAntiquotNode(v___x_512_, v_a_469_, v___x_505_, v___x_513_, v___x_477_);
v_tag_515_ = 0;
struct lean_results_1 _res = {v___x_514_, v_tag_515_};
return _res;
}
v___jp_516_:
{
lean_object* v___x_518_; uint8_t v___x_519_; lean_object* v___x_520_; uint8_t v_tag_521_; 
v___x_518_ = lean_box(0);
v___x_519_ = 0;
v___x_520_ = l_Lean_Syntax_mkAntiquotNode(v___y_517_, v_a_469_, v___x_505_, v___x_518_, v___x_519_);
v_tag_521_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_521_};
return _res;
}
v___jp_522_:
{
lean_object* v___x_524_; uint8_t v___x_525_; lean_object* v___x_526_; uint8_t v_tag_527_; 
v___x_524_ = lean_box(0);
v___x_525_ = 0;
v___x_526_ = l_Lean_Syntax_mkAntiquotNode(v___y_523_, v_a_469_, v___x_505_, v___x_524_, v___x_525_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
v___jp_528_:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v_tag_532_; 
v___x_529_ = lean_box(0);
v___x_530_ = lean_box(0);
v___x_531_ = l_Lean_Syntax_mkAntiquotNode(v___x_529_, v_a_469_, v___x_505_, v___x_530_, v___x_477_);
v_tag_532_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_532_};
return _res;
}
}
v___jp_478_:
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v_tag_483_; 
v___x_479_ = lean_box(0);
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = lean_box(0);
v___x_482_ = l_Lean_Syntax_mkAntiquotNode(v___x_479_, v_a_469_, v___x_480_, v___x_481_, v___x_477_);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_483_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___boxed(lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_a_669_, v_a_670_, v_a_671_, v_a_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec(v_a_672_);
lean_dec_ref(v_a_671_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2(lean_object* v_msgData_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg(v_msgData_675_, v___y_677_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___boxed(lean_object* v_msgData_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
lean_object* v_res_685_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2(v_msgData_681_, v___y_682_, v___y_683_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2(lean_object* v_00_u03b1_686_, lean_object* v_msg_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg(v_msg_687_, v___y_688_, v___y_689_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___boxed(lean_object* v_00_u03b1_693_, lean_object* v_msg_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
lean_object* v_res_698_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2(v_00_u03b1_693_, v_msg_694_, v___y_695_, v___y_696_);
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
return v_res_698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3(lean_object* v_msgData_699_, lean_object* v_macroStack_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___redArg(v_msgData_699_, v_macroStack_700_, v___y_702_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3___boxed(lean_object* v_msgData_706_, lean_object* v_macroStack_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
lean_object* v_res_711_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__3(v_msgData_706_, v_macroStack_707_, v___y_708_, v___y_709_);
v_res_711_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_711_, 0, _res.v0);
}
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
return v_res_711_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(lean_object* v_kind_715_, lean_object* v_stx_716_, lean_object* v_id_717_, lean_object* v_suffix_718_, lean_object* v_a_719_, lean_object* v_a_720_){
_start:
{
lean_object* v___y_722_; uint8_t v___y_723_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_716_, v_id_717_, v_a_719_, v_a_720_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v_tag_731_; 
v___x_724_ = l_Lean_Syntax_mkAntiquotSuffixSpliceNode(v_kind_715_, v___y_722_, v_suffix_718_);
v___x_725_ = lean_unsigned_to_nat(1u);
v___x_726_ = lean_mk_empty_array_with_capacity(v___x_725_);
v___x_727_ = lean_array_push(v___x_726_, v___x_724_);
v___x_728_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
v___x_729_ = lean_box(2);
v___x_730_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v___x_728_);
lean_ctor_set(v___x_730_, 2, v___x_727_);
v_tag_731_ = 0;
struct lean_results_1 _res = {v___x_730_, v_tag_731_};
return _res;
}
else
{
lean_dec_ref(v_suffix_718_);
lean_dec(v_kind_715_);
struct lean_results_1 _res = {v___y_722_, v___y_723_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___boxed(lean_object* v_kind_732_, lean_object* v_stx_733_, lean_object* v_id_734_, lean_object* v_suffix_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v_res_739_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(v_kind_732_, v_stx_733_, v_id_734_, v_suffix_735_, v_a_736_, v_a_737_);
v_res_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_739_, 0, _res.v0);
}
lean_dec(v_a_737_);
lean_dec_ref(v_a_736_);
return v_res_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(lean_object* v___y_740_){
_start:
{
lean_object* v___x_742_; lean_object* v_env_743_; lean_object* v___x_744_; lean_object* v_mainModule_745_; uint8_t v_tag_746_; 
v___x_742_ = lean_st_ref_get(v___y_740_);
v_env_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc_ref(v_env_743_);
lean_dec(v___x_742_);
v___x_744_ = l_Lean_Environment_header(v_env_743_);
lean_dec_ref(v_env_743_);
v_mainModule_745_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_mainModule_745_);
lean_dec_ref(v___x_744_);
v_tag_746_ = 0;
struct lean_results_1 _res = {v_mainModule_745_, v_tag_746_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg___boxed(lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v___y_747_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v___y_747_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0(lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
return l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v___y_751_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___boxed(lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
lean_object* v_res_758_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0(v___y_755_, v___y_756_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1(lean_object* v_msg_760_){
_start:
{
lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_761_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1___closed__0));
v___x_762_ = lean_panic_fn_borrowed(v___x_761_, v_msg_760_);
return v___x_762_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_768_ = l_Lean_maxRecDepthErrorMessage;
v___x_769_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_769_, 0, v___x_768_);
return v___x_769_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__3);
v___x_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
return v___x_771_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_772_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__4);
v___x_773_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__2));
v___x_774_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v___x_772_);
return v___x_774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg(lean_object* v_ref_775_){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; uint8_t v_tag_779_; 
v___x_777_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___closed__5);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v_ref_775_);
lean_ctor_set(v___x_778_, 1, v___x_777_);
v_tag_779_ = 1;
struct lean_results_1 _res = {v___x_778_, v_tag_779_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg___boxed(lean_object* v_ref_780_, lean_object* v___y_781_){
_start:
{
lean_object* v_res_782_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg(v_ref_780_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
return v_res_782_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg(lean_object* v_keys_783_, lean_object* v_k_784_, uint8_t v_miss_785_, size_t v_i_786_){
_start:
{
size_t v___x_787_; uint8_t v___x_788_; 
v___x_787_ = lean_array_size(v_keys_783_);
v___x_788_ = lean_usize_dec_lt(v_i_786_, v___x_787_);
if (v___x_788_ == 0)
{
return v_miss_785_;
}
else
{
lean_object* v_key_789_; uint8_t v___x_790_; 
v_key_789_ = lean_array_uget_borrowed(v_keys_783_, v_i_786_);
v___x_790_ = l_Lean_instBEqExtraModUse_beq(v_k_784_, v_key_789_);
if (v___x_790_ == 0)
{
size_t v___x_791_; size_t v___x_792_; 
v___x_791_ = ((size_t)1ULL);
v___x_792_ = lean_usize_add(v_i_786_, v___x_791_);
v_i_786_ = v___x_792_;
goto _start;
}
else
{
return v___x_790_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg___boxed(lean_object* v_keys_794_, lean_object* v_k_795_, lean_object* v_miss_796_, lean_object* v_i_797_){
_start:
{
uint8_t v_miss_boxed_798_; size_t v_i_boxed_799_; uint8_t v_res_800_; lean_object* v_r_801_; 
v_miss_boxed_798_ = lean_unbox(v_miss_796_);
v_i_boxed_799_ = lean_unbox_usize(v_i_797_);
lean_dec(v_i_797_);
v_res_800_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg(v_keys_794_, v_k_795_, v_miss_boxed_798_, v_i_boxed_799_);
lean_dec_ref(v_k_795_);
lean_dec_ref(v_keys_794_);
v_r_801_ = lean_box(v_res_800_);
return v_r_801_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg(lean_object* v_x_802_, size_t v_x_803_, lean_object* v_x_804_){
_start:
{
if (lean_ptr_tag(v_x_802_) == 0)
{
lean_object* v_es_805_; lean_object* v___x_806_; size_t v___x_807_; size_t v___x_808_; lean_object* v_j_809_; lean_object* v___x_810_; 
v_es_805_ = lean_ctor_get(v_x_802_, 0);
v___x_806_ = lean_box(2);
v___x_807_ = ((size_t)31ULL);
v___x_808_ = lean_usize_land(v_x_803_, v___x_807_);
v_j_809_ = lean_usize_to_nat(v___x_808_);
v___x_810_ = lean_array_get_borrowed(v___x_806_, v_es_805_, v_j_809_);
lean_dec(v_j_809_);
switch(lean_obj_tag(v___x_810_))
{
case 0:
{
lean_object* v_key_811_; uint8_t v___x_812_; 
v_key_811_ = lean_ctor_get(v___x_810_, 0);
v___x_812_ = l_Lean_instBEqExtraModUse_beq(v_x_804_, v_key_811_);
return v___x_812_;
}
case 1:
{
lean_object* v_node_813_; size_t v___x_814_; size_t v___x_815_; 
v_node_813_ = lean_ctor_get(v___x_810_, 0);
v___x_814_ = ((size_t)5ULL);
v___x_815_ = lean_usize_shift_right(v_x_803_, v___x_814_);
v_x_802_ = v_node_813_;
v_x_803_ = v___x_815_;
goto _start;
}
case 2:
{
uint8_t v___x_817_; 
v___x_817_ = 0;
return v___x_817_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_818_; uint8_t v___x_819_; size_t v_i_820_; uint8_t v___x_821_; 
v_ks_818_ = lean_ctor_get(v_x_802_, 0);
v___x_819_ = 0;
v_i_820_ = ((size_t)0ULL);
v___x_821_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg(v_ks_818_, v_x_804_, v___x_819_, v_i_820_);
return v___x_821_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg___boxed(lean_object* v_x_822_, lean_object* v_x_823_, lean_object* v_x_824_){
_start:
{
size_t v_x_36223__boxed_825_; uint8_t v_res_826_; lean_object* v_r_827_; 
v_x_36223__boxed_825_ = lean_unbox_usize(v_x_823_);
lean_dec(v_x_823_);
v_res_826_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg(v_x_822_, v_x_36223__boxed_825_, v_x_824_);
lean_dec_ref(v_x_824_);
lean_dec_ref(v_x_822_);
v_r_827_ = lean_box(v_res_826_);
return v_r_827_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg(lean_object* v_x_828_, lean_object* v_x_829_){
_start:
{
uint64_t v___x_830_; size_t v___x_831_; uint8_t v___x_832_; 
v___x_830_ = l_Lean_instHashableExtraModUse_hash(v_x_829_);
v___x_831_ = lean_uint64_to_usize(v___x_830_);
v___x_832_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg(v_x_828_, v___x_831_, v_x_829_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg___boxed(lean_object* v_x_833_, lean_object* v_x_834_){
_start:
{
uint8_t v_res_835_; lean_object* v_r_836_; 
v_res_835_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg(v_x_833_, v_x_834_);
lean_dec_ref(v_x_834_);
lean_dec_ref(v_x_833_);
v_r_836_ = lean_box(v_res_835_);
return v_r_836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2(lean_object* v_cls_839_, lean_object* v_msg_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
lean_object* v___y_844_; uint8_t v___y_845_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_841_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
lean_object* v___y_846_; uint8_t v___y_847_; lean_object* v___x_848_; lean_object* v_traceState_849_; lean_object* v_env_850_; lean_object* v_messages_851_; lean_object* v_scopes_852_; lean_object* v_usedQuotCtxts_853_; lean_object* v_nextMacroScope_854_; lean_object* v_maxRecDepth_855_; lean_object* v_ngen_856_; lean_object* v_auxDeclNGen_857_; lean_object* v_infoState_858_; lean_object* v_snapshotTasks_859_; lean_object* v_prevLinterStates_860_; lean_object* v_codeQualityEntryTasks_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_889_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2_spec__2___redArg(v_msg_840_, v___y_842_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
v___x_848_ = lean_st_ref_take(v___y_842_);
v_traceState_849_ = lean_ctor_get(v___x_848_, 9);
v_env_850_ = lean_ctor_get(v___x_848_, 0);
v_messages_851_ = lean_ctor_get(v___x_848_, 1);
v_scopes_852_ = lean_ctor_get(v___x_848_, 2);
v_usedQuotCtxts_853_ = lean_ctor_get(v___x_848_, 3);
v_nextMacroScope_854_ = lean_ctor_get(v___x_848_, 4);
v_maxRecDepth_855_ = lean_ctor_get(v___x_848_, 5);
v_ngen_856_ = lean_ctor_get(v___x_848_, 6);
v_auxDeclNGen_857_ = lean_ctor_get(v___x_848_, 7);
v_infoState_858_ = lean_ctor_get(v___x_848_, 8);
v_snapshotTasks_859_ = lean_ctor_get(v___x_848_, 10);
v_prevLinterStates_860_ = lean_ctor_get(v___x_848_, 11);
v_codeQualityEntryTasks_861_ = lean_ctor_get(v___x_848_, 12);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_889_ == 0)
{
v___x_863_ = v___x_848_;
v_isShared_864_ = v_isSharedCheck_889_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_codeQualityEntryTasks_861_);
lean_inc(v_prevLinterStates_860_);
lean_inc(v_snapshotTasks_859_);
lean_inc(v_traceState_849_);
lean_inc(v_infoState_858_);
lean_inc(v_auxDeclNGen_857_);
lean_inc(v_ngen_856_);
lean_inc(v_maxRecDepth_855_);
lean_inc(v_nextMacroScope_854_);
lean_inc(v_usedQuotCtxts_853_);
lean_inc(v_scopes_852_);
lean_inc(v_messages_851_);
lean_inc(v_env_850_);
lean_dec(v___x_848_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_889_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
uint64_t v_tid_865_; lean_object* v_traces_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_888_; 
v_tid_865_ = lean_ctor_get_uint64(v_traceState_849_, sizeof(void*)*1);
v_traces_866_ = lean_ctor_get(v_traceState_849_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v_traceState_849_);
if (v_isSharedCheck_888_ == 0)
{
v___x_868_ = v_traceState_849_;
v_isShared_869_ = v_isSharedCheck_888_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_traces_866_);
lean_dec(v_traceState_849_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_888_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_870_; lean_object* v___x_871_; double v___x_872_; uint8_t v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_881_; 
v___x_870_ = lean_box(0);
v___x_871_ = lean_box(0);
v___x_872_ = lean_float_of_bits(0ULL);
v___x_873_ = 0;
v___x_874_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1___closed__0));
v___x_875_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_875_, 0, v_cls_839_);
lean_ctor_set(v___x_875_, 1, v___x_871_);
lean_ctor_set(v___x_875_, 2, v___x_874_);
lean_ctor_set_float(v___x_875_, sizeof(void*)*3, v___x_872_);
lean_ctor_set_float(v___x_875_, sizeof(void*)*3 + 8, v___x_872_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*3 + 16, v___x_873_);
v___x_876_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2___closed__0));
v___x_877_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_877_, 0, v___x_875_);
lean_ctor_set(v___x_877_, 1, v___y_846_);
lean_ctor_set(v___x_877_, 2, v___x_876_);
v___x_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_878_, 0, v___y_844_);
lean_ctor_set(v___x_878_, 1, v___x_877_);
v___x_879_ = l_Lean_PersistentArray_push___redArg(v_traces_866_, v___x_878_);
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 0, v___x_879_);
v___x_881_ = v___x_868_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_879_);
lean_ctor_set_uint64(v_reuseFailAlloc_887_, sizeof(void*)*1, v_tid_865_);
v___x_881_ = v_reuseFailAlloc_887_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
lean_object* v___x_883_; 
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 9, v___x_881_);
v___x_883_ = v___x_863_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_env_850_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v_messages_851_);
lean_ctor_set(v_reuseFailAlloc_886_, 2, v_scopes_852_);
lean_ctor_set(v_reuseFailAlloc_886_, 3, v_usedQuotCtxts_853_);
lean_ctor_set(v_reuseFailAlloc_886_, 4, v_nextMacroScope_854_);
lean_ctor_set(v_reuseFailAlloc_886_, 5, v_maxRecDepth_855_);
lean_ctor_set(v_reuseFailAlloc_886_, 6, v_ngen_856_);
lean_ctor_set(v_reuseFailAlloc_886_, 7, v_auxDeclNGen_857_);
lean_ctor_set(v_reuseFailAlloc_886_, 8, v_infoState_858_);
lean_ctor_set(v_reuseFailAlloc_886_, 9, v___x_881_);
lean_ctor_set(v_reuseFailAlloc_886_, 10, v_snapshotTasks_859_);
lean_ctor_set(v_reuseFailAlloc_886_, 11, v_prevLinterStates_860_);
lean_ctor_set(v_reuseFailAlloc_886_, 12, v_codeQualityEntryTasks_861_);
v___x_883_ = v_reuseFailAlloc_886_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
lean_object* v___x_884_; uint8_t v_tag_885_; 
v___x_884_ = lean_st_ref_put(v___y_842_, v___x_883_);
v_tag_885_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_885_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_890_; 
lean_dec_ref(v_msg_840_);
lean_dec(v_cls_839_);
v_tag_890_ = 1;
struct lean_results_1 _res = {v___y_844_, v_tag_890_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2___boxed(lean_object* v_cls_891_, lean_object* v_msg_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
lean_object* v_res_896_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2(v_cls_891_, v_msg_892_, v___y_893_, v___y_894_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___lam__0(lean_object* v_addEntryFn_897_, lean_object* v_entry_898_, lean_object* v_s_899_){
_start:
{
lean_object* v_importedEntries_900_; lean_object* v_state_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_909_; 
v_importedEntries_900_ = lean_ctor_get(v_s_899_, 0);
v_state_901_ = lean_ctor_get(v_s_899_, 1);
v_isSharedCheck_909_ = !lean_is_exclusive(v_s_899_);
if (v_isSharedCheck_909_ == 0)
{
v___x_903_ = v_s_899_;
v_isShared_904_ = v_isSharedCheck_909_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_state_901_);
lean_inc(v_importedEntries_900_);
lean_dec(v_s_899_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_909_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v_state_905_; lean_object* v___x_907_; 
v_state_905_ = lean_apply_2(v_addEntryFn_897_, v_state_901_, v_entry_898_);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 1, v_state_905_);
v___x_907_ = v___x_903_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_importedEntries_900_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_state_905_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_910_; 
v___x_910_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_910_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__1(void){
_start:
{
lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_911_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__0);
v___x_912_ = lean_thunk_pure(v___x_911_);
return v___x_912_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_913_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__1);
v___x_914_ = lean_box(0);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
lean_ctor_set(v___x_915_, 1, v___x_913_);
return v___x_915_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__3(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__2);
v___x_917_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_916_);
return v___x_917_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__7(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__6));
v___x_923_ = l_Lean_stringToMessageData(v___x_922_);
return v___x_923_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__9(void){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_925_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__8));
v___x_926_ = l_Lean_stringToMessageData(v___x_925_);
return v___x_926_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__12(void){
_start:
{
lean_object* v_cls_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
v_cls_930_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__5));
v___x_931_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__11));
v___x_932_ = l_Lean_Name_append(v___x_931_, v_cls_930_);
return v___x_932_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__14(void){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__13));
v___x_935_ = l_Lean_stringToMessageData(v___x_934_);
return v___x_935_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__16(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__15));
v___x_938_ = l_Lean_stringToMessageData(v___x_937_);
return v___x_938_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5(lean_object* v_mod_943_, uint8_t v_isMeta_944_, lean_object* v_hint_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_953_; lean_object* v___y_954_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___y_957_; lean_object* v___y_958_; lean_object* v___y_959_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___x_968_; lean_object* v_env_969_; uint8_t v_isExporting_970_; lean_object* v_entry_971_; lean_object* v___x_972_; lean_object* v_env_973_; lean_object* v___x_974_; lean_object* v_toEnvExtension_975_; lean_object* v_addEntryFn_976_; lean_object* v___x_977_; lean_object* v___x_978_; uint8_t v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v_state_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1067_; 
v___x_968_ = lean_st_ref_get(v___y_947_);
v_env_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc_ref(v_env_969_);
lean_dec(v___x_968_);
v_isExporting_970_ = lean_ctor_get_uint8(v_env_969_, sizeof(void*)*13);
lean_dec_ref(v_env_969_);
lean_inc(v_mod_943_);
v_entry_971_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_971_, 0, v_mod_943_);
lean_ctor_set_uint8(v_entry_971_, sizeof(void*)*1, v_isExporting_970_);
lean_ctor_set_uint8(v_entry_971_, sizeof(void*)*1 + 1, v_isMeta_944_);
v___x_972_ = lean_st_ref_get(v___y_947_);
v_env_973_ = lean_ctor_get(v___x_972_, 0);
lean_inc_ref(v_env_973_);
lean_dec(v___x_972_);
v___x_974_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_975_ = lean_ctor_get(v___x_974_, 0);
v_addEntryFn_976_ = lean_ctor_get(v___x_974_, 3);
v___x_977_ = lean_box(1);
v___x_978_ = lean_box(0);
v___x_979_ = 0;
v___x_980_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__3);
v___x_981_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_980_, v_toEnvExtension_975_, v_env_973_, v___x_977_, v___x_978_, v___x_979_);
lean_dec_ref(v_env_973_);
v_state_982_ = lean_ctor_get(v___x_981_, 1);
v_isSharedCheck_1067_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_1067_ == 0)
{
lean_object* v_unused_1068_; 
v_unused_1068_ = lean_ctor_get(v___x_981_, 0);
lean_dec(v_unused_1068_);
v___x_984_ = v___x_981_;
v_isShared_985_ = v_isSharedCheck_1067_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_state_982_);
lean_dec(v___x_981_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1067_;
goto v_resetjp_983_;
}
v___jp_949_:
{
lean_object* v___x_965_; lean_object* v___x_966_; uint8_t v_tag_967_; 
v___x_965_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_965_, 0, v___y_964_);
lean_ctor_set(v___x_965_, 1, v___y_958_);
lean_ctor_set(v___x_965_, 2, v___y_951_);
lean_ctor_set(v___x_965_, 3, v___y_952_);
lean_ctor_set(v___x_965_, 4, v___y_956_);
lean_ctor_set(v___x_965_, 5, v___y_954_);
lean_ctor_set(v___x_965_, 6, v___y_959_);
lean_ctor_set(v___x_965_, 7, v___y_953_);
lean_ctor_set(v___x_965_, 8, v___y_963_);
lean_ctor_set(v___x_965_, 9, v___y_962_);
lean_ctor_set(v___x_965_, 10, v___y_955_);
lean_ctor_set(v___x_965_, 11, v___y_950_);
lean_ctor_set(v___x_965_, 12, v___y_957_);
v___x_966_ = lean_st_ref_put(v___y_960_, v___x_965_);
v_tag_967_ = 0;
struct lean_results_1 _res = {v___y_961_, v_tag_967_};
return _res;
}
v_resetjp_983_:
{
lean_object* v_snd_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_1065_; 
v_snd_986_ = lean_ctor_get(v_state_982_, 1);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_state_982_);
if (v_isSharedCheck_1065_ == 0)
{
lean_object* v_unused_1066_; 
v_unused_1066_ = lean_ctor_get(v_state_982_, 0);
lean_dec(v_unused_1066_);
v___x_988_ = v_state_982_;
v_isShared_989_ = v_isSharedCheck_1065_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_snd_986_);
lean_dec(v_state_982_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_1065_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_990_ = lean_thunk_get_own(v_snd_986_);
lean_dec(v_snd_986_);
v___x_991_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg(v___x_990_, v_entry_971_);
lean_dec(v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___f_992_; uint8_t v___x_993_; lean_object* v___y_995_; lean_object* v_cls_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v_scopes_1046_; lean_object* v___x_1047_; lean_object* v_opts_1048_; uint8_t v_hasTrace_1049_; 
lean_inc(v_addEntryFn_976_);
v___f_992_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___lam__0), 3, 2);
lean_closure_set(v___f_992_, 0, v_addEntryFn_976_);
lean_closure_set(v___f_992_, 1, v_entry_971_);
v___x_993_ = 1;
v_cls_1016_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__5));
v___x_1017_ = l_Lean_inheritedTraceOptions;
v___x_1018_ = lean_st_ref_get(v___x_1017_);
v___x_1019_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1020_ = lean_st_ref_get(v___y_947_);
v_scopes_1046_ = lean_ctor_get(v___x_1020_, 2);
lean_inc(v_scopes_1046_);
lean_dec(v___x_1020_);
v___x_1047_ = l_List_head_x21___redArg(v___x_1019_, v_scopes_1046_);
lean_dec(v_scopes_1046_);
v_opts_1048_ = lean_ctor_get(v___x_1047_, 1);
lean_inc_ref(v_opts_1048_);
lean_dec(v___x_1047_);
v_hasTrace_1049_ = lean_ctor_get_uint8(v_opts_1048_, sizeof(void*)*1);
if (v_hasTrace_1049_ == 0)
{
lean_dec_ref(v_opts_1048_);
lean_dec(v___x_1018_);
lean_del_object(v___x_988_);
lean_del_object(v___x_984_);
lean_dec(v_hint_945_);
lean_dec(v_mod_943_);
v___y_995_ = v___y_947_;
goto v___jp_994_;
}
else
{
lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__12);
v___x_1051_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1018_, v_opts_1048_, v___x_1050_);
lean_dec_ref(v_opts_1048_);
lean_dec(v___x_1018_);
if (v___x_1051_ == 0)
{
lean_del_object(v___x_988_);
lean_del_object(v___x_984_);
lean_dec(v_hint_945_);
lean_dec(v_mod_943_);
v___y_995_ = v___y_947_;
goto v___jp_994_;
}
else
{
lean_object* v___x_1052_; lean_object* v___y_1054_; 
v___x_1052_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__14);
if (v_isExporting_970_ == 0)
{
lean_object* v___x_1061_; 
v___x_1061_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__19));
v___y_1054_ = v___x_1061_;
goto v___jp_1053_;
}
else
{
lean_object* v___x_1062_; 
v___x_1062_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__20));
v___y_1054_ = v___x_1062_;
goto v___jp_1053_;
}
v___jp_1053_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
lean_inc_ref(v___y_1054_);
v___x_1055_ = l_Lean_stringToMessageData(v___y_1054_);
v___x_1056_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1052_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__16, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__16_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__16);
v___x_1058_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
if (v_isMeta_944_ == 0)
{
lean_object* v___x_1059_; 
v___x_1059_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__17));
v___y_1030_ = v___x_1058_;
v___y_1031_ = v___x_1059_;
goto v___jp_1029_;
}
else
{
lean_object* v___x_1060_; 
v___x_1060_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__18));
v___y_1030_ = v___x_1058_;
v___y_1031_ = v___x_1060_;
goto v___jp_1029_;
}
}
}
}
v___jp_994_:
{
lean_object* v___x_996_; lean_object* v_env_997_; lean_object* v_messages_998_; lean_object* v_scopes_999_; lean_object* v_usedQuotCtxts_1000_; lean_object* v_nextMacroScope_1001_; lean_object* v_maxRecDepth_1002_; lean_object* v_ngen_1003_; lean_object* v_auxDeclNGen_1004_; lean_object* v_infoState_1005_; lean_object* v_traceState_1006_; lean_object* v_snapshotTasks_1007_; lean_object* v_prevLinterStates_1008_; lean_object* v_codeQualityEntryTasks_1009_; lean_object* v_asyncMode_1010_; uint8_t v_logWrites_1011_; lean_object* v___x_1012_; 
v___x_996_ = lean_st_ref_take(v___y_995_);
v_env_997_ = lean_ctor_get(v___x_996_, 0);
lean_inc_ref(v_env_997_);
v_messages_998_ = lean_ctor_get(v___x_996_, 1);
lean_inc_ref(v_messages_998_);
v_scopes_999_ = lean_ctor_get(v___x_996_, 2);
lean_inc(v_scopes_999_);
v_usedQuotCtxts_1000_ = lean_ctor_get(v___x_996_, 3);
lean_inc(v_usedQuotCtxts_1000_);
v_nextMacroScope_1001_ = lean_ctor_get(v___x_996_, 4);
lean_inc(v_nextMacroScope_1001_);
v_maxRecDepth_1002_ = lean_ctor_get(v___x_996_, 5);
lean_inc(v_maxRecDepth_1002_);
v_ngen_1003_ = lean_ctor_get(v___x_996_, 6);
lean_inc_ref(v_ngen_1003_);
v_auxDeclNGen_1004_ = lean_ctor_get(v___x_996_, 7);
lean_inc_ref(v_auxDeclNGen_1004_);
v_infoState_1005_ = lean_ctor_get(v___x_996_, 8);
lean_inc_ref(v_infoState_1005_);
v_traceState_1006_ = lean_ctor_get(v___x_996_, 9);
lean_inc_ref(v_traceState_1006_);
v_snapshotTasks_1007_ = lean_ctor_get(v___x_996_, 10);
lean_inc_ref(v_snapshotTasks_1007_);
v_prevLinterStates_1008_ = lean_ctor_get(v___x_996_, 11);
lean_inc(v_prevLinterStates_1008_);
v_codeQualityEntryTasks_1009_ = lean_ctor_get(v___x_996_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1009_);
lean_dec(v___x_996_);
v_asyncMode_1010_ = lean_ctor_get(v_toEnvExtension_975_, 2);
v_logWrites_1011_ = lean_ctor_get_uint8(v_toEnvExtension_975_, sizeof(void*)*6);
v___x_1012_ = lean_box(0);
if (v_logWrites_1011_ == 0)
{
lean_object* v___x_1013_; 
lean_inc_ref(v_toEnvExtension_975_);
v___x_1013_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_975_, v_env_997_, v___f_992_, v_asyncMode_1010_, v___x_978_, v___x_993_);
v___y_950_ = v_prevLinterStates_1008_;
v___y_951_ = v_scopes_999_;
v___y_952_ = v_usedQuotCtxts_1000_;
v___y_953_ = v_auxDeclNGen_1004_;
v___y_954_ = v_maxRecDepth_1002_;
v___y_955_ = v_snapshotTasks_1007_;
v___y_956_ = v_nextMacroScope_1001_;
v___y_957_ = v_codeQualityEntryTasks_1009_;
v___y_958_ = v_messages_998_;
v___y_959_ = v_ngen_1003_;
v___y_960_ = v___y_995_;
v___y_961_ = v___x_1012_;
v___y_962_ = v_traceState_1006_;
v___y_963_ = v_infoState_1005_;
v___y_964_ = v___x_1013_;
goto v___jp_949_;
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
lean_inc_ref_n(v_toEnvExtension_975_, 2);
v___x_1014_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_975_, v_env_997_);
lean_dec_ref(v_env_997_);
v___x_1015_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_975_, v___x_1014_, v___f_992_, v_asyncMode_1010_, v___x_978_, v___x_993_);
v___y_950_ = v_prevLinterStates_1008_;
v___y_951_ = v_scopes_999_;
v___y_952_ = v_usedQuotCtxts_1000_;
v___y_953_ = v_auxDeclNGen_1004_;
v___y_954_ = v_maxRecDepth_1002_;
v___y_955_ = v_snapshotTasks_1007_;
v___y_956_ = v_nextMacroScope_1001_;
v___y_957_ = v_codeQualityEntryTasks_1009_;
v___y_958_ = v_messages_998_;
v___y_959_ = v_ngen_1003_;
v___y_960_ = v___y_995_;
v___y_961_ = v___x_1012_;
v___y_962_ = v_traceState_1006_;
v___y_963_ = v_infoState_1005_;
v___y_964_ = v___x_1015_;
goto v___jp_949_;
}
}
v___jp_1021_:
{
lean_object* v___x_1025_; 
if (v_isShared_989_ == 0)
{
lean_ctor_set_tag(v___x_988_, 8);
lean_ctor_set(v___x_988_, 1, v___y_1023_);
lean_ctor_set(v___x_988_, 0, v___y_1022_);
v___x_1025_ = v___x_988_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v___y_1022_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v___y_1023_);
v___x_1025_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___y_1026_; uint8_t v___y_1027_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2(v_cls_1016_, v___x_1025_, v___y_946_, v___y_947_);
v___y_1026_ = _res.v0;
v___y_1027_ = _res.v1;
}
if (v___y_1027_ == 0)
{
lean_dec(v___y_1026_);
v___y_995_ = v___y_947_;
goto v___jp_994_;
}
else
{
lean_dec_ref(v___f_992_);
struct lean_results_1 _res = {v___y_1026_, v___y_1027_};
return _res;
}
}
}
v___jp_1029_:
{
lean_object* v___x_1032_; lean_object* v___x_1034_; 
lean_inc_ref(v___y_1031_);
v___x_1032_ = l_Lean_stringToMessageData(v___y_1031_);
if (v_isShared_985_ == 0)
{
lean_ctor_set_tag(v___x_984_, 8);
lean_ctor_set(v___x_984_, 1, v___x_1032_);
lean_ctor_set(v___x_984_, 0, v___y_1030_);
v___x_1034_ = v___x_984_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___y_1030_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v___x_1032_);
v___x_1034_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1035_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__7);
v___x_1036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1034_);
lean_ctor_set(v___x_1036_, 1, v___x_1035_);
v___x_1037_ = l_Lean_MessageData_ofName(v_mod_943_);
v___x_1038_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1036_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
v___x_1039_ = l_Lean_Name_isAnonymous(v_hint_945_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1040_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__9);
v___x_1041_ = l_Lean_MessageData_ofName(v_hint_945_);
v___x_1042_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___y_1022_ = v___x_1038_;
v___y_1023_ = v___x_1042_;
goto v___jp_1021_;
}
else
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
lean_dec(v_hint_945_);
v___x_1043_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1___closed__0));
v___x_1044_ = l_Lean_stringToMessageData(v___x_1043_);
v___y_1022_ = v___x_1038_;
v___y_1023_ = v___x_1044_;
goto v___jp_1021_;
}
}
}
}
else
{
lean_object* v___x_1063_; uint8_t v_tag_1064_; 
lean_del_object(v___x_988_);
lean_del_object(v___x_984_);
lean_dec_ref_known(v_entry_971_, 1);
lean_dec(v_hint_945_);
lean_dec(v_mod_943_);
v___x_1063_ = lean_box(0);
v_tag_1064_ = 0;
struct lean_results_1 _res = {v___x_1063_, v_tag_1064_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___boxed(lean_object* v_mod_1069_, lean_object* v_isMeta_1070_, lean_object* v_hint_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
uint8_t v_isMeta_boxed_1075_; lean_object* v_res_1076_; 
v_isMeta_boxed_1075_ = lean_unbox(v_isMeta_1070_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5(v_mod_1069_, v_isMeta_boxed_1075_, v_hint_1071_, v___y_1072_, v___y_1073_);
v_res_1076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1076_, 0, _res.v0);
}
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__6(lean_object* v___x_1077_, lean_object* v_declName_1078_, lean_object* v_as_1079_, size_t v_sz_1080_, size_t v_i_1081_, lean_object* v_b_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
uint8_t v___x_1086_; 
v___x_1086_ = lean_usize_dec_lt(v_i_1081_, v_sz_1080_);
if (v___x_1086_ == 0)
{
uint8_t v_tag_1087_; 
lean_dec(v_declName_1078_);
v_tag_1087_ = 0;
struct lean_results_1 _res = {v_b_1082_, v_tag_1087_};
return _res;
}
else
{
lean_object* v___x_1088_; lean_object* v_modules_1089_; lean_object* v___x_1090_; lean_object* v_a_1091_; lean_object* v___x_1092_; lean_object* v_toImport_1093_; lean_object* v_module_1094_; lean_object* v___x_1095_; uint8_t v___x_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
v___x_1088_ = l_Lean_Environment_header(v___x_1077_);
v_modules_1089_ = lean_ctor_get(v___x_1088_, 3);
lean_inc_ref(v_modules_1089_);
lean_dec_ref(v___x_1088_);
v___x_1090_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_1091_ = lean_array_uget_borrowed(v_as_1079_, v_i_1081_);
v___x_1092_ = lean_array_get(v___x_1090_, v_modules_1089_, v_a_1091_);
lean_dec_ref(v_modules_1089_);
v_toImport_1093_ = lean_ctor_get(v___x_1092_, 0);
lean_inc_ref(v_toImport_1093_);
lean_dec(v___x_1092_);
v_module_1094_ = lean_ctor_get(v_toImport_1093_, 0);
lean_inc(v_module_1094_);
lean_dec_ref(v_toImport_1093_);
v___x_1095_ = lean_box(0);
v___x_1096_ = 0;
lean_inc(v_declName_1078_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5(v_module_1094_, v___x_1096_, v_declName_1078_, v___y_1083_, v___y_1084_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
size_t v___x_1099_; size_t v___x_1100_; 
lean_dec(v___y_1097_);
v___x_1099_ = ((size_t)1ULL);
v___x_1100_ = lean_usize_add(v_i_1081_, v___x_1099_);
v_i_1081_ = v___x_1100_;
v_b_1082_ = v___x_1095_;
goto _start;
}
else
{
lean_dec(v_declName_1078_);
struct lean_results_1 _res = {v___y_1097_, v___y_1098_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__6___boxed(lean_object* v___x_1103_, lean_object* v_declName_1104_, lean_object* v_as_1105_, lean_object* v_sz_1106_, lean_object* v_i_1107_, lean_object* v_b_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
size_t v_sz_boxed_1112_; size_t v_i_boxed_1113_; lean_object* v_res_1114_; 
v_sz_boxed_1112_ = lean_unbox_usize(v_sz_1106_);
lean_dec(v_sz_1106_);
v_i_boxed_1113_ = lean_unbox_usize(v_i_1107_);
lean_dec(v_i_1107_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__6(v___x_1103_, v_declName_1104_, v_as_1105_, v_sz_boxed_1112_, v_i_boxed_1113_, v_b_1108_, v___y_1109_, v___y_1110_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec_ref(v_as_1105_);
lean_dec_ref(v___x_1103_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg(lean_object* v_a_1115_, lean_object* v_x_1116_){
_start:
{
if (!lean_is_scalar(v_x_1116_))
{
lean_object* v_key_1118_; lean_object* v_value_1119_; lean_object* v_tail_1120_; uint8_t v___x_1121_; 
v_key_1118_ = lean_ctor_get(v_x_1116_, 0);
v_value_1119_ = lean_ctor_get(v_x_1116_, 1);
v_tail_1120_ = lean_ctor_get(v_x_1116_, 2);
v___x_1121_ = lean_name_eq(v_key_1118_, v_a_1115_);
if (v___x_1121_ == 0)
{
v_x_1116_ = v_tail_1120_;
goto _start;
}
else
{
lean_object* v___x_1123_; 
lean_inc(v_value_1119_);
v___x_1123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1123_, 0, v_value_1119_);
return v___x_1123_;
}
}
else
{
lean_object* v___x_1117_; 
v___x_1117_ = lean_box(0);
return v___x_1117_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg___boxed(lean_object* v_a_1124_, lean_object* v_x_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg(v_a_1124_, v_x_1125_);
lean_dec(v_x_1125_);
lean_dec(v_a_1124_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg(lean_object* v_m_1127_, lean_object* v_a_1128_){
_start:
{
lean_object* v_buckets_1129_; lean_object* v___x_1130_; uint64_t v___y_1132_; 
v_buckets_1129_ = lean_ctor_get(v_m_1127_, 1);
v___x_1130_ = lean_array_get_size(v_buckets_1129_);
if (lean_obj_tag(v_a_1128_) == 0)
{
uint64_t v___x_1146_; 
v___x_1146_ = 1723ULL;
v___y_1132_ = v___x_1146_;
goto v___jp_1131_;
}
else
{
uint64_t v_hash_1147_; 
v_hash_1147_ = lean_ctor_get_uint64(v_a_1128_, sizeof(void*)*2);
v___y_1132_ = v_hash_1147_;
goto v___jp_1131_;
}
v___jp_1131_:
{
uint64_t v___x_1133_; uint64_t v___x_1134_; uint64_t v_fold_1135_; uint64_t v___x_1136_; uint64_t v___x_1137_; uint64_t v___x_1138_; size_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; size_t v___x_1142_; size_t v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1133_ = 32ULL;
v___x_1134_ = lean_uint64_shift_right(v___y_1132_, v___x_1133_);
v_fold_1135_ = lean_uint64_xor(v___y_1132_, v___x_1134_);
v___x_1136_ = 16ULL;
v___x_1137_ = lean_uint64_shift_right(v_fold_1135_, v___x_1136_);
v___x_1138_ = lean_uint64_xor(v_fold_1135_, v___x_1137_);
v___x_1139_ = lean_uint64_to_usize(v___x_1138_);
v___x_1140_ = lean_usize_of_nat(v___x_1130_);
v___x_1141_ = ((size_t)1ULL);
v___x_1142_ = lean_usize_sub(v___x_1140_, v___x_1141_);
v___x_1143_ = lean_usize_land(v___x_1139_, v___x_1142_);
v___x_1144_ = lean_array_uget_borrowed(v_buckets_1129_, v___x_1143_);
v___x_1145_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg(v_a_1128_, v___x_1144_);
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_m_1148_, lean_object* v_a_1149_){
_start:
{
lean_object* v_res_1150_; 
v_res_1150_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg(v_m_1148_, v_a_1149_);
lean_dec(v_a_1149_);
lean_dec_ref(v_m_1148_);
return v_res_1150_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__0);
v___x_1153_ = lean_thunk_pure(v___x_1152_);
return v___x_1153_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1154_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__1);
v___x_1155_ = lean_box(0);
v___x_1156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v___x_1154_);
return v___x_1156_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1157_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__2);
v___x_1158_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4(lean_object* v_declName_1161_, uint8_t v_isMeta_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v___x_1166_; lean_object* v_env_1170_; lean_object* v___y_1172_; lean_object* v___x_1179_; 
v___x_1166_ = lean_st_ref_get(v___y_1164_);
v_env_1170_ = lean_ctor_get(v___x_1166_, 0);
lean_inc_ref(v_env_1170_);
lean_dec(v___x_1166_);
v___x_1179_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1170_, v_declName_1161_);
if (!lean_is_scalar(v___x_1179_))
{
lean_object* v_val_1180_; lean_object* v___x_1181_; lean_object* v_modules_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; 
v_val_1180_ = lean_ctor_get(v___x_1179_, 0);
lean_inc(v_val_1180_);
lean_dec_ref_known(v___x_1179_, 1);
v___x_1181_ = l_Lean_Environment_header(v_env_1170_);
v_modules_1182_ = lean_ctor_get(v___x_1181_, 3);
lean_inc_ref(v_modules_1182_);
lean_dec_ref(v___x_1181_);
v___x_1183_ = lean_array_get_size(v_modules_1182_);
v___x_1184_ = lean_nat_dec_lt(v_val_1180_, v___x_1183_);
if (v___x_1184_ == 0)
{
lean_dec_ref(v_modules_1182_);
lean_dec(v_val_1180_);
lean_dec_ref(v_env_1170_);
lean_dec(v_declName_1161_);
goto v___jp_1167_;
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1186_; uint8_t v___y_1188_; 
v___x_1185_ = lean_array_fget(v_modules_1182_, v_val_1180_);
lean_dec(v_val_1180_);
lean_dec_ref(v_modules_1182_);
v___x_1186_ = lean_st_ref_get(v___y_1164_);
if (v_isMeta_1162_ == 0)
{
lean_dec(v___x_1186_);
v___y_1188_ = v_isMeta_1162_;
goto v___jp_1187_;
}
else
{
lean_object* v_env_1206_; lean_object* v___x_1207_; uint8_t v___x_1208_; 
v_env_1206_ = lean_ctor_get(v___x_1186_, 0);
lean_inc_ref(v_env_1206_);
lean_dec(v___x_1186_);
v___x_1207_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1206_, v_declName_1161_);
lean_inc(v_declName_1161_);
v___x_1208_ = l_Lean_isMarkedMeta(v_env_1206_, v_declName_1161_, v___x_1207_);
lean_dec(v___x_1207_);
lean_dec_ref(v_env_1206_);
if (v___x_1208_ == 0)
{
v___y_1188_ = v_isMeta_1162_;
goto v___jp_1187_;
}
else
{
uint8_t v___x_1209_; 
v___x_1209_ = 0;
v___y_1188_ = v___x_1209_;
goto v___jp_1187_;
}
}
v___jp_1187_:
{
lean_object* v_toImport_1189_; lean_object* v_module_1190_; lean_object* v___y_1191_; uint8_t v___y_1192_; 
v_toImport_1189_ = lean_ctor_get(v___x_1185_, 0);
lean_inc_ref(v_toImport_1189_);
lean_dec(v___x_1185_);
v_module_1190_ = lean_ctor_get(v_toImport_1189_, 0);
lean_inc(v_module_1190_);
lean_dec_ref(v_toImport_1189_);
lean_inc(v_declName_1161_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5(v_module_1190_, v___y_1188_, v_declName_1161_, v___y_1163_, v___y_1164_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
if (v___y_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v_toEnvExtension_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; uint8_t v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v_state_1200_; lean_object* v_snd_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
lean_dec(v___y_1191_);
v___x_1193_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1194_ = lean_ctor_get(v___x_1193_, 0);
v___x_1195_ = lean_box(1);
v___x_1196_ = lean_box(0);
v___x_1197_ = 0;
v___x_1198_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__3);
v___x_1199_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1198_, v_toEnvExtension_1194_, v_env_1170_, v___x_1195_, v___x_1196_, v___x_1197_);
v_state_1200_ = lean_ctor_get(v___x_1199_, 1);
lean_inc(v_state_1200_);
lean_dec(v___x_1199_);
v_snd_1201_ = lean_ctor_get(v_state_1200_, 1);
lean_inc(v_snd_1201_);
lean_dec(v_state_1200_);
v___x_1202_ = lean_thunk_get_own(v_snd_1201_);
lean_dec(v_snd_1201_);
v___x_1203_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg(v___x_1202_, v_declName_1161_);
lean_dec(v___x_1202_);
if (!lean_is_scalar(v___x_1203_))
{
lean_object* v_val_1205_; 
v_val_1205_ = lean_ctor_get(v___x_1203_, 0);
lean_inc(v_val_1205_);
lean_dec_ref_known(v___x_1203_, 1);
v___y_1172_ = v_val_1205_;
goto v___jp_1171_;
}
else
{
lean_object* v___x_1204_; 
v___x_1204_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___closed__4));
v___y_1172_ = v___x_1204_;
goto v___jp_1171_;
}
}
else
{
lean_dec_ref(v_env_1170_);
lean_dec(v_declName_1161_);
struct lean_results_1 _res = {v___y_1191_, v___y_1192_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_1170_);
lean_dec(v_declName_1161_);
goto v___jp_1167_;
}
v___jp_1167_:
{
lean_object* v___x_1168_; uint8_t v_tag_1169_; 
v___x_1168_ = lean_box(0);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1169_};
return _res;
}
v___jp_1171_:
{
lean_object* v___x_1173_; size_t v_sz_1174_; size_t v___x_1175_; lean_object* v___y_1176_; uint8_t v___y_1177_; 
v___x_1173_ = lean_box(0);
v_sz_1174_ = lean_array_size(v___y_1172_);
v___x_1175_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__6(v_env_1170_, v_declName_1161_, v___y_1172_, v_sz_1174_, v___x_1175_, v___x_1173_, v___y_1163_, v___y_1164_);
v___y_1176_ = _res.v0;
v___y_1177_ = _res.v1;
}
lean_dec_ref(v___y_1172_);
lean_dec_ref(v_env_1170_);
if (v___y_1177_ == 0)
{
uint8_t v_tag_1178_; 
lean_dec(v___y_1176_);
v_tag_1178_ = 0;
struct lean_results_1 _res = {v___x_1173_, v_tag_1178_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1176_, v___y_1177_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4___boxed(lean_object* v_declName_1210_, lean_object* v_isMeta_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
uint8_t v_isMeta_boxed_1215_; lean_object* v_res_1216_; 
v_isMeta_boxed_1215_ = lean_unbox(v_isMeta_1211_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4(v_declName_1210_, v_isMeta_boxed_1215_, v___y_1212_, v___y_1213_);
v_res_1216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1216_, 0, _res.v0);
}
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
return v_res_1216_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg(lean_object* v_as_x27_1217_, lean_object* v_b_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
if (!lean_is_scalar(v_as_x27_1217_))
{
lean_object* v_head_1223_; lean_object* v_tail_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; 
v_head_1223_ = lean_ctor_get(v_as_x27_1217_, 0);
v_tail_1224_ = lean_ctor_get(v_as_x27_1217_, 1);
v___x_1225_ = lean_box(0);
v___x_1226_ = 1;
lean_inc(v_head_1223_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4(v_head_1223_, v___x_1226_, v___y_1219_, v___y_1220_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
if (v___y_1228_ == 0)
{
lean_dec(v___y_1227_);
v_as_x27_1217_ = v_tail_1224_;
v_b_1218_ = v___x_1225_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1227_, v___y_1228_};
return _res;
}
}
else
{
uint8_t v_tag_1222_; 
v_tag_1222_ = 0;
struct lean_results_1 _res = {v_b_1218_, v_tag_1222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg___boxed(lean_object* v_as_x27_1231_, lean_object* v_b_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
lean_object* v_res_1236_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg(v_as_x27_1231_, v_b_1232_, v___y_1233_, v___y_1234_);
v_res_1236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1236_, 0, _res.v0);
}
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec(v_as_x27_1231_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__4(lean_object* v_env_1237_, lean_object* v_currNamespace_1238_, lean_object* v_openDecls_1239_, lean_object* v_n_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1243_ = l_Lean_ResolveName_resolveNamespace(v_env_1237_, v_currNamespace_1238_, v_openDecls_1239_, v_n_1240_);
v___x_1244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1244_, 0, v___x_1243_);
lean_ctor_set(v___x_1244_, 1, v___y_1242_);
return v___x_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__4___boxed(lean_object* v_env_1245_, lean_object* v_currNamespace_1246_, lean_object* v_openDecls_1247_, lean_object* v_n_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__4(v_env_1245_, v_currNamespace_1246_, v_openDecls_1247_, v_n_1248_, v___y_1249_, v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec_ref(v_env_1245_);
return v_res_1251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg(lean_object* v_ref_1252_, lean_object* v_msg_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v___y_1257_; uint8_t v___y_1258_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1254_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v_fileName_1259_; lean_object* v_fileMap_1260_; lean_object* v_currRecDepth_1261_; lean_object* v_cmdPos_1262_; lean_object* v_macroStack_1263_; lean_object* v_quotContext_x3f_1264_; lean_object* v_currMacroScope_1265_; lean_object* v_snap_x3f_1266_; lean_object* v_cancelTk_x3f_1267_; uint8_t v_suppressElabErrors_1268_; uint8_t v_checkDeprecated_1269_; lean_object* v_ref_1270_; lean_object* v___x_1271_; lean_object* v___y_1272_; uint8_t v___y_1273_; 
v_fileName_1259_ = lean_ctor_get(v___y_1254_, 0);
v_fileMap_1260_ = lean_ctor_get(v___y_1254_, 1);
v_currRecDepth_1261_ = lean_ctor_get(v___y_1254_, 2);
v_cmdPos_1262_ = lean_ctor_get(v___y_1254_, 3);
v_macroStack_1263_ = lean_ctor_get(v___y_1254_, 4);
v_quotContext_x3f_1264_ = lean_ctor_get(v___y_1254_, 5);
v_currMacroScope_1265_ = lean_ctor_get(v___y_1254_, 6);
v_snap_x3f_1266_ = lean_ctor_get(v___y_1254_, 8);
v_cancelTk_x3f_1267_ = lean_ctor_get(v___y_1254_, 9);
v_suppressElabErrors_1268_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*10);
v_checkDeprecated_1269_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*10 + 1);
v_ref_1270_ = l_Lean_replaceRef(v_ref_1252_, v___y_1257_);
lean_dec(v___y_1257_);
lean_inc(v_cancelTk_x3f_1267_);
lean_inc(v_snap_x3f_1266_);
lean_inc(v_currMacroScope_1265_);
lean_inc(v_quotContext_x3f_1264_);
lean_inc(v_macroStack_1263_);
lean_inc(v_cmdPos_1262_);
lean_inc(v_currRecDepth_1261_);
lean_inc_ref(v_fileMap_1260_);
lean_inc_ref(v_fileName_1259_);
v___x_1271_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1271_, 0, v_fileName_1259_);
lean_ctor_set(v___x_1271_, 1, v_fileMap_1260_);
lean_ctor_set(v___x_1271_, 2, v_currRecDepth_1261_);
lean_ctor_set(v___x_1271_, 3, v_cmdPos_1262_);
lean_ctor_set(v___x_1271_, 4, v_macroStack_1263_);
lean_ctor_set(v___x_1271_, 5, v_quotContext_x3f_1264_);
lean_ctor_set(v___x_1271_, 6, v_currMacroScope_1265_);
lean_ctor_set(v___x_1271_, 7, v_ref_1270_);
lean_ctor_set(v___x_1271_, 8, v_snap_x3f_1266_);
lean_ctor_set(v___x_1271_, 9, v_cancelTk_x3f_1267_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*10, v_suppressElabErrors_1268_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*10 + 1, v_checkDeprecated_1269_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__2___redArg(v_msg_1253_, v___x_1271_, v___y_1255_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
lean_dec_ref_known(v___x_1271_, 10);
struct lean_results_1 _res = {v___y_1272_, v___y_1273_};
return _res;
}
else
{
uint8_t v_tag_1274_; 
lean_dec_ref(v_msg_1253_);
v_tag_1274_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1274_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg___boxed(lean_object* v_ref_1275_, lean_object* v_msg_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v_res_1280_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg(v_ref_1275_, v_msg_1276_, v___y_1277_, v___y_1278_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v_ref_1275_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__3(lean_object* v_currNamespace_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v_currNamespace_1281_);
lean_ctor_set(v___x_1284_, 1, v___y_1283_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__3___boxed(lean_object* v_currNamespace_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__3(v_currNamespace_1285_, v___y_1286_, v___y_1287_);
lean_dec_ref(v___y_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg(lean_object* v_x_1289_, lean_object* v___y_1290_){
_start:
{
if (lean_ptr_tag(v_x_1289_) == 0)
{
lean_object* v_a_1291_; lean_object* v___x_1292_; 
v_a_1291_ = lean_ctor_get(v_x_1289_, 0);
lean_inc(v_a_1291_);
v___x_1292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1292_, 0, v_a_1291_);
lean_ctor_set(v___x_1292_, 1, v___y_1290_);
return v___x_1292_;
}
else
{
lean_object* v_a_1293_; lean_object* v___x_1294_; 
v_a_1293_ = lean_ctor_get(v_x_1289_, 0);
lean_inc(v_a_1293_);
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v_a_1293_);
lean_ctor_set(v___x_1294_, 1, v___y_1290_);
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg___boxed(lean_object* v_x_1295_, lean_object* v___y_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg(v_x_1295_, v___y_1296_);
lean_dec_ref(v_x_1295_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__2(lean_object* v_env_1298_, lean_object* v_stx_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v___x_1302_; 
v___x_1302_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_1298_, v_stx_1299_, v___y_1300_, v___y_1301_);
if (lean_ptr_tag(v___x_1302_) == 0)
{
lean_object* v_a_1303_; 
v_a_1303_ = lean_ctor_get(v___x_1302_, 0);
lean_inc(v_a_1303_);
if (!lean_is_scalar(v_a_1303_))
{
lean_object* v_val_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1342_; 
v_val_1314_ = lean_ctor_get(v_a_1303_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v_a_1303_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1316_ = v_a_1303_;
v_isShared_1317_ = v_isSharedCheck_1342_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_val_1314_);
lean_dec(v_a_1303_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1342_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v_snd_1318_; 
v_snd_1318_ = lean_ctor_get(v_val_1314_, 1);
lean_inc(v_snd_1318_);
lean_dec(v_val_1314_);
if (lean_obj_tag(v_snd_1318_) == 0)
{
lean_object* v_a_1319_; lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1328_; 
lean_del_object(v___x_1316_);
v_a_1319_ = lean_ctor_get(v___x_1302_, 1);
lean_inc(v_a_1319_);
lean_dec_ref_known(v___x_1302_, 2);
v_a_1320_ = lean_ctor_get(v_snd_1318_, 0);
v_isSharedCheck_1328_ = !lean_is_exclusive(v_snd_1318_);
if (v_isSharedCheck_1328_ == 0)
{
v___x_1322_ = v_snd_1318_;
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v_snd_1318_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1325_; 
if (v_isShared_1323_ == 0)
{
v___x_1325_ = v___x_1322_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_a_1320_);
v___x_1325_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg(v___x_1325_, v_a_1319_);
lean_dec_ref(v___x_1325_);
return v___x_1326_;
}
}
}
else
{
lean_object* v_a_1329_; lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1341_; 
v_a_1329_ = lean_ctor_get(v___x_1302_, 1);
lean_inc(v_a_1329_);
lean_dec_ref_known(v___x_1302_, 2);
v_a_1330_ = lean_ctor_get(v_snd_1318_, 0);
v_isSharedCheck_1341_ = !lean_is_exclusive(v_snd_1318_);
if (v_isSharedCheck_1341_ == 0)
{
v___x_1332_ = v_snd_1318_;
v_isShared_1333_ = v_isSharedCheck_1341_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v_snd_1318_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1341_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1335_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 0, v_a_1330_);
v___x_1335_ = v___x_1316_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_a_1330_);
v___x_1335_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1337_; 
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1335_);
v___x_1337_ = v___x_1332_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; 
v___x_1338_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg(v___x_1337_, v_a_1329_);
lean_dec_ref(v___x_1337_);
return v___x_1338_;
}
}
}
}
}
}
else
{
lean_object* v_a_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1312_; 
v_a_1304_ = lean_ctor_get(v___x_1302_, 1);
v_isSharedCheck_1312_ = !lean_is_exclusive(v___x_1302_);
if (v_isSharedCheck_1312_ == 0)
{
lean_object* v_unused_1313_; 
v_unused_1313_ = lean_ctor_get(v___x_1302_, 0);
lean_dec(v_unused_1313_);
v___x_1306_ = v___x_1302_;
v_isShared_1307_ = v_isSharedCheck_1312_;
goto v_resetjp_1305_;
}
else
{
lean_inc(v_a_1304_);
lean_dec(v___x_1302_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1312_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1308_ = lean_box(0);
if (v_isShared_1307_ == 0)
{
lean_ctor_set(v___x_1306_, 0, v___x_1308_);
v___x_1310_ = v___x_1306_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1308_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v_a_1304_);
v___x_1310_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
return v___x_1310_;
}
}
}
}
else
{
lean_object* v_a_1343_; lean_object* v_a_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1351_; 
v_a_1343_ = lean_ctor_get(v___x_1302_, 0);
v_a_1344_ = lean_ctor_get(v___x_1302_, 1);
v_isSharedCheck_1351_ = !lean_is_exclusive(v___x_1302_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1346_ = v___x_1302_;
v_isShared_1347_ = v_isSharedCheck_1351_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_a_1344_);
lean_inc(v_a_1343_);
lean_dec(v___x_1302_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1351_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1349_; 
if (v_isShared_1347_ == 0)
{
v___x_1349_ = v___x_1346_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_a_1343_);
lean_ctor_set(v_reuseFailAlloc_1350_, 1, v_a_1344_);
v___x_1349_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
return v___x_1349_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__2___boxed(lean_object* v_env_1352_, lean_object* v_stx_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__2(v_env_1352_, v_stx_1353_, v___y_1354_, v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec_ref(v_env_1352_);
return v_res_1356_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0(lean_object* v_env_1357_, lean_object* v_nm_1358_){
_start:
{
uint8_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1359_ = 1;
v___x_1360_ = l_Lean_Environment_contains(v_env_1357_, v_nm_1358_, v___x_1359_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0___boxed(lean_object* v_env_1361_, lean_object* v_nm_1362_){
_start:
{
uint8_t v_res_1363_; lean_object* v_r_1364_; 
v_res_1363_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0(v_env_1361_, v_nm_1362_);
lean_dec(v_nm_1362_);
lean_dec_ref(v_env_1361_);
v_r_1364_ = lean_box(v_res_1363_);
return v_r_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__1(lean_object* v_env_1365_, lean_object* v_declName_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
uint8_t v___x_1369_; lean_object* v_env_1370_; uint8_t v___x_1371_; 
v___x_1369_ = 0;
v_env_1370_ = l_Lean_Environment_setExporting(v_env_1365_, v___x_1369_);
v___x_1371_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0(v_env_1370_, v_declName_1366_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; uint8_t v___x_1373_; 
lean_inc(v_declName_1366_);
v___x_1372_ = l_Lean_mkPrivateName(v_env_1370_, v_declName_1366_);
v___x_1373_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0(v_env_1370_, v___x_1372_);
lean_dec(v___x_1372_);
if (v___x_1373_ == 0)
{
lean_object* v___x_1374_; 
v___x_1374_ = l_Lean_privateToUserName_x3f(v_declName_1366_);
if (!lean_is_scalar(v___x_1374_))
{
lean_object* v_val_1377_; uint8_t v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v_val_1377_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_val_1377_);
lean_dec_ref_known(v___x_1374_, 1);
v___x_1378_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__0(v_env_1370_, v_val_1377_);
lean_dec(v_val_1377_);
lean_dec_ref(v_env_1370_);
v___x_1379_ = lean_box(v___x_1378_);
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1379_);
lean_ctor_set(v___x_1380_, 1, v___y_1368_);
return v___x_1380_;
}
else
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
lean_dec_ref(v_env_1370_);
v___x_1375_ = lean_box(v___x_1373_);
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
lean_ctor_set(v___x_1376_, 1, v___y_1368_);
return v___x_1376_;
}
}
else
{
lean_object* v___x_1381_; lean_object* v___x_1382_; 
lean_dec_ref(v_env_1370_);
lean_dec(v_declName_1366_);
v___x_1381_ = lean_box(v___x_1373_);
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
lean_ctor_set(v___x_1382_, 1, v___y_1368_);
return v___x_1382_;
}
}
else
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec_ref(v_env_1370_);
lean_dec(v_declName_1366_);
v___x_1383_ = lean_box(v___x_1371_);
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
lean_ctor_set(v___x_1384_, 1, v___y_1368_);
return v___x_1384_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__1___boxed(lean_object* v_env_1385_, lean_object* v_declName_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__1(v_env_1385_, v_declName_1386_, v___y_1387_, v___y_1388_);
lean_dec_ref(v___y_1387_);
return v_res_1389_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1390_ = lean_box(0);
v___x_1391_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1391_);
lean_ctor_set(v___x_1392_, 1, v___x_1390_);
return v___x_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg(){
_start:
{
lean_object* v___x_1394_; uint8_t v_tag_1395_; 
v___x_1394_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___closed__0);
v_tag_1395_ = 1;
struct lean_results_1 _res = {v___x_1394_, v_tag_1395_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg___boxed(lean_object* v___y_1396_){
_start:
{
lean_object* v_res_1397_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
v_res_1397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1397_, 0, _res.v0);
}
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__5(lean_object* v_env_1398_, lean_object* v_opts_1399_, lean_object* v_currNamespace_1400_, lean_object* v_openDecls_1401_, lean_object* v_n_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1405_ = l_Lean_ResolveName_resolveGlobalName(v_env_1398_, v_opts_1399_, v_currNamespace_1400_, v_openDecls_1401_, v_n_1402_);
v___x_1406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
lean_ctor_set(v___x_1406_, 1, v___y_1404_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__5___boxed(lean_object* v_env_1407_, lean_object* v_opts_1408_, lean_object* v_currNamespace_1409_, lean_object* v_openDecls_1410_, lean_object* v_n_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_){
_start:
{
lean_object* v_res_1414_; 
v_res_1414_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__5(v_env_1407_, v_opts_1408_, v_currNamespace_1409_, v_openDecls_1410_, v_n_1411_, v___y_1412_, v___y_1413_);
lean_dec_ref(v___y_1412_);
lean_dec_ref(v_opts_1408_);
lean_dec_ref(v_env_1407_);
return v_res_1414_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__6(lean_object* v_as_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
if (!lean_is_scalar(v_as_1415_))
{
lean_object* v_head_1421_; lean_object* v_tail_1422_; lean_object* v_fst_1423_; lean_object* v_snd_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v_scopes_1429_; lean_object* v___x_1430_; lean_object* v_opts_1431_; uint8_t v_hasTrace_1432_; 
v_head_1421_ = lean_ctor_get(v_as_1415_, 0);
lean_inc(v_head_1421_);
v_tail_1422_ = lean_ctor_get(v_as_1415_, 1);
lean_inc(v_tail_1422_);
lean_dec_ref_known(v_as_1415_, 2);
v_fst_1423_ = lean_ctor_get(v_head_1421_, 0);
lean_inc(v_fst_1423_);
v_snd_1424_ = lean_ctor_get(v_head_1421_, 1);
lean_inc(v_snd_1424_);
lean_dec(v_head_1421_);
v___x_1425_ = l_Lean_inheritedTraceOptions;
v___x_1426_ = lean_st_ref_get(v___x_1425_);
v___x_1427_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1428_ = lean_st_ref_get(v___y_1417_);
v_scopes_1429_ = lean_ctor_get(v___x_1428_, 2);
lean_inc(v_scopes_1429_);
lean_dec(v___x_1428_);
v___x_1430_ = l_List_head_x21___redArg(v___x_1427_, v_scopes_1429_);
lean_dec(v_scopes_1429_);
v_opts_1431_ = lean_ctor_get(v___x_1430_, 1);
lean_inc_ref(v_opts_1431_);
lean_dec(v___x_1430_);
v_hasTrace_1432_ = lean_ctor_get_uint8(v_opts_1431_, sizeof(void*)*1);
if (v_hasTrace_1432_ == 0)
{
lean_dec_ref(v_opts_1431_);
lean_dec(v___x_1426_);
lean_dec(v_snd_1424_);
lean_dec(v_fst_1423_);
v_as_1415_ = v_tail_1422_;
goto _start;
}
else
{
lean_object* v___x_1435_; lean_object* v___x_1436_; uint8_t v___x_1437_; 
v___x_1435_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5___closed__11));
lean_inc(v_fst_1423_);
v___x_1436_ = l_Lean_Name_append(v___x_1435_, v_fst_1423_);
v___x_1437_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1426_, v_opts_1431_, v___x_1436_);
lean_dec(v___x_1436_);
lean_dec_ref(v_opts_1431_);
lean_dec(v___x_1426_);
if (v___x_1437_ == 0)
{
lean_dec(v_snd_1424_);
lean_dec(v_fst_1423_);
v_as_1415_ = v_tail_1422_;
goto _start;
}
else
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v___x_1440_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1440_, 0, v_snd_1424_);
v___x_1441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1440_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__2(v_fst_1423_, v___x_1441_, v___y_1416_, v___y_1417_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_dec(v___y_1442_);
v_as_1415_ = v_tail_1422_;
goto _start;
}
else
{
lean_dec(v_tail_1422_);
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1419_; uint8_t v_tag_1420_; 
v___x_1419_ = lean_box(0);
v_tag_1420_ = 0;
struct lean_results_1 _res = {v___x_1419_, v_tag_1420_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__6___boxed(lean_object* v_as_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__6(v_as_1446_, v___y_1447_, v___y_1448_);
v_res_1450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1450_, 0, _res.v0);
}
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
return v_res_1450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg(lean_object* v_x_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_){
_start:
{
lean_object* v___x_1456_; lean_object* v_env_1457_; lean_object* v___f_1458_; lean_object* v___f_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v_scopes_1462_; lean_object* v___x_1463_; lean_object* v_opts_1464_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
v___x_1456_ = lean_st_ref_get(v___y_1454_);
v_env_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc_ref_n(v_env_1457_, 3);
lean_dec(v___x_1456_);
v___f_1458_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_1458_, 0, v_env_1457_);
v___f_1459_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_1459_, 0, v_env_1457_);
v___x_1460_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1461_ = lean_st_ref_get(v___y_1454_);
v_scopes_1462_ = lean_ctor_get(v___x_1461_, 2);
lean_inc(v_scopes_1462_);
lean_dec(v___x_1461_);
v___x_1463_ = l_List_head_x21___redArg(v___x_1460_, v_scopes_1462_);
lean_dec(v_scopes_1462_);
v_opts_1464_ = lean_ctor_get(v___x_1463_, 1);
lean_inc_ref(v_opts_1464_);
lean_dec(v___x_1463_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_1454_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
if (v___y_1466_ == 0)
{
lean_object* v_currNamespace_1467_; lean_object* v___f_1468_; lean_object* v___y_1469_; uint8_t v___y_1470_; 
v_currNamespace_1467_ = lean_ctor_get(v___y_1465_, 2);
lean_inc_n(v_currNamespace_1467_, 2);
lean_dec(v___y_1465_);
v___f_1468_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1468_, 0, v_currNamespace_1467_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_1454_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
lean_object* v_openDecls_1471_; lean_object* v___f_1472_; lean_object* v___f_1473_; lean_object* v_methods_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
v_openDecls_1471_ = lean_ctor_get(v___y_1469_, 3);
lean_inc_n(v_openDecls_1471_, 2);
lean_dec(v___y_1469_);
lean_inc(v_currNamespace_1467_);
lean_inc_ref(v_env_1457_);
v___f_1472_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__4___boxed), 6, 3);
lean_closure_set(v___f_1472_, 0, v_env_1457_);
lean_closure_set(v___f_1472_, 1, v_currNamespace_1467_);
lean_closure_set(v___f_1472_, 2, v_openDecls_1471_);
v___f_1473_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___lam__5___boxed), 7, 4);
lean_closure_set(v___f_1473_, 0, v_env_1457_);
lean_closure_set(v___f_1473_, 1, v_opts_1464_);
lean_closure_set(v___f_1473_, 2, v_currNamespace_1467_);
lean_closure_set(v___f_1473_, 3, v_openDecls_1471_);
v_methods_1474_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_1474_, 0, v___f_1459_);
lean_ctor_set(v_methods_1474_, 1, v___f_1468_);
lean_ctor_set(v_methods_1474_, 2, v___f_1458_);
lean_ctor_set(v_methods_1474_, 3, v___f_1472_);
lean_ctor_set(v_methods_1474_, 4, v___f_1473_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1453_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1453_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v_currRecDepth_1479_; lean_object* v_quotContext_x3f_1480_; lean_object* v_a_1482_; 
v_currRecDepth_1479_ = lean_ctor_get(v___y_1453_, 2);
v_quotContext_x3f_1480_ = lean_ctor_get(v___y_1453_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1480_))
{
lean_object* v_val_1542_; 
v_val_1542_ = lean_ctor_get(v_quotContext_x3f_1480_, 0);
lean_inc(v_val_1542_);
v_a_1482_ = v_val_1542_;
goto v___jp_1481_;
}
else
{
lean_object* v___y_1540_; uint8_t v___y_1541_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v___y_1454_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
v_a_1482_ = v___y_1540_;
goto v___jp_1481_;
}
v___jp_1481_:
{
lean_object* v___x_1483_; lean_object* v_maxRecDepth_1484_; lean_object* v___x_1485_; lean_object* v_nextMacroScope_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1483_ = lean_st_ref_get(v___y_1454_);
v_maxRecDepth_1484_ = lean_ctor_get(v___x_1483_, 5);
lean_inc(v_maxRecDepth_1484_);
lean_dec(v___x_1483_);
v___x_1485_ = lean_st_ref_get(v___y_1454_);
v_nextMacroScope_1486_ = lean_ctor_get(v___x_1485_, 4);
lean_inc(v_nextMacroScope_1486_);
lean_dec(v___x_1485_);
lean_inc(v_currRecDepth_1479_);
v___x_1487_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1487_, 0, v_methods_1474_);
lean_ctor_set(v___x_1487_, 1, v_a_1482_);
lean_ctor_set(v___x_1487_, 2, v___y_1477_);
lean_ctor_set(v___x_1487_, 3, v_currRecDepth_1479_);
lean_ctor_set(v___x_1487_, 4, v_maxRecDepth_1484_);
lean_ctor_set(v___x_1487_, 5, v___y_1475_);
v___x_1488_ = lean_box(0);
v___x_1489_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1489_, 0, v_nextMacroScope_1486_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
lean_ctor_set(v___x_1489_, 2, v___x_1488_);
v___x_1490_ = lean_apply_2(v_x_1452_, v___x_1487_, v___x_1489_);
if (lean_ptr_tag(v___x_1490_) == 0)
{
lean_object* v_a_1491_; lean_object* v_a_1492_; lean_object* v_macroScope_1493_; lean_object* v_traceMsgs_1494_; lean_object* v_expandedMacroDecls_1495_; lean_object* v___x_1496_; lean_object* v___y_1497_; uint8_t v___y_1498_; 
v_a_1491_ = lean_ctor_get(v___x_1490_, 1);
lean_inc(v_a_1491_);
v_a_1492_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1492_);
lean_dec_ref_known(v___x_1490_, 2);
v_macroScope_1493_ = lean_ctor_get(v_a_1491_, 0);
lean_inc(v_macroScope_1493_);
v_traceMsgs_1494_ = lean_ctor_get(v_a_1491_, 1);
lean_inc(v_traceMsgs_1494_);
v_expandedMacroDecls_1495_ = lean_ctor_get(v_a_1491_, 2);
lean_inc(v_expandedMacroDecls_1495_);
lean_dec(v_a_1491_);
v___x_1496_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg(v_expandedMacroDecls_1495_, v___x_1496_, v___y_1453_, v___y_1454_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_1495_);
if (v___y_1498_ == 0)
{
lean_object* v___x_1499_; lean_object* v_env_1500_; lean_object* v_messages_1501_; lean_object* v_scopes_1502_; lean_object* v_usedQuotCtxts_1503_; lean_object* v_maxRecDepth_1504_; lean_object* v_ngen_1505_; lean_object* v_auxDeclNGen_1506_; lean_object* v_infoState_1507_; lean_object* v_traceState_1508_; lean_object* v_snapshotTasks_1509_; lean_object* v_prevLinterStates_1510_; lean_object* v_codeQualityEntryTasks_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1524_; 
lean_dec(v___y_1497_);
v___x_1499_ = lean_st_ref_take(v___y_1454_);
v_env_1500_ = lean_ctor_get(v___x_1499_, 0);
v_messages_1501_ = lean_ctor_get(v___x_1499_, 1);
v_scopes_1502_ = lean_ctor_get(v___x_1499_, 2);
v_usedQuotCtxts_1503_ = lean_ctor_get(v___x_1499_, 3);
v_maxRecDepth_1504_ = lean_ctor_get(v___x_1499_, 5);
v_ngen_1505_ = lean_ctor_get(v___x_1499_, 6);
v_auxDeclNGen_1506_ = lean_ctor_get(v___x_1499_, 7);
v_infoState_1507_ = lean_ctor_get(v___x_1499_, 8);
v_traceState_1508_ = lean_ctor_get(v___x_1499_, 9);
v_snapshotTasks_1509_ = lean_ctor_get(v___x_1499_, 10);
v_prevLinterStates_1510_ = lean_ctor_get(v___x_1499_, 11);
v_codeQualityEntryTasks_1511_ = lean_ctor_get(v___x_1499_, 12);
v_isSharedCheck_1524_ = !lean_is_exclusive(v___x_1499_);
if (v_isSharedCheck_1524_ == 0)
{
lean_object* v_unused_1525_; 
v_unused_1525_ = lean_ctor_get(v___x_1499_, 4);
lean_dec(v_unused_1525_);
v___x_1513_ = v___x_1499_;
v_isShared_1514_ = v_isSharedCheck_1524_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1511_);
lean_inc(v_prevLinterStates_1510_);
lean_inc(v_snapshotTasks_1509_);
lean_inc(v_traceState_1508_);
lean_inc(v_infoState_1507_);
lean_inc(v_auxDeclNGen_1506_);
lean_inc(v_ngen_1505_);
lean_inc(v_maxRecDepth_1504_);
lean_inc(v_usedQuotCtxts_1503_);
lean_inc(v_scopes_1502_);
lean_inc(v_messages_1501_);
lean_inc(v_env_1500_);
lean_dec(v___x_1499_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1524_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1516_; 
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 4, v_macroScope_1493_);
v___x_1516_ = v___x_1513_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v_env_1500_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v_messages_1501_);
lean_ctor_set(v_reuseFailAlloc_1523_, 2, v_scopes_1502_);
lean_ctor_set(v_reuseFailAlloc_1523_, 3, v_usedQuotCtxts_1503_);
lean_ctor_set(v_reuseFailAlloc_1523_, 4, v_macroScope_1493_);
lean_ctor_set(v_reuseFailAlloc_1523_, 5, v_maxRecDepth_1504_);
lean_ctor_set(v_reuseFailAlloc_1523_, 6, v_ngen_1505_);
lean_ctor_set(v_reuseFailAlloc_1523_, 7, v_auxDeclNGen_1506_);
lean_ctor_set(v_reuseFailAlloc_1523_, 8, v_infoState_1507_);
lean_ctor_set(v_reuseFailAlloc_1523_, 9, v_traceState_1508_);
lean_ctor_set(v_reuseFailAlloc_1523_, 10, v_snapshotTasks_1509_);
lean_ctor_set(v_reuseFailAlloc_1523_, 11, v_prevLinterStates_1510_);
lean_ctor_set(v_reuseFailAlloc_1523_, 12, v_codeQualityEntryTasks_1511_);
v___x_1516_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___y_1519_; uint8_t v___y_1520_; 
v___x_1517_ = lean_st_ref_put(v___y_1454_, v___x_1516_);
v___x_1518_ = l_List_reverse___redArg(v_traceMsgs_1494_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__6(v___x_1518_, v___y_1453_, v___y_1454_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
if (v___y_1520_ == 0)
{
uint8_t v_tag_1521_; 
lean_dec(v___y_1519_);
v_tag_1521_ = 0;
struct lean_results_1 _res = {v_a_1492_, v_tag_1521_};
return _res;
}
else
{
uint8_t v_tag_1522_; 
lean_dec(v_a_1492_);
v_tag_1522_ = 1;
struct lean_results_1 _res = {v___y_1519_, v_tag_1522_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1526_; 
lean_dec(v_traceMsgs_1494_);
lean_dec(v_macroScope_1493_);
lean_dec(v_a_1492_);
v_tag_1526_ = 1;
struct lean_results_1 _res = {v___y_1497_, v_tag_1526_};
return _res;
}
}
else
{
lean_object* v_a_1527_; 
v_a_1527_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1527_);
lean_dec_ref_known(v___x_1490_, 2);
if (!lean_is_scalar(v_a_1527_))
{
lean_object* v_a_1528_; lean_object* v_a_1529_; lean_object* v___x_1530_; uint8_t v___x_1531_; 
v_a_1528_ = lean_ctor_get(v_a_1527_, 0);
lean_inc(v_a_1528_);
v_a_1529_ = lean_ctor_get(v_a_1527_, 1);
lean_inc_ref(v_a_1529_);
lean_dec_ref_known(v_a_1527_, 2);
v___x_1530_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___closed__0));
v___x_1531_ = lean_string_dec_eq(v_a_1529_, v___x_1530_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___y_1534_; uint8_t v___y_1535_; 
v___x_1532_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1532_, 0, v_a_1529_);
v___x_1533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg(v_a_1528_, v___x_1533_, v___y_1453_, v___y_1454_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
lean_dec(v_a_1528_);
struct lean_results_1 _res = {v___y_1534_, v___y_1535_};
return _res;
}
else
{
lean_dec_ref(v_a_1529_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg(v_a_1528_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
}
}
}
}
else
{
uint8_t v_tag_1543_; 
lean_dec(v___y_1475_);
lean_dec_ref_known(v_methods_1474_, 5);
lean_dec_ref(v_x_1452_);
v_tag_1543_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1543_};
return _res;
}
}
else
{
uint8_t v_tag_1544_; 
lean_dec_ref_known(v_methods_1474_, 5);
lean_dec_ref(v_x_1452_);
v_tag_1544_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1544_};
return _res;
}
}
else
{
uint8_t v_tag_1545_; 
lean_dec_ref(v___f_1468_);
lean_dec(v_currNamespace_1467_);
lean_dec_ref(v_opts_1464_);
lean_dec_ref(v___f_1459_);
lean_dec_ref(v___f_1458_);
lean_dec_ref(v_env_1457_);
lean_dec_ref(v_x_1452_);
v_tag_1545_ = 1;
struct lean_results_1 _res = {v___y_1469_, v_tag_1545_};
return _res;
}
}
else
{
uint8_t v_tag_1546_; 
lean_dec_ref(v_opts_1464_);
lean_dec_ref(v___f_1459_);
lean_dec_ref(v___f_1458_);
lean_dec_ref(v_env_1457_);
lean_dec_ref(v_x_1452_);
v_tag_1546_ = 1;
struct lean_results_1 _res = {v___y_1465_, v_tag_1546_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg___boxed(lean_object* v_x_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_){
_start:
{
lean_object* v_res_1551_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg(v_x_1547_, v___y_1548_, v___y_1549_);
v_res_1551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1551_, 0, _res.v0);
}
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
return v_res_1551_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__4));
v___x_1566_ = l_String_toRawSubstring_x27(v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1589_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__17));
v___x_1590_ = lean_unsigned_to_nat(14u);
v___x_1591_ = lean_unsigned_to_nat(22u);
v___x_1592_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__16));
v___x_1593_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__15));
v___x_1594_ = l_mkPanicMessageWithDecl(v___x_1593_, v___x_1592_, v___x_1591_, v___x_1590_, v___x_1589_);
return v___x_1594_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__29(void){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__27));
v___x_1611_ = l_String_toRawSubstring_x27(v___x_1610_);
return v___x_1611_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38(void){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1623_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__37));
v___x_1624_ = l_Lean_mkAtom(v___x_1623_);
return v___x_1624_;
}
}
static lean_object* _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40(void){
_start:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1626_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__39));
v___x_1627_ = l_Lean_mkAtom(v___x_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat(lean_object* v_id_x3f_1628_, lean_object* v_id_1629_, lean_object* v_stx_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_){
_start:
{
lean_object* v_pat_1635_; lean_object* v___x_1638_; uint8_t v___x_1639_; 
v___x_1638_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__1));
lean_inc(v_stx_1630_);
v___x_1639_ = l_Lean_Syntax_isOfKind(v_stx_1630_, v___x_1638_);
if (v___x_1639_ == 0)
{
lean_object* v___x_1640_; uint8_t v___x_1641_; 
v___x_1640_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__3));
lean_inc(v_stx_1630_);
v___x_1641_ = l_Lean_Syntax_isOfKind(v_stx_1630_, v___x_1640_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v_a_1648_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v_a_1671_; uint8_t v___x_1689_; 
v___x_1642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6));
lean_inc(v_stx_1630_);
v___x_1689_ = l_Lean_Syntax_isOfKind(v_stx_1630_, v___x_1642_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; uint8_t v___x_1691_; 
v___x_1690_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__10));
lean_inc(v_stx_1630_);
v___x_1691_ = l_Lean_Syntax_isOfKind(v_stx_1630_, v___x_1690_);
if (v___x_1691_ == 0)
{
lean_object* v___x_1692_; uint8_t v___x_1693_; 
v___x_1692_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__12));
lean_inc(v_stx_1630_);
v___x_1693_ = l_Lean_Syntax_isOfKind(v_stx_1630_, v___x_1692_);
if (v___x_1693_ == 0)
{
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1725_; lean_object* v___y_1726_; uint8_t v___y_1727_; 
lean_dec(v_id_1629_);
v_val_1725_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1725_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1725_, v_a_1631_, v_a_1632_);
v___y_1726_ = _res.v0;
v___y_1727_ = _res.v1;
}
if (v___y_1727_ == 0)
{
v_pat_1635_ = v___y_1726_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1728_; 
lean_dec(v_stx_1630_);
v_tag_1728_ = 1;
struct lean_results_1 _res = {v___y_1726_, v_tag_1728_};
return _res;
}
}
else
{
lean_object* v___y_1694_; uint8_t v___y_1695_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
if (v___y_1695_ == 0)
{
lean_object* v___x_1696_; lean_object* v___y_1697_; uint8_t v___y_1698_; 
v___x_1696_ = l_Lean_SourceInfo_fromRef(v___y_1694_, v___x_1693_);
lean_dec(v___y_1694_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
if (v___y_1698_ == 0)
{
lean_object* v_a_1700_; lean_object* v_quotContext_x3f_1718_; 
v_quotContext_x3f_1718_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1718_))
{
lean_object* v_val_1722_; 
v_val_1722_ = lean_ctor_get(v_quotContext_x3f_1718_, 0);
lean_inc(v_val_1722_);
v_a_1700_ = v_val_1722_;
goto v___jp_1699_;
}
else
{
lean_object* v___y_1719_; uint8_t v___y_1720_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
if (v___y_1720_ == 0)
{
v_a_1700_ = v___y_1719_;
goto v___jp_1699_;
}
else
{
uint8_t v_tag_1721_; 
lean_dec(v___y_1697_);
lean_dec(v___x_1696_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___y_1719_, v_tag_1721_};
return _res;
}
}
v___jp_1699_:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___y_1713_; uint8_t v___y_1714_; 
v___x_1701_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1702_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1703_ = l_Lean_addMacroScope(v_a_1700_, v___x_1702_, v___y_1697_);
v___x_1704_ = lean_box(0);
lean_inc_n(v___x_1696_, 4);
v___x_1705_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1696_);
lean_ctor_set(v___x_1705_, 1, v___x_1701_);
lean_ctor_set(v___x_1705_, 2, v___x_1703_);
lean_ctor_set(v___x_1705_, 3, v___x_1704_);
v___x_1706_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1707_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1696_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v___x_1708_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1709_ = l_Lean_Syntax_node1(v___x_1696_, v___x_1708_, v_stx_1630_);
v___x_1710_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1711_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1696_);
lean_ctor_set(v___x_1711_, 1, v___x_1710_);
v___x_1712_ = l_Lean_Syntax_node4(v___x_1696_, v___x_1642_, v___x_1705_, v___x_1707_, v___x_1709_, v___x_1711_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
lean_object* v___x_1715_; uint8_t v_tag_1716_; 
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1712_);
lean_ctor_set(v___x_1715_, 1, v___y_1713_);
v_tag_1716_ = 0;
struct lean_results_1 _res = {v___x_1715_, v_tag_1716_};
return _res;
}
else
{
uint8_t v_tag_1717_; 
lean_dec(v___x_1712_);
v_tag_1717_ = 1;
struct lean_results_1 _res = {v___y_1713_, v_tag_1717_};
return _res;
}
}
}
else
{
uint8_t v_tag_1723_; 
lean_dec(v___x_1696_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1723_ = 1;
struct lean_results_1 _res = {v___y_1697_, v_tag_1723_};
return _res;
}
}
else
{
uint8_t v_tag_1724_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1694_, v_tag_1724_};
return _res;
}
}
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v___x_1731_; 
v___x_1729_ = lean_unsigned_to_nat(1u);
v___x_1730_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_1729_);
lean_inc(v___x_1730_);
v___x_1731_ = l_Lean_Syntax_matchesNull(v___x_1730_, v___x_1729_);
if (v___x_1731_ == 0)
{
lean_dec(v___x_1730_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1763_; lean_object* v___y_1764_; uint8_t v___y_1765_; 
lean_dec(v_id_1629_);
v_val_1763_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1763_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1763_, v_a_1631_, v_a_1632_);
v___y_1764_ = _res.v0;
v___y_1765_ = _res.v1;
}
if (v___y_1765_ == 0)
{
v_pat_1635_ = v___y_1764_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1766_; 
lean_dec(v_stx_1630_);
v_tag_1766_ = 1;
struct lean_results_1 _res = {v___y_1764_, v_tag_1766_};
return _res;
}
}
else
{
lean_object* v___y_1732_; uint8_t v___y_1733_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
if (v___y_1733_ == 0)
{
lean_object* v___x_1734_; lean_object* v___y_1735_; uint8_t v___y_1736_; 
v___x_1734_ = l_Lean_SourceInfo_fromRef(v___y_1732_, v___x_1731_);
lean_dec(v___y_1732_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1735_ = _res.v0;
v___y_1736_ = _res.v1;
}
if (v___y_1736_ == 0)
{
lean_object* v_a_1738_; lean_object* v_quotContext_x3f_1756_; 
v_quotContext_x3f_1756_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1756_))
{
lean_object* v_val_1760_; 
v_val_1760_ = lean_ctor_get(v_quotContext_x3f_1756_, 0);
lean_inc(v_val_1760_);
v_a_1738_ = v_val_1760_;
goto v___jp_1737_;
}
else
{
lean_object* v___y_1757_; uint8_t v___y_1758_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1757_ = _res.v0;
v___y_1758_ = _res.v1;
}
if (v___y_1758_ == 0)
{
v_a_1738_ = v___y_1757_;
goto v___jp_1737_;
}
else
{
uint8_t v_tag_1759_; 
lean_dec(v___y_1735_);
lean_dec(v___x_1734_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1759_ = 1;
struct lean_results_1 _res = {v___y_1757_, v_tag_1759_};
return _res;
}
}
v___jp_1737_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___y_1751_; uint8_t v___y_1752_; 
v___x_1739_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1740_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1741_ = l_Lean_addMacroScope(v_a_1738_, v___x_1740_, v___y_1735_);
v___x_1742_ = lean_box(0);
lean_inc_n(v___x_1734_, 4);
v___x_1743_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1734_);
lean_ctor_set(v___x_1743_, 1, v___x_1739_);
lean_ctor_set(v___x_1743_, 2, v___x_1741_);
lean_ctor_set(v___x_1743_, 3, v___x_1742_);
v___x_1744_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1745_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1734_);
lean_ctor_set(v___x_1745_, 1, v___x_1744_);
v___x_1746_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1747_ = l_Lean_Syntax_node1(v___x_1734_, v___x_1746_, v_stx_1630_);
v___x_1748_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1749_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1734_);
lean_ctor_set(v___x_1749_, 1, v___x_1748_);
v___x_1750_ = l_Lean_Syntax_node4(v___x_1734_, v___x_1642_, v___x_1743_, v___x_1745_, v___x_1747_, v___x_1749_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
lean_object* v___x_1753_; uint8_t v_tag_1754_; 
v___x_1753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1750_);
lean_ctor_set(v___x_1753_, 1, v___y_1751_);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
else
{
uint8_t v_tag_1755_; 
lean_dec(v___x_1750_);
v_tag_1755_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1755_};
return _res;
}
}
}
else
{
uint8_t v_tag_1761_; 
lean_dec(v___x_1734_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1761_ = 1;
struct lean_results_1 _res = {v___y_1735_, v_tag_1761_};
return _res;
}
}
else
{
uint8_t v_tag_1762_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1762_ = 1;
struct lean_results_1 _res = {v___y_1732_, v_tag_1762_};
return _res;
}
}
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1767_ = lean_unsigned_to_nat(3u);
v___x_1768_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_1767_);
v___x_1769_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5));
lean_inc(v___x_1768_);
v___x_1770_ = l_Lean_Syntax_isOfKind(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_dec(v___x_1768_);
lean_dec(v___x_1730_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; 
lean_dec(v_id_1629_);
v_val_1802_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1802_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1802_, v_a_1631_, v_a_1632_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
if (v___y_1804_ == 0)
{
v_pat_1635_ = v___y_1803_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1805_; 
lean_dec(v_stx_1630_);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v___y_1803_, v_tag_1805_};
return _res;
}
}
else
{
lean_object* v___y_1771_; uint8_t v___y_1772_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
if (v___y_1772_ == 0)
{
lean_object* v___x_1773_; lean_object* v___y_1774_; uint8_t v___y_1775_; 
v___x_1773_ = l_Lean_SourceInfo_fromRef(v___y_1771_, v___x_1691_);
lean_dec(v___y_1771_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1774_ = _res.v0;
v___y_1775_ = _res.v1;
}
if (v___y_1775_ == 0)
{
lean_object* v_a_1777_; lean_object* v_quotContext_x3f_1795_; 
v_quotContext_x3f_1795_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1795_))
{
lean_object* v_val_1799_; 
v_val_1799_ = lean_ctor_get(v_quotContext_x3f_1795_, 0);
lean_inc(v_val_1799_);
v_a_1777_ = v_val_1799_;
goto v___jp_1776_;
}
else
{
lean_object* v___y_1796_; uint8_t v___y_1797_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1796_ = _res.v0;
v___y_1797_ = _res.v1;
}
if (v___y_1797_ == 0)
{
v_a_1777_ = v___y_1796_;
goto v___jp_1776_;
}
else
{
uint8_t v_tag_1798_; 
lean_dec(v___y_1774_);
lean_dec(v___x_1773_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1798_ = 1;
struct lean_results_1 _res = {v___y_1796_, v_tag_1798_};
return _res;
}
}
v___jp_1776_:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; 
v___x_1778_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1779_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1780_ = l_Lean_addMacroScope(v_a_1777_, v___x_1779_, v___y_1774_);
v___x_1781_ = lean_box(0);
lean_inc_n(v___x_1773_, 4);
v___x_1782_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1773_);
lean_ctor_set(v___x_1782_, 1, v___x_1778_);
lean_ctor_set(v___x_1782_, 2, v___x_1780_);
lean_ctor_set(v___x_1782_, 3, v___x_1781_);
v___x_1783_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1784_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1773_);
lean_ctor_set(v___x_1784_, 1, v___x_1783_);
v___x_1785_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1786_ = l_Lean_Syntax_node1(v___x_1773_, v___x_1785_, v_stx_1630_);
v___x_1787_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1788_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1773_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = l_Lean_Syntax_node4(v___x_1773_, v___x_1642_, v___x_1782_, v___x_1784_, v___x_1786_, v___x_1788_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
lean_object* v___x_1792_; uint8_t v_tag_1793_; 
v___x_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1792_, 0, v___x_1789_);
lean_ctor_set(v___x_1792_, 1, v___y_1790_);
v_tag_1793_ = 0;
struct lean_results_1 _res = {v___x_1792_, v_tag_1793_};
return _res;
}
else
{
uint8_t v_tag_1794_; 
lean_dec(v___x_1789_);
v_tag_1794_ = 1;
struct lean_results_1 _res = {v___y_1790_, v_tag_1794_};
return _res;
}
}
}
else
{
uint8_t v_tag_1800_; 
lean_dec(v___x_1773_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___y_1774_, v_tag_1800_};
return _res;
}
}
else
{
uint8_t v_tag_1801_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1801_ = 1;
struct lean_results_1 _res = {v___y_1771_, v_tag_1801_};
return _res;
}
}
}
else
{
lean_object* v___x_1806_; lean_object* v_stx_1807_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___x_1826_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___x_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
v___x_1806_ = lean_unsigned_to_nat(0u);
v_stx_1807_ = l_Lean_Syntax_getArg(v___x_1730_, v___x_1806_);
lean_dec(v___x_1730_);
v___x_1826_ = lean_unsigned_to_nat(2u);
v___x_1850_ = lean_unsigned_to_nat(4u);
v___x_1851_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_1850_);
v___x_1852_ = l_Lean_Syntax_isNone(v___x_1851_);
if (v___x_1852_ == 0)
{
uint8_t v___x_1853_; 
lean_inc(v___x_1851_);
v___x_1853_ = l_Lean_Syntax_matchesNull(v___x_1851_, v___x_1826_);
if (v___x_1853_ == 0)
{
lean_dec(v___x_1851_);
lean_dec(v_stx_1807_);
lean_dec(v___x_1768_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1885_; lean_object* v___y_1886_; uint8_t v___y_1887_; 
lean_dec(v_id_1629_);
v_val_1885_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1885_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1885_, v_a_1631_, v_a_1632_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
v_pat_1635_ = v___y_1886_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1888_; 
lean_dec(v_stx_1630_);
v_tag_1888_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1888_};
return _res;
}
}
else
{
lean_object* v___y_1854_; uint8_t v___y_1855_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
if (v___y_1855_ == 0)
{
lean_object* v___x_1856_; lean_object* v___y_1857_; uint8_t v___y_1858_; 
v___x_1856_ = l_Lean_SourceInfo_fromRef(v___y_1854_, v___x_1853_);
lean_dec(v___y_1854_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1857_ = _res.v0;
v___y_1858_ = _res.v1;
}
if (v___y_1858_ == 0)
{
lean_object* v_a_1860_; lean_object* v_quotContext_x3f_1878_; 
v_quotContext_x3f_1878_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1878_))
{
lean_object* v_val_1882_; 
v_val_1882_ = lean_ctor_get(v_quotContext_x3f_1878_, 0);
lean_inc(v_val_1882_);
v_a_1860_ = v_val_1882_;
goto v___jp_1859_;
}
else
{
lean_object* v___y_1879_; uint8_t v___y_1880_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
if (v___y_1880_ == 0)
{
v_a_1860_ = v___y_1879_;
goto v___jp_1859_;
}
else
{
uint8_t v_tag_1881_; 
lean_dec(v___y_1857_);
lean_dec(v___x_1856_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1881_ = 1;
struct lean_results_1 _res = {v___y_1879_, v_tag_1881_};
return _res;
}
}
v___jp_1859_:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___y_1873_; uint8_t v___y_1874_; 
v___x_1861_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1862_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1863_ = l_Lean_addMacroScope(v_a_1860_, v___x_1862_, v___y_1857_);
v___x_1864_ = lean_box(0);
lean_inc_n(v___x_1856_, 4);
v___x_1865_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1856_);
lean_ctor_set(v___x_1865_, 1, v___x_1861_);
lean_ctor_set(v___x_1865_, 2, v___x_1863_);
lean_ctor_set(v___x_1865_, 3, v___x_1864_);
v___x_1866_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1867_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1856_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
v___x_1868_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1869_ = l_Lean_Syntax_node1(v___x_1856_, v___x_1868_, v_stx_1630_);
v___x_1870_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1871_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1856_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
v___x_1872_ = l_Lean_Syntax_node4(v___x_1856_, v___x_1642_, v___x_1865_, v___x_1867_, v___x_1869_, v___x_1871_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1873_ = _res.v0;
v___y_1874_ = _res.v1;
}
if (v___y_1874_ == 0)
{
lean_object* v___x_1875_; uint8_t v_tag_1876_; 
v___x_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1872_);
lean_ctor_set(v___x_1875_, 1, v___y_1873_);
v_tag_1876_ = 0;
struct lean_results_1 _res = {v___x_1875_, v_tag_1876_};
return _res;
}
else
{
uint8_t v_tag_1877_; 
lean_dec(v___x_1872_);
v_tag_1877_ = 1;
struct lean_results_1 _res = {v___y_1873_, v_tag_1877_};
return _res;
}
}
}
else
{
uint8_t v_tag_1883_; 
lean_dec(v___x_1856_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1883_ = 1;
struct lean_results_1 _res = {v___y_1857_, v_tag_1883_};
return _res;
}
}
else
{
uint8_t v_tag_1884_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1884_ = 1;
struct lean_results_1 _res = {v___y_1854_, v_tag_1884_};
return _res;
}
}
}
else
{
lean_object* v___x_1889_; uint8_t v___x_1890_; 
v___x_1889_ = l_Lean_Syntax_getArg(v___x_1851_, v___x_1729_);
lean_dec(v___x_1851_);
v___x_1890_ = l_Lean_Syntax_matchesNull(v___x_1889_, v___x_1729_);
if (v___x_1890_ == 0)
{
lean_dec(v_stx_1807_);
lean_dec(v___x_1768_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1922_; lean_object* v___y_1923_; uint8_t v___y_1924_; 
lean_dec(v_id_1629_);
v_val_1922_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1922_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1922_, v_a_1631_, v_a_1632_);
v___y_1923_ = _res.v0;
v___y_1924_ = _res.v1;
}
if (v___y_1924_ == 0)
{
v_pat_1635_ = v___y_1923_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1925_; 
lean_dec(v_stx_1630_);
v_tag_1925_ = 1;
struct lean_results_1 _res = {v___y_1923_, v_tag_1925_};
return _res;
}
}
else
{
lean_object* v___y_1891_; uint8_t v___y_1892_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; 
v___x_1893_ = l_Lean_SourceInfo_fromRef(v___y_1891_, v___x_1890_);
lean_dec(v___y_1891_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
lean_object* v_a_1897_; lean_object* v_quotContext_x3f_1915_; 
v_quotContext_x3f_1915_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1915_))
{
lean_object* v_val_1919_; 
v_val_1919_ = lean_ctor_get(v_quotContext_x3f_1915_, 0);
lean_inc(v_val_1919_);
v_a_1897_ = v_val_1919_;
goto v___jp_1896_;
}
else
{
lean_object* v___y_1916_; uint8_t v___y_1917_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
v_a_1897_ = v___y_1916_;
goto v___jp_1896_;
}
else
{
uint8_t v_tag_1918_; 
lean_dec(v___y_1894_);
lean_dec(v___x_1893_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1918_ = 1;
struct lean_results_1 _res = {v___y_1916_, v_tag_1918_};
return _res;
}
}
v___jp_1896_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___y_1910_; uint8_t v___y_1911_; 
v___x_1898_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1899_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1900_ = l_Lean_addMacroScope(v_a_1897_, v___x_1899_, v___y_1894_);
v___x_1901_ = lean_box(0);
lean_inc_n(v___x_1893_, 4);
v___x_1902_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1893_);
lean_ctor_set(v___x_1902_, 1, v___x_1898_);
lean_ctor_set(v___x_1902_, 2, v___x_1900_);
lean_ctor_set(v___x_1902_, 3, v___x_1901_);
v___x_1903_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1904_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1893_);
lean_ctor_set(v___x_1904_, 1, v___x_1903_);
v___x_1905_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1906_ = l_Lean_Syntax_node1(v___x_1893_, v___x_1905_, v_stx_1630_);
v___x_1907_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1908_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1893_);
lean_ctor_set(v___x_1908_, 1, v___x_1907_);
v___x_1909_ = l_Lean_Syntax_node4(v___x_1893_, v___x_1642_, v___x_1902_, v___x_1904_, v___x_1906_, v___x_1908_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1910_ = _res.v0;
v___y_1911_ = _res.v1;
}
if (v___y_1911_ == 0)
{
lean_object* v___x_1912_; uint8_t v_tag_1913_; 
v___x_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1909_);
lean_ctor_set(v___x_1912_, 1, v___y_1910_);
v_tag_1913_ = 0;
struct lean_results_1 _res = {v___x_1912_, v_tag_1913_};
return _res;
}
else
{
uint8_t v_tag_1914_; 
lean_dec(v___x_1909_);
v_tag_1914_ = 1;
struct lean_results_1 _res = {v___y_1910_, v_tag_1914_};
return _res;
}
}
}
else
{
uint8_t v_tag_1920_; 
lean_dec(v___x_1893_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1920_ = 1;
struct lean_results_1 _res = {v___y_1894_, v_tag_1920_};
return _res;
}
}
else
{
uint8_t v_tag_1921_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1921_ = 1;
struct lean_results_1 _res = {v___y_1891_, v_tag_1921_};
return _res;
}
}
}
else
{
v___y_1828_ = v_a_1631_;
v___y_1829_ = v_a_1632_;
goto v___jp_1827_;
}
}
}
else
{
lean_dec(v___x_1851_);
v___y_1828_ = v_a_1631_;
v___y_1829_ = v_a_1632_;
goto v___jp_1827_;
}
v___jp_1808_:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___y_1815_; uint8_t v___y_1816_; 
v___x_1813_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13));
v___x_1814_ = lean_string_append(v___y_1812_, v___x_1813_);
lean_inc(v___y_1810_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(v___y_1810_, v_stx_1807_, v_id_1629_, v___x_1814_, v___y_1811_, v___y_1809_);
v___y_1815_ = _res.v0;
v___y_1816_ = _res.v1;
}
if (v___y_1816_ == 0)
{
v_pat_1635_ = v___y_1815_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1817_; 
lean_dec(v_stx_1630_);
v_tag_1817_ = 1;
struct lean_results_1 _res = {v___y_1815_, v_tag_1817_};
return _res;
}
}
v___jp_1818_:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__14));
v___x_1822_ = l_Lean_Syntax_isStrLit_x3f(v___x_1768_);
lean_dec(v___x_1768_);
if (!lean_is_scalar(v___x_1822_))
{
lean_object* v_val_1825_; 
v_val_1825_ = lean_ctor_get(v___x_1822_, 0);
lean_inc(v_val_1825_);
lean_dec_ref_known(v___x_1822_, 1);
v___y_1809_ = v___y_1820_;
v___y_1810_ = v___x_1821_;
v___y_1811_ = v___y_1819_;
v___y_1812_ = v_val_1825_;
goto v___jp_1808_;
}
else
{
lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1823_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18);
v___x_1824_ = l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1(v___x_1823_);
v___y_1809_ = v___y_1820_;
v___y_1810_ = v___x_1821_;
v___y_1811_ = v___y_1819_;
v___y_1812_ = v___x_1824_;
goto v___jp_1808_;
}
}
v___jp_1827_:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1830_ = lean_unsigned_to_nat(5u);
v___x_1831_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_1830_);
v___x_1832_ = l_Lean_Syntax_isNone(v___x_1831_);
if (v___x_1832_ == 0)
{
uint8_t v___x_1833_; 
v___x_1833_ = l_Lean_Syntax_matchesNull(v___x_1831_, v___x_1826_);
if (v___x_1833_ == 0)
{
lean_dec(v_stx_1807_);
lean_dec(v___x_1768_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1846_; lean_object* v___y_1847_; uint8_t v___y_1848_; 
lean_dec(v_id_1629_);
v_val_1846_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1846_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1846_, v___y_1828_, v___y_1829_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
if (v___y_1848_ == 0)
{
v_pat_1635_ = v___y_1847_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1849_; 
lean_dec(v_stx_1630_);
v_tag_1849_ = 1;
struct lean_results_1 _res = {v___y_1847_, v_tag_1849_};
return _res;
}
}
else
{
lean_object* v___y_1834_; uint8_t v___y_1835_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1828_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
if (v___y_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
v___x_1836_ = l_Lean_SourceInfo_fromRef(v___y_1834_, v___x_1833_);
lean_dec(v___y_1834_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1828_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
lean_object* v_quotContext_x3f_1839_; 
v_quotContext_x3f_1839_ = lean_ctor_get(v___y_1828_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1839_))
{
lean_object* v_val_1843_; 
v_val_1843_ = lean_ctor_get(v_quotContext_x3f_1839_, 0);
lean_inc(v_val_1843_);
v___y_1644_ = v___y_1837_;
v___y_1645_ = v___x_1836_;
v___y_1646_ = v___y_1829_;
v___y_1647_ = v___y_1828_;
v_a_1648_ = v_val_1843_;
goto v___jp_1643_;
}
else
{
lean_object* v___y_1840_; uint8_t v___y_1841_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v___y_1829_);
v___y_1840_ = _res.v0;
v___y_1841_ = _res.v1;
}
if (v___y_1841_ == 0)
{
v___y_1644_ = v___y_1837_;
v___y_1645_ = v___x_1836_;
v___y_1646_ = v___y_1829_;
v___y_1647_ = v___y_1828_;
v_a_1648_ = v___y_1840_;
goto v___jp_1643_;
}
else
{
uint8_t v_tag_1842_; 
lean_dec(v___y_1837_);
lean_dec(v___x_1836_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1842_ = 1;
struct lean_results_1 _res = {v___y_1840_, v_tag_1842_};
return _res;
}
}
}
else
{
uint8_t v_tag_1844_; 
lean_dec(v___x_1836_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1844_ = 1;
struct lean_results_1 _res = {v___y_1837_, v_tag_1844_};
return _res;
}
}
else
{
uint8_t v_tag_1845_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1845_ = 1;
struct lean_results_1 _res = {v___y_1834_, v_tag_1845_};
return _res;
}
}
}
else
{
lean_dec(v_id_x3f_1628_);
v___y_1819_ = v___y_1828_;
v___y_1820_ = v___y_1829_;
goto v___jp_1818_;
}
}
else
{
lean_dec(v___x_1831_);
lean_dec(v_id_x3f_1628_);
v___y_1819_ = v___y_1828_;
v___y_1820_ = v___y_1829_;
goto v___jp_1818_;
}
}
}
}
}
}
else
{
lean_object* v___x_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1926_ = lean_unsigned_to_nat(1u);
v___x_1927_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_1926_);
lean_inc(v___x_1927_);
v___x_1928_ = l_Lean_Syntax_matchesNull(v___x_1927_, v___x_1926_);
if (v___x_1928_ == 0)
{
lean_dec(v___x_1927_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1960_; lean_object* v___y_1961_; uint8_t v___y_1962_; 
lean_dec(v_id_1629_);
v_val_1960_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1960_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1960_, v_a_1631_, v_a_1632_);
v___y_1961_ = _res.v0;
v___y_1962_ = _res.v1;
}
if (v___y_1962_ == 0)
{
v_pat_1635_ = v___y_1961_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_1963_; 
lean_dec(v_stx_1630_);
v_tag_1963_ = 1;
struct lean_results_1 _res = {v___y_1961_, v_tag_1963_};
return _res;
}
}
else
{
lean_object* v___y_1929_; uint8_t v___y_1930_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
if (v___y_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v___x_1931_ = l_Lean_SourceInfo_fromRef(v___y_1929_, v___x_1928_);
lean_dec(v___y_1929_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
lean_object* v_a_1935_; lean_object* v_quotContext_x3f_1953_; 
v_quotContext_x3f_1953_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1953_))
{
lean_object* v_val_1957_; 
v_val_1957_ = lean_ctor_get(v_quotContext_x3f_1953_, 0);
lean_inc(v_val_1957_);
v_a_1935_ = v_val_1957_;
goto v___jp_1934_;
}
else
{
lean_object* v___y_1954_; uint8_t v___y_1955_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
if (v___y_1955_ == 0)
{
v_a_1935_ = v___y_1954_;
goto v___jp_1934_;
}
else
{
uint8_t v_tag_1956_; 
lean_dec(v___y_1932_);
lean_dec(v___x_1931_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1956_ = 1;
struct lean_results_1 _res = {v___y_1954_, v_tag_1956_};
return _res;
}
}
v___jp_1934_:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
v___x_1936_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1937_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1938_ = l_Lean_addMacroScope(v_a_1935_, v___x_1937_, v___y_1932_);
v___x_1939_ = lean_box(0);
lean_inc_n(v___x_1931_, 4);
v___x_1940_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1931_);
lean_ctor_set(v___x_1940_, 1, v___x_1936_);
lean_ctor_set(v___x_1940_, 2, v___x_1938_);
lean_ctor_set(v___x_1940_, 3, v___x_1939_);
v___x_1941_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1942_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1931_);
lean_ctor_set(v___x_1942_, 1, v___x_1941_);
v___x_1943_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1944_ = l_Lean_Syntax_node1(v___x_1931_, v___x_1943_, v_stx_1630_);
v___x_1945_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1946_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1946_, 0, v___x_1931_);
lean_ctor_set(v___x_1946_, 1, v___x_1945_);
v___x_1947_ = l_Lean_Syntax_node4(v___x_1931_, v___x_1642_, v___x_1940_, v___x_1942_, v___x_1944_, v___x_1946_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
lean_object* v___x_1950_; uint8_t v_tag_1951_; 
v___x_1950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1947_);
lean_ctor_set(v___x_1950_, 1, v___y_1948_);
v_tag_1951_ = 0;
struct lean_results_1 _res = {v___x_1950_, v_tag_1951_};
return _res;
}
else
{
uint8_t v_tag_1952_; 
lean_dec(v___x_1947_);
v_tag_1952_ = 1;
struct lean_results_1 _res = {v___y_1948_, v_tag_1952_};
return _res;
}
}
}
else
{
uint8_t v_tag_1958_; 
lean_dec(v___x_1931_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1958_ = 1;
struct lean_results_1 _res = {v___y_1932_, v_tag_1958_};
return _res;
}
}
else
{
uint8_t v_tag_1959_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1959_ = 1;
struct lean_results_1 _res = {v___y_1929_, v_tag_1959_};
return _res;
}
}
}
else
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1964_ = lean_unsigned_to_nat(3u);
v___x_1965_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_1964_);
v___x_1966_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5));
lean_inc(v___x_1965_);
v___x_1967_ = l_Lean_Syntax_isOfKind(v___x_1965_, v___x_1966_);
if (v___x_1967_ == 0)
{
lean_dec(v___x_1965_);
lean_dec(v___x_1927_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_1999_; lean_object* v___y_2000_; uint8_t v___y_2001_; 
lean_dec(v_id_1629_);
v_val_1999_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_1999_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_1999_, v_a_1631_, v_a_1632_);
v___y_2000_ = _res.v0;
v___y_2001_ = _res.v1;
}
if (v___y_2001_ == 0)
{
v_pat_1635_ = v___y_2000_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2002_; 
lean_dec(v_stx_1630_);
v_tag_2002_ = 1;
struct lean_results_1 _res = {v___y_2000_, v_tag_2002_};
return _res;
}
}
else
{
lean_object* v___y_1968_; uint8_t v___y_1969_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_1968_ = _res.v0;
v___y_1969_ = _res.v1;
}
if (v___y_1969_ == 0)
{
lean_object* v___x_1970_; lean_object* v___y_1971_; uint8_t v___y_1972_; 
v___x_1970_ = l_Lean_SourceInfo_fromRef(v___y_1968_, v___x_1689_);
lean_dec(v___y_1968_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_1971_ = _res.v0;
v___y_1972_ = _res.v1;
}
if (v___y_1972_ == 0)
{
lean_object* v_a_1974_; lean_object* v_quotContext_x3f_1992_; 
v_quotContext_x3f_1992_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1992_))
{
lean_object* v_val_1996_; 
v_val_1996_ = lean_ctor_get(v_quotContext_x3f_1992_, 0);
lean_inc(v_val_1996_);
v_a_1974_ = v_val_1996_;
goto v___jp_1973_;
}
else
{
lean_object* v___y_1993_; uint8_t v___y_1994_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_1993_ = _res.v0;
v___y_1994_ = _res.v1;
}
if (v___y_1994_ == 0)
{
v_a_1974_ = v___y_1993_;
goto v___jp_1973_;
}
else
{
uint8_t v_tag_1995_; 
lean_dec(v___y_1971_);
lean_dec(v___x_1970_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1995_ = 1;
struct lean_results_1 _res = {v___y_1993_, v_tag_1995_};
return _res;
}
}
v___jp_1973_:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___y_1987_; uint8_t v___y_1988_; 
v___x_1975_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1976_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1977_ = l_Lean_addMacroScope(v_a_1974_, v___x_1976_, v___y_1971_);
v___x_1978_ = lean_box(0);
lean_inc_n(v___x_1970_, 4);
v___x_1979_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1970_);
lean_ctor_set(v___x_1979_, 1, v___x_1975_);
lean_ctor_set(v___x_1979_, 2, v___x_1977_);
lean_ctor_set(v___x_1979_, 3, v___x_1978_);
v___x_1980_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1981_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1970_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
v___x_1982_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1983_ = l_Lean_Syntax_node1(v___x_1970_, v___x_1982_, v_stx_1630_);
v___x_1984_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1985_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1970_);
lean_ctor_set(v___x_1985_, 1, v___x_1984_);
v___x_1986_ = l_Lean_Syntax_node4(v___x_1970_, v___x_1642_, v___x_1979_, v___x_1981_, v___x_1983_, v___x_1985_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
if (v___y_1988_ == 0)
{
lean_object* v___x_1989_; uint8_t v_tag_1990_; 
v___x_1989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1986_);
lean_ctor_set(v___x_1989_, 1, v___y_1987_);
v_tag_1990_ = 0;
struct lean_results_1 _res = {v___x_1989_, v_tag_1990_};
return _res;
}
else
{
uint8_t v_tag_1991_; 
lean_dec(v___x_1986_);
v_tag_1991_ = 1;
struct lean_results_1 _res = {v___y_1987_, v_tag_1991_};
return _res;
}
}
}
else
{
uint8_t v_tag_1997_; 
lean_dec(v___x_1970_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1997_ = 1;
struct lean_results_1 _res = {v___y_1971_, v_tag_1997_};
return _res;
}
}
else
{
uint8_t v_tag_1998_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_1998_ = 1;
struct lean_results_1 _res = {v___y_1968_, v_tag_1998_};
return _res;
}
}
}
else
{
lean_object* v___x_2003_; lean_object* v_stx_2004_; lean_object* v___y_2006_; lean_object* v___y_2007_; lean_object* v___y_2008_; lean_object* v___y_2009_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___x_2023_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___x_2047_; lean_object* v___x_2048_; uint8_t v___x_2049_; 
v___x_2003_ = lean_unsigned_to_nat(0u);
v_stx_2004_ = l_Lean_Syntax_getArg(v___x_1927_, v___x_2003_);
lean_dec(v___x_1927_);
v___x_2023_ = lean_unsigned_to_nat(2u);
v___x_2047_ = lean_unsigned_to_nat(4u);
v___x_2048_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2047_);
v___x_2049_ = l_Lean_Syntax_isNone(v___x_2048_);
if (v___x_2049_ == 0)
{
uint8_t v___x_2050_; 
lean_inc(v___x_2048_);
v___x_2050_ = l_Lean_Syntax_matchesNull(v___x_2048_, v___x_2023_);
if (v___x_2050_ == 0)
{
lean_dec(v___x_2048_);
lean_dec(v_stx_2004_);
lean_dec(v___x_1965_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2082_; lean_object* v___y_2083_; uint8_t v___y_2084_; 
lean_dec(v_id_1629_);
v_val_2082_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2082_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2082_, v_a_1631_, v_a_1632_);
v___y_2083_ = _res.v0;
v___y_2084_ = _res.v1;
}
if (v___y_2084_ == 0)
{
v_pat_1635_ = v___y_2083_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2085_; 
lean_dec(v_stx_1630_);
v_tag_2085_ = 1;
struct lean_results_1 _res = {v___y_2083_, v_tag_2085_};
return _res;
}
}
else
{
lean_object* v___y_2051_; uint8_t v___y_2052_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2051_ = _res.v0;
v___y_2052_ = _res.v1;
}
if (v___y_2052_ == 0)
{
lean_object* v___x_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v___x_2053_ = l_Lean_SourceInfo_fromRef(v___y_2051_, v___x_2050_);
lean_dec(v___y_2051_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
lean_object* v_a_2057_; lean_object* v_quotContext_x3f_2075_; 
v_quotContext_x3f_2075_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2075_))
{
lean_object* v_val_2079_; 
v_val_2079_ = lean_ctor_get(v_quotContext_x3f_2075_, 0);
lean_inc(v_val_2079_);
v_a_2057_ = v_val_2079_;
goto v___jp_2056_;
}
else
{
lean_object* v___y_2076_; uint8_t v___y_2077_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
if (v___y_2077_ == 0)
{
v_a_2057_ = v___y_2076_;
goto v___jp_2056_;
}
else
{
uint8_t v_tag_2078_; 
lean_dec(v___y_2054_);
lean_dec(v___x_2053_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2078_ = 1;
struct lean_results_1 _res = {v___y_2076_, v_tag_2078_};
return _res;
}
}
v___jp_2056_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___y_2070_; uint8_t v___y_2071_; 
v___x_2058_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2059_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2060_ = l_Lean_addMacroScope(v_a_2057_, v___x_2059_, v___y_2054_);
v___x_2061_ = lean_box(0);
lean_inc_n(v___x_2053_, 4);
v___x_2062_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2062_, 0, v___x_2053_);
lean_ctor_set(v___x_2062_, 1, v___x_2058_);
lean_ctor_set(v___x_2062_, 2, v___x_2060_);
lean_ctor_set(v___x_2062_, 3, v___x_2061_);
v___x_2063_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2064_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2053_);
lean_ctor_set(v___x_2064_, 1, v___x_2063_);
v___x_2065_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2066_ = l_Lean_Syntax_node1(v___x_2053_, v___x_2065_, v_stx_1630_);
v___x_2067_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2068_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2053_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
v___x_2069_ = l_Lean_Syntax_node4(v___x_2053_, v___x_1642_, v___x_2062_, v___x_2064_, v___x_2066_, v___x_2068_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2070_ = _res.v0;
v___y_2071_ = _res.v1;
}
if (v___y_2071_ == 0)
{
lean_object* v___x_2072_; uint8_t v_tag_2073_; 
v___x_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2069_);
lean_ctor_set(v___x_2072_, 1, v___y_2070_);
v_tag_2073_ = 0;
struct lean_results_1 _res = {v___x_2072_, v_tag_2073_};
return _res;
}
else
{
uint8_t v_tag_2074_; 
lean_dec(v___x_2069_);
v_tag_2074_ = 1;
struct lean_results_1 _res = {v___y_2070_, v_tag_2074_};
return _res;
}
}
}
else
{
uint8_t v_tag_2080_; 
lean_dec(v___x_2053_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2080_ = 1;
struct lean_results_1 _res = {v___y_2054_, v_tag_2080_};
return _res;
}
}
else
{
uint8_t v_tag_2081_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2081_ = 1;
struct lean_results_1 _res = {v___y_2051_, v_tag_2081_};
return _res;
}
}
}
else
{
lean_object* v___x_2086_; uint8_t v___x_2087_; 
v___x_2086_ = l_Lean_Syntax_getArg(v___x_2048_, v___x_1926_);
lean_dec(v___x_2048_);
v___x_2087_ = l_Lean_Syntax_matchesNull(v___x_2086_, v___x_1926_);
if (v___x_2087_ == 0)
{
lean_dec(v_stx_2004_);
lean_dec(v___x_1965_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2119_; lean_object* v___y_2120_; uint8_t v___y_2121_; 
lean_dec(v_id_1629_);
v_val_2119_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2119_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2119_, v_a_1631_, v_a_1632_);
v___y_2120_ = _res.v0;
v___y_2121_ = _res.v1;
}
if (v___y_2121_ == 0)
{
v_pat_1635_ = v___y_2120_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2122_; 
lean_dec(v_stx_1630_);
v_tag_2122_ = 1;
struct lean_results_1 _res = {v___y_2120_, v_tag_2122_};
return _res;
}
}
else
{
lean_object* v___y_2088_; uint8_t v___y_2089_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
if (v___y_2089_ == 0)
{
lean_object* v___x_2090_; lean_object* v___y_2091_; uint8_t v___y_2092_; 
v___x_2090_ = l_Lean_SourceInfo_fromRef(v___y_2088_, v___x_2087_);
lean_dec(v___y_2088_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2091_ = _res.v0;
v___y_2092_ = _res.v1;
}
if (v___y_2092_ == 0)
{
lean_object* v_a_2094_; lean_object* v_quotContext_x3f_2112_; 
v_quotContext_x3f_2112_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2112_))
{
lean_object* v_val_2116_; 
v_val_2116_ = lean_ctor_get(v_quotContext_x3f_2112_, 0);
lean_inc(v_val_2116_);
v_a_2094_ = v_val_2116_;
goto v___jp_2093_;
}
else
{
lean_object* v___y_2113_; uint8_t v___y_2114_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
v_a_2094_ = v___y_2113_;
goto v___jp_2093_;
}
else
{
uint8_t v_tag_2115_; 
lean_dec(v___y_2091_);
lean_dec(v___x_2090_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2115_ = 1;
struct lean_results_1 _res = {v___y_2113_, v_tag_2115_};
return _res;
}
}
v___jp_2093_:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___y_2107_; uint8_t v___y_2108_; 
v___x_2095_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2096_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2097_ = l_Lean_addMacroScope(v_a_2094_, v___x_2096_, v___y_2091_);
v___x_2098_ = lean_box(0);
lean_inc_n(v___x_2090_, 4);
v___x_2099_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2090_);
lean_ctor_set(v___x_2099_, 1, v___x_2095_);
lean_ctor_set(v___x_2099_, 2, v___x_2097_);
lean_ctor_set(v___x_2099_, 3, v___x_2098_);
v___x_2100_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2101_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2101_, 0, v___x_2090_);
lean_ctor_set(v___x_2101_, 1, v___x_2100_);
v___x_2102_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2103_ = l_Lean_Syntax_node1(v___x_2090_, v___x_2102_, v_stx_1630_);
v___x_2104_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2105_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2090_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
v___x_2106_ = l_Lean_Syntax_node4(v___x_2090_, v___x_1642_, v___x_2099_, v___x_2101_, v___x_2103_, v___x_2105_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2107_ = _res.v0;
v___y_2108_ = _res.v1;
}
if (v___y_2108_ == 0)
{
lean_object* v___x_2109_; uint8_t v_tag_2110_; 
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2106_);
lean_ctor_set(v___x_2109_, 1, v___y_2107_);
v_tag_2110_ = 0;
struct lean_results_1 _res = {v___x_2109_, v_tag_2110_};
return _res;
}
else
{
uint8_t v_tag_2111_; 
lean_dec(v___x_2106_);
v_tag_2111_ = 1;
struct lean_results_1 _res = {v___y_2107_, v_tag_2111_};
return _res;
}
}
}
else
{
uint8_t v_tag_2117_; 
lean_dec(v___x_2090_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2117_ = 1;
struct lean_results_1 _res = {v___y_2091_, v_tag_2117_};
return _res;
}
}
else
{
uint8_t v_tag_2118_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2118_ = 1;
struct lean_results_1 _res = {v___y_2088_, v_tag_2118_};
return _res;
}
}
}
else
{
v___y_2025_ = v_a_1631_;
v___y_2026_ = v_a_1632_;
goto v___jp_2024_;
}
}
}
else
{
lean_dec(v___x_2048_);
v___y_2025_ = v_a_1631_;
v___y_2026_ = v_a_1632_;
goto v___jp_2024_;
}
v___jp_2005_:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___y_2012_; uint8_t v___y_2013_; 
v___x_2010_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13));
v___x_2011_ = lean_string_append(v___y_2009_, v___x_2010_);
lean_inc(v___y_2006_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(v___y_2006_, v_stx_2004_, v_id_1629_, v___x_2011_, v___y_2007_, v___y_2008_);
v___y_2012_ = _res.v0;
v___y_2013_ = _res.v1;
}
if (v___y_2013_ == 0)
{
v_pat_1635_ = v___y_2012_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2014_; 
lean_dec(v_stx_1630_);
v_tag_2014_ = 1;
struct lean_results_1 _res = {v___y_2012_, v_tag_2014_};
return _res;
}
}
v___jp_2015_:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2018_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__14));
v___x_2019_ = l_Lean_Syntax_isStrLit_x3f(v___x_1965_);
lean_dec(v___x_1965_);
if (!lean_is_scalar(v___x_2019_))
{
lean_object* v_val_2022_; 
v_val_2022_ = lean_ctor_get(v___x_2019_, 0);
lean_inc(v_val_2022_);
lean_dec_ref_known(v___x_2019_, 1);
v___y_2006_ = v___x_2018_;
v___y_2007_ = v___y_2016_;
v___y_2008_ = v___y_2017_;
v___y_2009_ = v_val_2022_;
goto v___jp_2005_;
}
else
{
lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2020_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__18);
v___x_2021_ = l_panic___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__1(v___x_2020_);
v___y_2006_ = v___x_2018_;
v___y_2007_ = v___y_2016_;
v___y_2008_ = v___y_2017_;
v___y_2009_ = v___x_2021_;
goto v___jp_2005_;
}
}
v___jp_2024_:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; uint8_t v___x_2029_; 
v___x_2027_ = lean_unsigned_to_nat(5u);
v___x_2028_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2027_);
v___x_2029_ = l_Lean_Syntax_isNone(v___x_2028_);
if (v___x_2029_ == 0)
{
uint8_t v___x_2030_; 
v___x_2030_ = l_Lean_Syntax_matchesNull(v___x_2028_, v___x_2023_);
if (v___x_2030_ == 0)
{
lean_dec(v_stx_2004_);
lean_dec(v___x_1965_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2043_; lean_object* v___y_2044_; uint8_t v___y_2045_; 
lean_dec(v_id_1629_);
v_val_2043_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2043_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2043_, v___y_2025_, v___y_2026_);
v___y_2044_ = _res.v0;
v___y_2045_ = _res.v1;
}
if (v___y_2045_ == 0)
{
v_pat_1635_ = v___y_2044_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2046_; 
lean_dec(v_stx_1630_);
v_tag_2046_ = 1;
struct lean_results_1 _res = {v___y_2044_, v_tag_2046_};
return _res;
}
}
else
{
lean_object* v___y_2031_; uint8_t v___y_2032_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2025_);
v___y_2031_ = _res.v0;
v___y_2032_ = _res.v1;
}
if (v___y_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v___y_2034_; uint8_t v___y_2035_; 
v___x_2033_ = l_Lean_SourceInfo_fromRef(v___y_2031_, v___x_2030_);
lean_dec(v___y_2031_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_2025_);
v___y_2034_ = _res.v0;
v___y_2035_ = _res.v1;
}
if (v___y_2035_ == 0)
{
lean_object* v_quotContext_x3f_2036_; 
v_quotContext_x3f_2036_ = lean_ctor_get(v___y_2025_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2036_))
{
lean_object* v_val_2040_; 
v_val_2040_ = lean_ctor_get(v_quotContext_x3f_2036_, 0);
lean_inc(v_val_2040_);
v___y_1667_ = v___y_2026_;
v___y_1668_ = v___x_2033_;
v___y_1669_ = v___y_2025_;
v___y_1670_ = v___y_2034_;
v_a_1671_ = v_val_2040_;
goto v___jp_1666_;
}
else
{
lean_object* v___y_2037_; uint8_t v___y_2038_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v___y_2026_);
v___y_2037_ = _res.v0;
v___y_2038_ = _res.v1;
}
if (v___y_2038_ == 0)
{
v___y_1667_ = v___y_2026_;
v___y_1668_ = v___x_2033_;
v___y_1669_ = v___y_2025_;
v___y_1670_ = v___y_2034_;
v_a_1671_ = v___y_2037_;
goto v___jp_1666_;
}
else
{
uint8_t v_tag_2039_; 
lean_dec(v___y_2034_);
lean_dec(v___x_2033_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2039_ = 1;
struct lean_results_1 _res = {v___y_2037_, v_tag_2039_};
return _res;
}
}
}
else
{
uint8_t v_tag_2041_; 
lean_dec(v___x_2033_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2041_ = 1;
struct lean_results_1 _res = {v___y_2034_, v_tag_2041_};
return _res;
}
}
else
{
uint8_t v_tag_2042_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2042_ = 1;
struct lean_results_1 _res = {v___y_2031_, v_tag_2042_};
return _res;
}
}
}
else
{
lean_dec(v_id_x3f_1628_);
v___y_2016_ = v___y_2025_;
v___y_2017_ = v___y_2026_;
goto v___jp_2015_;
}
}
else
{
lean_dec(v___x_2028_);
lean_dec(v_id_x3f_1628_);
v___y_2016_ = v___y_2025_;
v___y_2017_ = v___y_2026_;
goto v___jp_2015_;
}
}
}
}
}
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; uint8_t v___x_2126_; 
v___x_2123_ = lean_unsigned_to_nat(0u);
v___x_2124_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2123_);
v___x_2125_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__20));
v___x_2126_ = l_Lean_Syntax_matchesIdent(v___x_2124_, v___x_2125_);
if (v___x_2126_ == 0)
{
lean_object* v___x_2127_; uint8_t v___x_2128_; 
v___x_2127_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__22));
v___x_2128_ = l_Lean_Syntax_matchesIdent(v___x_2124_, v___x_2127_);
if (v___x_2128_ == 0)
{
lean_object* v___x_2129_; uint8_t v___x_2130_; 
v___x_2129_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__24));
v___x_2130_ = l_Lean_Syntax_matchesIdent(v___x_2124_, v___x_2129_);
if (v___x_2130_ == 0)
{
lean_object* v___x_2131_; uint8_t v___x_2132_; 
v___x_2131_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__26));
v___x_2132_ = l_Lean_Syntax_matchesIdent(v___x_2124_, v___x_2131_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2133_; uint8_t v___x_2134_; 
v___x_2133_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__28));
v___x_2134_ = l_Lean_Syntax_matchesIdent(v___x_2124_, v___x_2133_);
lean_dec(v___x_2124_);
if (v___x_2134_ == 0)
{
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2166_; lean_object* v___y_2167_; uint8_t v___y_2168_; 
lean_dec(v_id_1629_);
v_val_2166_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2166_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2166_, v_a_1631_, v_a_1632_);
v___y_2167_ = _res.v0;
v___y_2168_ = _res.v1;
}
if (v___y_2168_ == 0)
{
v_pat_1635_ = v___y_2167_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2169_; 
lean_dec(v_stx_1630_);
v_tag_2169_ = 1;
struct lean_results_1 _res = {v___y_2167_, v_tag_2169_};
return _res;
}
}
else
{
lean_object* v___y_2135_; uint8_t v___y_2136_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2135_ = _res.v0;
v___y_2136_ = _res.v1;
}
if (v___y_2136_ == 0)
{
lean_object* v___x_2137_; lean_object* v___y_2138_; uint8_t v___y_2139_; 
v___x_2137_ = l_Lean_SourceInfo_fromRef(v___y_2135_, v___x_2134_);
lean_dec(v___y_2135_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2138_ = _res.v0;
v___y_2139_ = _res.v1;
}
if (v___y_2139_ == 0)
{
lean_object* v_a_2141_; lean_object* v_quotContext_x3f_2159_; 
v_quotContext_x3f_2159_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2159_))
{
lean_object* v_val_2163_; 
v_val_2163_ = lean_ctor_get(v_quotContext_x3f_2159_, 0);
lean_inc(v_val_2163_);
v_a_2141_ = v_val_2163_;
goto v___jp_2140_;
}
else
{
lean_object* v___y_2160_; uint8_t v___y_2161_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
if (v___y_2161_ == 0)
{
v_a_2141_ = v___y_2160_;
goto v___jp_2140_;
}
else
{
uint8_t v_tag_2162_; 
lean_dec(v___y_2138_);
lean_dec(v___x_2137_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2162_ = 1;
struct lean_results_1 _res = {v___y_2160_, v_tag_2162_};
return _res;
}
}
v___jp_2140_:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___y_2154_; uint8_t v___y_2155_; 
v___x_2142_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2143_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2144_ = l_Lean_addMacroScope(v_a_2141_, v___x_2143_, v___y_2138_);
v___x_2145_ = lean_box(0);
lean_inc_n(v___x_2137_, 4);
v___x_2146_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2137_);
lean_ctor_set(v___x_2146_, 1, v___x_2142_);
lean_ctor_set(v___x_2146_, 2, v___x_2144_);
lean_ctor_set(v___x_2146_, 3, v___x_2145_);
v___x_2147_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2148_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2137_);
lean_ctor_set(v___x_2148_, 1, v___x_2147_);
v___x_2149_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2150_ = l_Lean_Syntax_node1(v___x_2137_, v___x_2149_, v_stx_1630_);
v___x_2151_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2152_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2137_);
lean_ctor_set(v___x_2152_, 1, v___x_2151_);
v___x_2153_ = l_Lean_Syntax_node4(v___x_2137_, v___x_1642_, v___x_2146_, v___x_2148_, v___x_2150_, v___x_2152_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
if (v___y_2155_ == 0)
{
lean_object* v___x_2156_; uint8_t v_tag_2157_; 
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2153_);
lean_ctor_set(v___x_2156_, 1, v___y_2154_);
v_tag_2157_ = 0;
struct lean_results_1 _res = {v___x_2156_, v_tag_2157_};
return _res;
}
else
{
uint8_t v_tag_2158_; 
lean_dec(v___x_2153_);
v_tag_2158_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2158_};
return _res;
}
}
}
else
{
uint8_t v_tag_2164_; 
lean_dec(v___x_2137_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2164_ = 1;
struct lean_results_1 _res = {v___y_2138_, v_tag_2164_};
return _res;
}
}
else
{
uint8_t v_tag_2165_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2165_ = 1;
struct lean_results_1 _res = {v___y_2135_, v_tag_2165_};
return _res;
}
}
}
else
{
lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; uint8_t v___x_2173_; 
v___x_2170_ = lean_unsigned_to_nat(1u);
v___x_2171_ = lean_unsigned_to_nat(2u);
v___x_2172_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2171_);
lean_inc(v___x_2172_);
v___x_2173_ = l_Lean_Syntax_matchesNull(v___x_2172_, v___x_2170_);
if (v___x_2173_ == 0)
{
lean_dec(v___x_2172_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2205_; lean_object* v___y_2206_; uint8_t v___y_2207_; 
lean_dec(v_id_1629_);
v_val_2205_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2205_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2205_, v_a_1631_, v_a_1632_);
v___y_2206_ = _res.v0;
v___y_2207_ = _res.v1;
}
if (v___y_2207_ == 0)
{
v_pat_1635_ = v___y_2206_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2208_; 
lean_dec(v_stx_1630_);
v_tag_2208_ = 1;
struct lean_results_1 _res = {v___y_2206_, v_tag_2208_};
return _res;
}
}
else
{
lean_object* v___y_2174_; uint8_t v___y_2175_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
if (v___y_2175_ == 0)
{
lean_object* v___x_2176_; lean_object* v___y_2177_; uint8_t v___y_2178_; 
v___x_2176_ = l_Lean_SourceInfo_fromRef(v___y_2174_, v___x_2173_);
lean_dec(v___y_2174_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2177_ = _res.v0;
v___y_2178_ = _res.v1;
}
if (v___y_2178_ == 0)
{
lean_object* v_a_2180_; lean_object* v_quotContext_x3f_2198_; 
v_quotContext_x3f_2198_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2198_))
{
lean_object* v_val_2202_; 
v_val_2202_ = lean_ctor_get(v_quotContext_x3f_2198_, 0);
lean_inc(v_val_2202_);
v_a_2180_ = v_val_2202_;
goto v___jp_2179_;
}
else
{
lean_object* v___y_2199_; uint8_t v___y_2200_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2199_ = _res.v0;
v___y_2200_ = _res.v1;
}
if (v___y_2200_ == 0)
{
v_a_2180_ = v___y_2199_;
goto v___jp_2179_;
}
else
{
uint8_t v_tag_2201_; 
lean_dec(v___y_2177_);
lean_dec(v___x_2176_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2199_, v_tag_2201_};
return _res;
}
}
v___jp_2179_:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___y_2193_; uint8_t v___y_2194_; 
v___x_2181_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2182_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2183_ = l_Lean_addMacroScope(v_a_2180_, v___x_2182_, v___y_2177_);
v___x_2184_ = lean_box(0);
lean_inc_n(v___x_2176_, 4);
v___x_2185_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2176_);
lean_ctor_set(v___x_2185_, 1, v___x_2181_);
lean_ctor_set(v___x_2185_, 2, v___x_2183_);
lean_ctor_set(v___x_2185_, 3, v___x_2184_);
v___x_2186_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2187_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2187_, 0, v___x_2176_);
lean_ctor_set(v___x_2187_, 1, v___x_2186_);
v___x_2188_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2189_ = l_Lean_Syntax_node1(v___x_2176_, v___x_2188_, v_stx_1630_);
v___x_2190_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2191_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2191_, 0, v___x_2176_);
lean_ctor_set(v___x_2191_, 1, v___x_2190_);
v___x_2192_ = l_Lean_Syntax_node4(v___x_2176_, v___x_1642_, v___x_2185_, v___x_2187_, v___x_2189_, v___x_2191_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2193_ = _res.v0;
v___y_2194_ = _res.v1;
}
if (v___y_2194_ == 0)
{
lean_object* v___x_2195_; uint8_t v_tag_2196_; 
v___x_2195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2192_);
lean_ctor_set(v___x_2195_, 1, v___y_2193_);
v_tag_2196_ = 0;
struct lean_results_1 _res = {v___x_2195_, v_tag_2196_};
return _res;
}
else
{
uint8_t v_tag_2197_; 
lean_dec(v___x_2192_);
v_tag_2197_ = 1;
struct lean_results_1 _res = {v___y_2193_, v_tag_2197_};
return _res;
}
}
}
else
{
uint8_t v_tag_2203_; 
lean_dec(v___x_2176_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2203_ = 1;
struct lean_results_1 _res = {v___y_2177_, v_tag_2203_};
return _res;
}
}
else
{
uint8_t v_tag_2204_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2204_ = 1;
struct lean_results_1 _res = {v___y_2174_, v_tag_2204_};
return _res;
}
}
}
else
{
lean_object* v_stx_2209_; lean_object* v___y_2210_; uint8_t v___y_2211_; 
lean_dec(v_stx_1630_);
v_stx_2209_ = l_Lean_Syntax_getArg(v___x_2172_, v___x_2123_);
lean_dec(v___x_2172_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat(v_id_x3f_1628_, v_id_1629_, v_stx_2209_, v_a_1631_, v_a_1632_);
v___y_2210_ = _res.v0;
v___y_2211_ = _res.v1;
}
if (v___y_2211_ == 0)
{
lean_object* v_fst_2212_; lean_object* v_snd_2213_; lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2246_; 
v_fst_2212_ = lean_ctor_get(v___y_2210_, 0);
v_snd_2213_ = lean_ctor_get(v___y_2210_, 1);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___y_2210_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2215_ = v___y_2210_;
v_isShared_2216_ = v_isSharedCheck_2246_;
goto v_resetjp_2214_;
}
else
{
lean_inc(v_snd_2213_);
lean_inc(v_fst_2212_);
lean_dec(v___y_2210_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2246_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v___y_2217_; uint8_t v___y_2218_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
lean_object* v___x_2219_; lean_object* v___y_2220_; uint8_t v___y_2221_; 
v___x_2219_ = l_Lean_SourceInfo_fromRef(v___y_2217_, v___x_2132_);
lean_dec(v___y_2217_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
if (v___y_2221_ == 0)
{
lean_object* v_a_2223_; lean_object* v_quotContext_x3f_2239_; 
v_quotContext_x3f_2239_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2239_))
{
lean_object* v_val_2243_; 
v_val_2243_ = lean_ctor_get(v_quotContext_x3f_2239_, 0);
lean_inc(v_val_2243_);
v_a_2223_ = v_val_2243_;
goto v___jp_2222_;
}
else
{
lean_object* v___y_2240_; uint8_t v___y_2241_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2240_ = _res.v0;
v___y_2241_ = _res.v1;
}
if (v___y_2241_ == 0)
{
v_a_2223_ = v___y_2240_;
goto v___jp_2222_;
}
else
{
uint8_t v_tag_2242_; 
lean_dec(v___y_2220_);
lean_dec(v___x_2219_);
lean_del_object(v___x_2215_);
lean_dec(v_snd_2213_);
lean_dec(v_fst_2212_);
v_tag_2242_ = 1;
struct lean_results_1 _res = {v___y_2240_, v_tag_2242_};
return _res;
}
}
v___jp_2222_:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2224_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__29, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__29_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__29);
v___x_2225_ = l_Lean_addMacroScope(v_a_2223_, v___x_2133_, v___y_2220_);
v___x_2226_ = lean_box(0);
lean_inc_n(v___x_2219_, 4);
v___x_2227_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2219_);
lean_ctor_set(v___x_2227_, 1, v___x_2224_);
lean_ctor_set(v___x_2227_, 2, v___x_2225_);
lean_ctor_set(v___x_2227_, 3, v___x_2226_);
v___x_2228_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2229_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2219_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
v___x_2230_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
v___x_2231_ = l_Lean_Syntax_node1(v___x_2219_, v___x_2230_, v_fst_2212_);
v___x_2232_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2233_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2219_);
lean_ctor_set(v___x_2233_, 1, v___x_2232_);
v___x_2234_ = l_Lean_Syntax_node4(v___x_2219_, v___x_1642_, v___x_2227_, v___x_2229_, v___x_2231_, v___x_2233_);
if (v_isShared_2216_ == 0)
{
lean_ctor_set(v___x_2215_, 0, v___x_2234_);
v___x_2236_ = v___x_2215_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2238_, 1, v_snd_2213_);
v___x_2236_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
uint8_t v_tag_2237_; 
v_tag_2237_ = 0;
struct lean_results_1 _res = {v___x_2236_, v_tag_2237_};
return _res;
}
}
}
else
{
uint8_t v_tag_2244_; 
lean_dec(v___x_2219_);
lean_del_object(v___x_2215_);
lean_dec(v_snd_2213_);
lean_dec(v_fst_2212_);
v_tag_2244_ = 1;
struct lean_results_1 _res = {v___y_2220_, v_tag_2244_};
return _res;
}
}
else
{
uint8_t v_tag_2245_; 
lean_del_object(v___x_2215_);
lean_dec(v_snd_2213_);
lean_dec(v_fst_2212_);
v_tag_2245_ = 1;
struct lean_results_1 _res = {v___y_2217_, v_tag_2245_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2210_, v___y_2211_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; uint8_t v___x_2250_; 
lean_dec(v___x_2124_);
v___x_2247_ = lean_unsigned_to_nat(1u);
v___x_2248_ = lean_unsigned_to_nat(2u);
v___x_2249_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2248_);
lean_inc(v___x_2249_);
v___x_2250_ = l_Lean_Syntax_matchesNull(v___x_2249_, v___x_2247_);
if (v___x_2250_ == 0)
{
lean_dec(v___x_2249_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2282_; lean_object* v___y_2283_; uint8_t v___y_2284_; 
lean_dec(v_id_1629_);
v_val_2282_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2282_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2282_, v_a_1631_, v_a_1632_);
v___y_2283_ = _res.v0;
v___y_2284_ = _res.v1;
}
if (v___y_2284_ == 0)
{
v_pat_1635_ = v___y_2283_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2285_; 
lean_dec(v_stx_1630_);
v_tag_2285_ = 1;
struct lean_results_1 _res = {v___y_2283_, v_tag_2285_};
return _res;
}
}
else
{
lean_object* v___y_2251_; uint8_t v___y_2252_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2251_ = _res.v0;
v___y_2252_ = _res.v1;
}
if (v___y_2252_ == 0)
{
lean_object* v___x_2253_; lean_object* v___y_2254_; uint8_t v___y_2255_; 
v___x_2253_ = l_Lean_SourceInfo_fromRef(v___y_2251_, v___x_2250_);
lean_dec(v___y_2251_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2254_ = _res.v0;
v___y_2255_ = _res.v1;
}
if (v___y_2255_ == 0)
{
lean_object* v_a_2257_; lean_object* v_quotContext_x3f_2275_; 
v_quotContext_x3f_2275_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2275_))
{
lean_object* v_val_2279_; 
v_val_2279_ = lean_ctor_get(v_quotContext_x3f_2275_, 0);
lean_inc(v_val_2279_);
v_a_2257_ = v_val_2279_;
goto v___jp_2256_;
}
else
{
lean_object* v___y_2276_; uint8_t v___y_2277_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2276_ = _res.v0;
v___y_2277_ = _res.v1;
}
if (v___y_2277_ == 0)
{
v_a_2257_ = v___y_2276_;
goto v___jp_2256_;
}
else
{
uint8_t v_tag_2278_; 
lean_dec(v___y_2254_);
lean_dec(v___x_2253_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2278_ = 1;
struct lean_results_1 _res = {v___y_2276_, v_tag_2278_};
return _res;
}
}
v___jp_2256_:
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; 
v___x_2258_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2259_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2260_ = l_Lean_addMacroScope(v_a_2257_, v___x_2259_, v___y_2254_);
v___x_2261_ = lean_box(0);
lean_inc_n(v___x_2253_, 4);
v___x_2262_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2253_);
lean_ctor_set(v___x_2262_, 1, v___x_2258_);
lean_ctor_set(v___x_2262_, 2, v___x_2260_);
lean_ctor_set(v___x_2262_, 3, v___x_2261_);
v___x_2263_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2264_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2264_, 0, v___x_2253_);
lean_ctor_set(v___x_2264_, 1, v___x_2263_);
v___x_2265_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2266_ = l_Lean_Syntax_node1(v___x_2253_, v___x_2265_, v_stx_1630_);
v___x_2267_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2268_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2253_);
lean_ctor_set(v___x_2268_, 1, v___x_2267_);
v___x_2269_ = l_Lean_Syntax_node4(v___x_2253_, v___x_1642_, v___x_2262_, v___x_2264_, v___x_2266_, v___x_2268_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
if (v___y_2271_ == 0)
{
lean_object* v___x_2272_; uint8_t v_tag_2273_; 
v___x_2272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2272_, 0, v___x_2269_);
lean_ctor_set(v___x_2272_, 1, v___y_2270_);
v_tag_2273_ = 0;
struct lean_results_1 _res = {v___x_2272_, v_tag_2273_};
return _res;
}
else
{
uint8_t v_tag_2274_; 
lean_dec(v___x_2269_);
v_tag_2274_ = 1;
struct lean_results_1 _res = {v___y_2270_, v_tag_2274_};
return _res;
}
}
}
else
{
uint8_t v_tag_2280_; 
lean_dec(v___x_2253_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2280_ = 1;
struct lean_results_1 _res = {v___y_2254_, v_tag_2280_};
return _res;
}
}
else
{
uint8_t v_tag_2281_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2281_ = 1;
struct lean_results_1 _res = {v___y_2251_, v_tag_2281_};
return _res;
}
}
}
else
{
lean_object* v___x_2286_; lean_object* v___x_2287_; uint8_t v___x_2288_; 
v___x_2286_ = l_Lean_Syntax_getArg(v___x_2249_, v___x_2123_);
lean_dec(v___x_2249_);
v___x_2287_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__4));
lean_inc(v___x_2286_);
v___x_2288_ = l_Lean_Syntax_isOfKind(v___x_2286_, v___x_2287_);
if (v___x_2288_ == 0)
{
lean_dec(v___x_2286_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
lean_dec(v_id_1629_);
v_val_2320_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2320_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2320_, v_a_1631_, v_a_1632_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
v_pat_1635_ = v___y_2321_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2323_; 
lean_dec(v_stx_1630_);
v_tag_2323_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2323_};
return _res;
}
}
else
{
lean_object* v___y_2289_; uint8_t v___y_2290_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2289_ = _res.v0;
v___y_2290_ = _res.v1;
}
if (v___y_2290_ == 0)
{
lean_object* v___x_2291_; lean_object* v___y_2292_; uint8_t v___y_2293_; 
v___x_2291_ = l_Lean_SourceInfo_fromRef(v___y_2289_, v___x_2288_);
lean_dec(v___y_2289_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2292_ = _res.v0;
v___y_2293_ = _res.v1;
}
if (v___y_2293_ == 0)
{
lean_object* v_a_2295_; lean_object* v_quotContext_x3f_2313_; 
v_quotContext_x3f_2313_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2313_))
{
lean_object* v_val_2317_; 
v_val_2317_ = lean_ctor_get(v_quotContext_x3f_2313_, 0);
lean_inc(v_val_2317_);
v_a_2295_ = v_val_2317_;
goto v___jp_2294_;
}
else
{
lean_object* v___y_2314_; uint8_t v___y_2315_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2314_ = _res.v0;
v___y_2315_ = _res.v1;
}
if (v___y_2315_ == 0)
{
v_a_2295_ = v___y_2314_;
goto v___jp_2294_;
}
else
{
uint8_t v_tag_2316_; 
lean_dec(v___y_2292_);
lean_dec(v___x_2291_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2316_ = 1;
struct lean_results_1 _res = {v___y_2314_, v_tag_2316_};
return _res;
}
}
v___jp_2294_:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___y_2308_; uint8_t v___y_2309_; 
v___x_2296_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2297_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2298_ = l_Lean_addMacroScope(v_a_2295_, v___x_2297_, v___y_2292_);
v___x_2299_ = lean_box(0);
lean_inc_n(v___x_2291_, 4);
v___x_2300_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2300_, 0, v___x_2291_);
lean_ctor_set(v___x_2300_, 1, v___x_2296_);
lean_ctor_set(v___x_2300_, 2, v___x_2298_);
lean_ctor_set(v___x_2300_, 3, v___x_2299_);
v___x_2301_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2302_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2291_);
lean_ctor_set(v___x_2302_, 1, v___x_2301_);
v___x_2303_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2304_ = l_Lean_Syntax_node1(v___x_2291_, v___x_2303_, v_stx_1630_);
v___x_2305_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2306_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2291_);
lean_ctor_set(v___x_2306_, 1, v___x_2305_);
v___x_2307_ = l_Lean_Syntax_node4(v___x_2291_, v___x_1642_, v___x_2300_, v___x_2302_, v___x_2304_, v___x_2306_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2308_ = _res.v0;
v___y_2309_ = _res.v1;
}
if (v___y_2309_ == 0)
{
lean_object* v___x_2310_; uint8_t v_tag_2311_; 
v___x_2310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2307_);
lean_ctor_set(v___x_2310_, 1, v___y_2308_);
v_tag_2311_ = 0;
struct lean_results_1 _res = {v___x_2310_, v_tag_2311_};
return _res;
}
else
{
uint8_t v_tag_2312_; 
lean_dec(v___x_2307_);
v_tag_2312_ = 1;
struct lean_results_1 _res = {v___y_2308_, v_tag_2312_};
return _res;
}
}
}
else
{
uint8_t v_tag_2318_; 
lean_dec(v___x_2291_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2318_ = 1;
struct lean_results_1 _res = {v___y_2292_, v_tag_2318_};
return _res;
}
}
else
{
uint8_t v_tag_2319_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2319_ = 1;
struct lean_results_1 _res = {v___y_2289_, v_tag_2319_};
return _res;
}
}
}
else
{
lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v___x_2326_; 
v___x_2324_ = l_Lean_Syntax_getArg(v___x_2286_, v___x_2123_);
v___x_2325_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__31));
v___x_2326_ = l_Lean_Syntax_matchesIdent(v___x_2324_, v___x_2325_);
lean_dec(v___x_2324_);
if (v___x_2326_ == 0)
{
lean_dec(v___x_2286_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; 
lean_dec(v_id_1629_);
v_val_2358_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2358_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2358_, v_a_1631_, v_a_1632_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
v_pat_1635_ = v___y_2359_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2361_; 
lean_dec(v_stx_1630_);
v_tag_2361_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2361_};
return _res;
}
}
else
{
lean_object* v___y_2327_; uint8_t v___y_2328_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2327_ = _res.v0;
v___y_2328_ = _res.v1;
}
if (v___y_2328_ == 0)
{
lean_object* v___x_2329_; lean_object* v___y_2330_; uint8_t v___y_2331_; 
v___x_2329_ = l_Lean_SourceInfo_fromRef(v___y_2327_, v___x_2326_);
lean_dec(v___y_2327_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2330_ = _res.v0;
v___y_2331_ = _res.v1;
}
if (v___y_2331_ == 0)
{
lean_object* v_a_2333_; lean_object* v_quotContext_x3f_2351_; 
v_quotContext_x3f_2351_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2351_))
{
lean_object* v_val_2355_; 
v_val_2355_ = lean_ctor_get(v_quotContext_x3f_2351_, 0);
lean_inc(v_val_2355_);
v_a_2333_ = v_val_2355_;
goto v___jp_2332_;
}
else
{
lean_object* v___y_2352_; uint8_t v___y_2353_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2352_ = _res.v0;
v___y_2353_ = _res.v1;
}
if (v___y_2353_ == 0)
{
v_a_2333_ = v___y_2352_;
goto v___jp_2332_;
}
else
{
uint8_t v_tag_2354_; 
lean_dec(v___y_2330_);
lean_dec(v___x_2329_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2354_ = 1;
struct lean_results_1 _res = {v___y_2352_, v_tag_2354_};
return _res;
}
}
v___jp_2332_:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; 
v___x_2334_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2335_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2336_ = l_Lean_addMacroScope(v_a_2333_, v___x_2335_, v___y_2330_);
v___x_2337_ = lean_box(0);
lean_inc_n(v___x_2329_, 4);
v___x_2338_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2338_, 0, v___x_2329_);
lean_ctor_set(v___x_2338_, 1, v___x_2334_);
lean_ctor_set(v___x_2338_, 2, v___x_2336_);
lean_ctor_set(v___x_2338_, 3, v___x_2337_);
v___x_2339_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2340_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2329_);
lean_ctor_set(v___x_2340_, 1, v___x_2339_);
v___x_2341_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2342_ = l_Lean_Syntax_node1(v___x_2329_, v___x_2341_, v_stx_1630_);
v___x_2343_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2344_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2329_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
v___x_2345_ = l_Lean_Syntax_node4(v___x_2329_, v___x_1642_, v___x_2338_, v___x_2340_, v___x_2342_, v___x_2344_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2346_ = _res.v0;
v___y_2347_ = _res.v1;
}
if (v___y_2347_ == 0)
{
lean_object* v___x_2348_; uint8_t v_tag_2349_; 
v___x_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2348_, 0, v___x_2345_);
lean_ctor_set(v___x_2348_, 1, v___y_2346_);
v_tag_2349_ = 0;
struct lean_results_1 _res = {v___x_2348_, v_tag_2349_};
return _res;
}
else
{
uint8_t v_tag_2350_; 
lean_dec(v___x_2345_);
v_tag_2350_ = 1;
struct lean_results_1 _res = {v___y_2346_, v_tag_2350_};
return _res;
}
}
}
else
{
uint8_t v_tag_2356_; 
lean_dec(v___x_2329_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2356_ = 1;
struct lean_results_1 _res = {v___y_2330_, v_tag_2356_};
return _res;
}
}
else
{
uint8_t v_tag_2357_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2357_ = 1;
struct lean_results_1 _res = {v___y_2327_, v_tag_2357_};
return _res;
}
}
}
else
{
lean_object* v___x_2362_; uint8_t v___x_2363_; 
v___x_2362_ = l_Lean_Syntax_getArg(v___x_2286_, v___x_2247_);
lean_dec(v___x_2286_);
v___x_2363_ = l_Lean_Syntax_matchesNull(v___x_2362_, v___x_2123_);
if (v___x_2363_ == 0)
{
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2395_; lean_object* v___y_2396_; uint8_t v___y_2397_; 
lean_dec(v_id_1629_);
v_val_2395_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2395_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2395_, v_a_1631_, v_a_1632_);
v___y_2396_ = _res.v0;
v___y_2397_ = _res.v1;
}
if (v___y_2397_ == 0)
{
v_pat_1635_ = v___y_2396_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2398_; 
lean_dec(v_stx_1630_);
v_tag_2398_ = 1;
struct lean_results_1 _res = {v___y_2396_, v_tag_2398_};
return _res;
}
}
else
{
lean_object* v___y_2364_; uint8_t v___y_2365_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2364_ = _res.v0;
v___y_2365_ = _res.v1;
}
if (v___y_2365_ == 0)
{
lean_object* v___x_2366_; lean_object* v___y_2367_; uint8_t v___y_2368_; 
v___x_2366_ = l_Lean_SourceInfo_fromRef(v___y_2364_, v___x_2363_);
lean_dec(v___y_2364_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2367_ = _res.v0;
v___y_2368_ = _res.v1;
}
if (v___y_2368_ == 0)
{
lean_object* v_a_2370_; lean_object* v_quotContext_x3f_2388_; 
v_quotContext_x3f_2388_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2388_))
{
lean_object* v_val_2392_; 
v_val_2392_ = lean_ctor_get(v_quotContext_x3f_2388_, 0);
lean_inc(v_val_2392_);
v_a_2370_ = v_val_2392_;
goto v___jp_2369_;
}
else
{
lean_object* v___y_2389_; uint8_t v___y_2390_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
if (v___y_2390_ == 0)
{
v_a_2370_ = v___y_2389_;
goto v___jp_2369_;
}
else
{
uint8_t v_tag_2391_; 
lean_dec(v___y_2367_);
lean_dec(v___x_2366_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2391_ = 1;
struct lean_results_1 _res = {v___y_2389_, v_tag_2391_};
return _res;
}
}
v___jp_2369_:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___y_2383_; uint8_t v___y_2384_; 
v___x_2371_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2372_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2373_ = l_Lean_addMacroScope(v_a_2370_, v___x_2372_, v___y_2367_);
v___x_2374_ = lean_box(0);
lean_inc_n(v___x_2366_, 4);
v___x_2375_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2375_, 0, v___x_2366_);
lean_ctor_set(v___x_2375_, 1, v___x_2371_);
lean_ctor_set(v___x_2375_, 2, v___x_2373_);
lean_ctor_set(v___x_2375_, 3, v___x_2374_);
v___x_2376_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2377_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2366_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
v___x_2378_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2379_ = l_Lean_Syntax_node1(v___x_2366_, v___x_2378_, v_stx_1630_);
v___x_2380_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2381_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2366_);
lean_ctor_set(v___x_2381_, 1, v___x_2380_);
v___x_2382_ = l_Lean_Syntax_node4(v___x_2366_, v___x_1642_, v___x_2375_, v___x_2377_, v___x_2379_, v___x_2381_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
if (v___y_2384_ == 0)
{
lean_object* v___x_2385_; uint8_t v_tag_2386_; 
v___x_2385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2382_);
lean_ctor_set(v___x_2385_, 1, v___y_2383_);
v_tag_2386_ = 0;
struct lean_results_1 _res = {v___x_2385_, v_tag_2386_};
return _res;
}
else
{
uint8_t v_tag_2387_; 
lean_dec(v___x_2382_);
v_tag_2387_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2387_};
return _res;
}
}
}
else
{
uint8_t v_tag_2393_; 
lean_dec(v___x_2366_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2393_ = 1;
struct lean_results_1 _res = {v___y_2367_, v_tag_2393_};
return _res;
}
}
else
{
uint8_t v_tag_2394_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2364_, v_tag_2394_};
return _res;
}
}
}
else
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
lean_dec(v_id_x3f_1628_);
v___x_2399_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__33));
v___x_2400_ = lean_box(0);
v___x_2401_ = l_Lean_Syntax_mkAntiquotNode(v___x_2399_, v_id_1629_, v___x_2123_, v___x_2400_, v___x_2130_);
v_pat_1635_ = v___x_2401_;
goto v___jp_1634_;
}
}
}
}
}
}
else
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; uint8_t v___x_2405_; 
lean_dec(v___x_2124_);
v___x_2402_ = lean_unsigned_to_nat(1u);
v___x_2403_ = lean_unsigned_to_nat(2u);
v___x_2404_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2403_);
lean_inc(v___x_2404_);
v___x_2405_ = l_Lean_Syntax_matchesNull(v___x_2404_, v___x_2402_);
if (v___x_2405_ == 0)
{
lean_dec(v___x_2404_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; 
lean_dec(v_id_1629_);
v_val_2437_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2437_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2437_, v_a_1631_, v_a_1632_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
if (v___y_2439_ == 0)
{
v_pat_1635_ = v___y_2438_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2440_; 
lean_dec(v_stx_1630_);
v_tag_2440_ = 1;
struct lean_results_1 _res = {v___y_2438_, v_tag_2440_};
return _res;
}
}
else
{
lean_object* v___y_2406_; uint8_t v___y_2407_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
lean_object* v___x_2408_; lean_object* v___y_2409_; uint8_t v___y_2410_; 
v___x_2408_ = l_Lean_SourceInfo_fromRef(v___y_2406_, v___x_2405_);
lean_dec(v___y_2406_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
lean_object* v_a_2412_; lean_object* v_quotContext_x3f_2430_; 
v_quotContext_x3f_2430_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2430_))
{
lean_object* v_val_2434_; 
v_val_2434_ = lean_ctor_get(v_quotContext_x3f_2430_, 0);
lean_inc(v_val_2434_);
v_a_2412_ = v_val_2434_;
goto v___jp_2411_;
}
else
{
lean_object* v___y_2431_; uint8_t v___y_2432_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
if (v___y_2432_ == 0)
{
v_a_2412_ = v___y_2431_;
goto v___jp_2411_;
}
else
{
uint8_t v_tag_2433_; 
lean_dec(v___y_2409_);
lean_dec(v___x_2408_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2433_ = 1;
struct lean_results_1 _res = {v___y_2431_, v_tag_2433_};
return _res;
}
}
v___jp_2411_:
{
lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___y_2425_; uint8_t v___y_2426_; 
v___x_2413_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2414_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2415_ = l_Lean_addMacroScope(v_a_2412_, v___x_2414_, v___y_2409_);
v___x_2416_ = lean_box(0);
lean_inc_n(v___x_2408_, 4);
v___x_2417_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2408_);
lean_ctor_set(v___x_2417_, 1, v___x_2413_);
lean_ctor_set(v___x_2417_, 2, v___x_2415_);
lean_ctor_set(v___x_2417_, 3, v___x_2416_);
v___x_2418_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2419_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2408_);
lean_ctor_set(v___x_2419_, 1, v___x_2418_);
v___x_2420_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2421_ = l_Lean_Syntax_node1(v___x_2408_, v___x_2420_, v_stx_1630_);
v___x_2422_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2423_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2423_, 0, v___x_2408_);
lean_ctor_set(v___x_2423_, 1, v___x_2422_);
v___x_2424_ = l_Lean_Syntax_node4(v___x_2408_, v___x_1642_, v___x_2417_, v___x_2419_, v___x_2421_, v___x_2423_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2425_ = _res.v0;
v___y_2426_ = _res.v1;
}
if (v___y_2426_ == 0)
{
lean_object* v___x_2427_; uint8_t v_tag_2428_; 
v___x_2427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2424_);
lean_ctor_set(v___x_2427_, 1, v___y_2425_);
v_tag_2428_ = 0;
struct lean_results_1 _res = {v___x_2427_, v_tag_2428_};
return _res;
}
else
{
uint8_t v_tag_2429_; 
lean_dec(v___x_2424_);
v_tag_2429_ = 1;
struct lean_results_1 _res = {v___y_2425_, v_tag_2429_};
return _res;
}
}
}
else
{
uint8_t v_tag_2435_; 
lean_dec(v___x_2408_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2435_ = 1;
struct lean_results_1 _res = {v___y_2409_, v_tag_2435_};
return _res;
}
}
else
{
uint8_t v_tag_2436_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2436_ = 1;
struct lean_results_1 _res = {v___y_2406_, v_tag_2436_};
return _res;
}
}
}
else
{
lean_object* v_stx_2441_; lean_object* v___x_2442_; lean_object* v___y_2443_; uint8_t v___y_2444_; 
lean_dec(v_id_x3f_1628_);
v_stx_2441_ = l_Lean_Syntax_getArg(v___x_2404_, v___x_2123_);
lean_dec(v___x_2404_);
v___x_2442_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13));
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(v___x_2127_, v_stx_2441_, v_id_1629_, v___x_2442_, v_a_1631_, v_a_1632_);
v___y_2443_ = _res.v0;
v___y_2444_ = _res.v1;
}
if (v___y_2444_ == 0)
{
v_pat_1635_ = v___y_2443_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2445_; 
lean_dec(v_stx_1630_);
v_tag_2445_ = 1;
struct lean_results_1 _res = {v___y_2443_, v_tag_2445_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
lean_dec(v___x_2124_);
v___x_2446_ = lean_unsigned_to_nat(1u);
v___x_2447_ = lean_unsigned_to_nat(2u);
v___x_2448_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2447_);
lean_inc(v___x_2448_);
v___x_2449_ = l_Lean_Syntax_matchesNull(v___x_2448_, v___x_2446_);
if (v___x_2449_ == 0)
{
lean_dec(v___x_2448_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2481_; lean_object* v___y_2482_; uint8_t v___y_2483_; 
lean_dec(v_id_1629_);
v_val_2481_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2481_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2481_, v_a_1631_, v_a_1632_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
if (v___y_2483_ == 0)
{
v_pat_1635_ = v___y_2482_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2484_; 
lean_dec(v_stx_1630_);
v_tag_2484_ = 1;
struct lean_results_1 _res = {v___y_2482_, v_tag_2484_};
return _res;
}
}
else
{
lean_object* v___y_2450_; uint8_t v___y_2451_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
if (v___y_2451_ == 0)
{
lean_object* v___x_2452_; lean_object* v___y_2453_; uint8_t v___y_2454_; 
v___x_2452_ = l_Lean_SourceInfo_fromRef(v___y_2450_, v___x_2449_);
lean_dec(v___y_2450_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2453_ = _res.v0;
v___y_2454_ = _res.v1;
}
if (v___y_2454_ == 0)
{
lean_object* v_a_2456_; lean_object* v_quotContext_x3f_2474_; 
v_quotContext_x3f_2474_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2474_))
{
lean_object* v_val_2478_; 
v_val_2478_ = lean_ctor_get(v_quotContext_x3f_2474_, 0);
lean_inc(v_val_2478_);
v_a_2456_ = v_val_2478_;
goto v___jp_2455_;
}
else
{
lean_object* v___y_2475_; uint8_t v___y_2476_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
if (v___y_2476_ == 0)
{
v_a_2456_ = v___y_2475_;
goto v___jp_2455_;
}
else
{
uint8_t v_tag_2477_; 
lean_dec(v___y_2453_);
lean_dec(v___x_2452_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2477_ = 1;
struct lean_results_1 _res = {v___y_2475_, v_tag_2477_};
return _res;
}
}
v___jp_2455_:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___y_2469_; uint8_t v___y_2470_; 
v___x_2457_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2458_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2459_ = l_Lean_addMacroScope(v_a_2456_, v___x_2458_, v___y_2453_);
v___x_2460_ = lean_box(0);
lean_inc_n(v___x_2452_, 4);
v___x_2461_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2461_, 0, v___x_2452_);
lean_ctor_set(v___x_2461_, 1, v___x_2457_);
lean_ctor_set(v___x_2461_, 2, v___x_2459_);
lean_ctor_set(v___x_2461_, 3, v___x_2460_);
v___x_2462_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2463_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2463_, 0, v___x_2452_);
lean_ctor_set(v___x_2463_, 1, v___x_2462_);
v___x_2464_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2465_ = l_Lean_Syntax_node1(v___x_2452_, v___x_2464_, v_stx_1630_);
v___x_2466_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2467_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2452_);
lean_ctor_set(v___x_2467_, 1, v___x_2466_);
v___x_2468_ = l_Lean_Syntax_node4(v___x_2452_, v___x_1642_, v___x_2461_, v___x_2463_, v___x_2465_, v___x_2467_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2469_ = _res.v0;
v___y_2470_ = _res.v1;
}
if (v___y_2470_ == 0)
{
lean_object* v___x_2471_; uint8_t v_tag_2472_; 
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2468_);
lean_ctor_set(v___x_2471_, 1, v___y_2469_);
v_tag_2472_ = 0;
struct lean_results_1 _res = {v___x_2471_, v_tag_2472_};
return _res;
}
else
{
uint8_t v_tag_2473_; 
lean_dec(v___x_2468_);
v_tag_2473_ = 1;
struct lean_results_1 _res = {v___y_2469_, v_tag_2473_};
return _res;
}
}
}
else
{
uint8_t v_tag_2479_; 
lean_dec(v___x_2452_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2479_ = 1;
struct lean_results_1 _res = {v___y_2453_, v_tag_2479_};
return _res;
}
}
else
{
uint8_t v_tag_2480_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2480_ = 1;
struct lean_results_1 _res = {v___y_2450_, v_tag_2480_};
return _res;
}
}
}
else
{
lean_object* v_stx_2485_; lean_object* v___x_2486_; lean_object* v___y_2487_; uint8_t v___y_2488_; 
lean_dec(v_id_x3f_1628_);
v_stx_2485_ = l_Lean_Syntax_getArg(v___x_2448_, v___x_2123_);
lean_dec(v___x_2448_);
v___x_2486_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__13));
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(v___x_2127_, v_stx_2485_, v_id_1629_, v___x_2486_, v_a_1631_, v_a_1632_);
v___y_2487_ = _res.v0;
v___y_2488_ = _res.v1;
}
if (v___y_2488_ == 0)
{
v_pat_1635_ = v___y_2487_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2489_; 
lean_dec(v_stx_1630_);
v_tag_2489_ = 1;
struct lean_results_1 _res = {v___y_2487_, v_tag_2489_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; uint8_t v___x_2493_; 
lean_dec(v___x_2124_);
v___x_2490_ = lean_unsigned_to_nat(1u);
v___x_2491_ = lean_unsigned_to_nat(2u);
v___x_2492_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2491_);
lean_inc(v___x_2492_);
v___x_2493_ = l_Lean_Syntax_matchesNull(v___x_2492_, v___x_2490_);
if (v___x_2493_ == 0)
{
lean_dec(v___x_2492_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2525_; lean_object* v___y_2526_; uint8_t v___y_2527_; 
lean_dec(v_id_1629_);
v_val_2525_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2525_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2525_, v_a_1631_, v_a_1632_);
v___y_2526_ = _res.v0;
v___y_2527_ = _res.v1;
}
if (v___y_2527_ == 0)
{
v_pat_1635_ = v___y_2526_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2528_; 
lean_dec(v_stx_1630_);
v_tag_2528_ = 1;
struct lean_results_1 _res = {v___y_2526_, v_tag_2528_};
return _res;
}
}
else
{
lean_object* v___y_2494_; uint8_t v___y_2495_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2494_ = _res.v0;
v___y_2495_ = _res.v1;
}
if (v___y_2495_ == 0)
{
lean_object* v___x_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; 
v___x_2496_ = l_Lean_SourceInfo_fromRef(v___y_2494_, v___x_2493_);
lean_dec(v___y_2494_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
lean_object* v_a_2500_; lean_object* v_quotContext_x3f_2518_; 
v_quotContext_x3f_2518_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2518_))
{
lean_object* v_val_2522_; 
v_val_2522_ = lean_ctor_get(v_quotContext_x3f_2518_, 0);
lean_inc(v_val_2522_);
v_a_2500_ = v_val_2522_;
goto v___jp_2499_;
}
else
{
lean_object* v___y_2519_; uint8_t v___y_2520_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2519_ = _res.v0;
v___y_2520_ = _res.v1;
}
if (v___y_2520_ == 0)
{
v_a_2500_ = v___y_2519_;
goto v___jp_2499_;
}
else
{
uint8_t v_tag_2521_; 
lean_dec(v___y_2497_);
lean_dec(v___x_2496_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2521_ = 1;
struct lean_results_1 _res = {v___y_2519_, v_tag_2521_};
return _res;
}
}
v___jp_2499_:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___y_2513_; uint8_t v___y_2514_; 
v___x_2501_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2502_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2503_ = l_Lean_addMacroScope(v_a_2500_, v___x_2502_, v___y_2497_);
v___x_2504_ = lean_box(0);
lean_inc_n(v___x_2496_, 4);
v___x_2505_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2496_);
lean_ctor_set(v___x_2505_, 1, v___x_2501_);
lean_ctor_set(v___x_2505_, 2, v___x_2503_);
lean_ctor_set(v___x_2505_, 3, v___x_2504_);
v___x_2506_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2507_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2496_);
lean_ctor_set(v___x_2507_, 1, v___x_2506_);
v___x_2508_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2509_ = l_Lean_Syntax_node1(v___x_2496_, v___x_2508_, v_stx_1630_);
v___x_2510_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2511_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2496_);
lean_ctor_set(v___x_2511_, 1, v___x_2510_);
v___x_2512_ = l_Lean_Syntax_node4(v___x_2496_, v___x_1642_, v___x_2505_, v___x_2507_, v___x_2509_, v___x_2511_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2513_ = _res.v0;
v___y_2514_ = _res.v1;
}
if (v___y_2514_ == 0)
{
lean_object* v___x_2515_; uint8_t v_tag_2516_; 
v___x_2515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2515_, 0, v___x_2512_);
lean_ctor_set(v___x_2515_, 1, v___y_2513_);
v_tag_2516_ = 0;
struct lean_results_1 _res = {v___x_2515_, v_tag_2516_};
return _res;
}
else
{
uint8_t v_tag_2517_; 
lean_dec(v___x_2512_);
v_tag_2517_ = 1;
struct lean_results_1 _res = {v___y_2513_, v_tag_2517_};
return _res;
}
}
}
else
{
uint8_t v_tag_2523_; 
lean_dec(v___x_2496_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2523_ = 1;
struct lean_results_1 _res = {v___y_2497_, v_tag_2523_};
return _res;
}
}
else
{
uint8_t v_tag_2524_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2524_ = 1;
struct lean_results_1 _res = {v___y_2494_, v_tag_2524_};
return _res;
}
}
}
else
{
lean_object* v_stx_2529_; lean_object* v___x_2530_; lean_object* v___y_2531_; uint8_t v___y_2532_; 
lean_dec(v_id_x3f_1628_);
v_stx_2529_ = l_Lean_Syntax_getArg(v___x_2492_, v___x_2123_);
lean_dec(v___x_2492_);
v___x_2530_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__34));
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat(v___x_2125_, v_stx_2529_, v_id_1629_, v___x_2530_, v_a_1631_, v_a_1632_);
v___y_2531_ = _res.v0;
v___y_2532_ = _res.v1;
}
if (v___y_2532_ == 0)
{
v_pat_1635_ = v___y_2531_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2533_; 
lean_dec(v_stx_1630_);
v_tag_2533_ = 1;
struct lean_results_1 _res = {v___y_2531_, v_tag_2533_};
return _res;
}
}
}
}
v___jp_1643_:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___y_1661_; uint8_t v___y_1662_; 
v___x_1649_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1650_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1651_ = l_Lean_addMacroScope(v_a_1648_, v___x_1650_, v___y_1644_);
v___x_1652_ = lean_box(0);
lean_inc_n(v___y_1645_, 4);
v___x_1653_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1653_, 0, v___y_1645_);
lean_ctor_set(v___x_1653_, 1, v___x_1649_);
lean_ctor_set(v___x_1653_, 2, v___x_1651_);
lean_ctor_set(v___x_1653_, 3, v___x_1652_);
v___x_1654_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1655_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___y_1645_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
v___x_1656_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1657_ = l_Lean_Syntax_node1(v___y_1645_, v___x_1656_, v_stx_1630_);
v___x_1658_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1659_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___y_1645_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
v___x_1660_ = l_Lean_Syntax_node4(v___y_1645_, v___x_1642_, v___x_1653_, v___x_1655_, v___x_1657_, v___x_1659_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v___y_1647_, v___y_1646_);
v___y_1661_ = _res.v0;
v___y_1662_ = _res.v1;
}
if (v___y_1662_ == 0)
{
lean_object* v___x_1663_; uint8_t v_tag_1664_; 
v___x_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1660_);
lean_ctor_set(v___x_1663_, 1, v___y_1661_);
v_tag_1664_ = 0;
struct lean_results_1 _res = {v___x_1663_, v_tag_1664_};
return _res;
}
else
{
uint8_t v_tag_1665_; 
lean_dec(v___x_1660_);
v_tag_1665_ = 1;
struct lean_results_1 _res = {v___y_1661_, v_tag_1665_};
return _res;
}
}
v___jp_1666_:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___y_1684_; uint8_t v___y_1685_; 
v___x_1672_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_1673_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_1674_ = l_Lean_addMacroScope(v_a_1671_, v___x_1673_, v___y_1670_);
v___x_1675_ = lean_box(0);
lean_inc_n(v___y_1668_, 4);
v___x_1676_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1676_, 0, v___y_1668_);
lean_ctor_set(v___x_1676_, 1, v___x_1672_);
lean_ctor_set(v___x_1676_, 2, v___x_1674_);
lean_ctor_set(v___x_1676_, 3, v___x_1675_);
v___x_1677_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_1678_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___y_1668_);
lean_ctor_set(v___x_1678_, 1, v___x_1677_);
v___x_1679_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_1680_ = l_Lean_Syntax_node1(v___y_1668_, v___x_1679_, v_stx_1630_);
v___x_1681_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_1682_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___y_1668_);
lean_ctor_set(v___x_1682_, 1, v___x_1681_);
v___x_1683_ = l_Lean_Syntax_node4(v___y_1668_, v___x_1642_, v___x_1676_, v___x_1678_, v___x_1680_, v___x_1682_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v___y_1669_, v___y_1667_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
lean_object* v___x_1686_; uint8_t v_tag_1687_; 
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1683_);
lean_ctor_set(v___x_1686_, 1, v___y_1684_);
v_tag_1687_ = 0;
struct lean_results_1 _res = {v___x_1686_, v_tag_1687_};
return _res;
}
else
{
uint8_t v_tag_1688_; 
lean_dec(v___x_1683_);
v_tag_1688_ = 1;
struct lean_results_1 _res = {v___y_1684_, v_tag_1688_};
return _res;
}
}
}
else
{
lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; uint8_t v___x_2537_; 
v___x_2534_ = lean_unsigned_to_nat(1u);
v___x_2535_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2534_);
v___x_2536_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5));
lean_inc(v___x_2535_);
v___x_2537_ = l_Lean_Syntax_isOfKind(v___x_2535_, v___x_2536_);
if (v___x_2537_ == 0)
{
lean_dec(v___x_2535_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2570_; lean_object* v___y_2571_; uint8_t v___y_2572_; 
lean_dec(v_id_1629_);
v_val_2570_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2570_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2570_, v_a_1631_, v_a_1632_);
v___y_2571_ = _res.v0;
v___y_2572_ = _res.v1;
}
if (v___y_2572_ == 0)
{
v_pat_1635_ = v___y_2571_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2573_; 
lean_dec(v_stx_1630_);
v_tag_2573_ = 1;
struct lean_results_1 _res = {v___y_2571_, v_tag_2573_};
return _res;
}
}
else
{
lean_object* v___y_2538_; uint8_t v___y_2539_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2538_ = _res.v0;
v___y_2539_ = _res.v1;
}
if (v___y_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v___y_2541_; uint8_t v___y_2542_; 
v___x_2540_ = l_Lean_SourceInfo_fromRef(v___y_2538_, v___x_1639_);
lean_dec(v___y_2538_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2541_ = _res.v0;
v___y_2542_ = _res.v1;
}
if (v___y_2542_ == 0)
{
lean_object* v_a_2544_; lean_object* v_quotContext_x3f_2563_; 
v_quotContext_x3f_2563_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2563_))
{
lean_object* v_val_2567_; 
v_val_2567_ = lean_ctor_get(v_quotContext_x3f_2563_, 0);
lean_inc(v_val_2567_);
v_a_2544_ = v_val_2567_;
goto v___jp_2543_;
}
else
{
lean_object* v___y_2564_; uint8_t v___y_2565_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2564_ = _res.v0;
v___y_2565_ = _res.v1;
}
if (v___y_2565_ == 0)
{
v_a_2544_ = v___y_2564_;
goto v___jp_2543_;
}
else
{
uint8_t v_tag_2566_; 
lean_dec(v___y_2541_);
lean_dec(v___x_2540_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2566_ = 1;
struct lean_results_1 _res = {v___y_2564_, v_tag_2566_};
return _res;
}
}
v___jp_2543_:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___y_2558_; uint8_t v___y_2559_; 
v___x_2545_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6));
v___x_2546_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2547_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2548_ = l_Lean_addMacroScope(v_a_2544_, v___x_2547_, v___y_2541_);
v___x_2549_ = lean_box(0);
lean_inc_n(v___x_2540_, 4);
v___x_2550_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2540_);
lean_ctor_set(v___x_2550_, 1, v___x_2546_);
lean_ctor_set(v___x_2550_, 2, v___x_2548_);
lean_ctor_set(v___x_2550_, 3, v___x_2549_);
v___x_2551_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2552_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2540_);
lean_ctor_set(v___x_2552_, 1, v___x_2551_);
v___x_2553_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2554_ = l_Lean_Syntax_node1(v___x_2540_, v___x_2553_, v_stx_1630_);
v___x_2555_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2556_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2540_);
lean_ctor_set(v___x_2556_, 1, v___x_2555_);
v___x_2557_ = l_Lean_Syntax_node4(v___x_2540_, v___x_2545_, v___x_2550_, v___x_2552_, v___x_2554_, v___x_2556_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2558_ = _res.v0;
v___y_2559_ = _res.v1;
}
if (v___y_2559_ == 0)
{
lean_object* v___x_2560_; uint8_t v_tag_2561_; 
v___x_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2557_);
lean_ctor_set(v___x_2560_, 1, v___y_2558_);
v_tag_2561_ = 0;
struct lean_results_1 _res = {v___x_2560_, v_tag_2561_};
return _res;
}
else
{
uint8_t v_tag_2562_; 
lean_dec(v___x_2557_);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___y_2558_, v_tag_2562_};
return _res;
}
}
}
else
{
uint8_t v_tag_2568_; 
lean_dec(v___x_2540_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2568_ = 1;
struct lean_results_1 _res = {v___y_2541_, v_tag_2568_};
return _res;
}
}
else
{
uint8_t v_tag_2569_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2569_ = 1;
struct lean_results_1 _res = {v___y_2538_, v_tag_2569_};
return _res;
}
}
}
else
{
lean_object* v___x_2574_; lean_object* v___y_2575_; uint8_t v___y_2576_; 
lean_dec(v_id_x3f_1628_);
v___x_2574_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_strLitToPattern___boxed), 3, 1);
lean_closure_set(v___x_2574_, 0, v___x_2535_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg(v___x_2574_, v_a_1631_, v_a_1632_);
v___y_2575_ = _res.v0;
v___y_2576_ = _res.v1;
}
if (v___y_2576_ == 0)
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; 
v___x_2577_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__36));
v___x_2578_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38);
v___x_2579_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40);
v___x_2580_ = lean_unsigned_to_nat(4u);
v___x_2581_ = lean_mk_empty_array_with_capacity(v___x_2580_);
v___x_2582_ = lean_array_push(v___x_2581_, v___y_2575_);
v___x_2583_ = lean_array_push(v___x_2582_, v___x_2578_);
v___x_2584_ = lean_array_push(v___x_2583_, v___x_2579_);
v___x_2585_ = lean_array_push(v___x_2584_, v_id_1629_);
v___x_2586_ = lean_box(2);
v___x_2587_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
lean_ctor_set(v___x_2587_, 1, v___x_2577_);
lean_ctor_set(v___x_2587_, 2, v___x_2585_);
v_pat_1635_ = v___x_2587_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2588_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2588_ = 1;
struct lean_results_1 _res = {v___y_2575_, v_tag_2588_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; uint8_t v___x_2592_; 
v___x_2589_ = lean_unsigned_to_nat(0u);
v___x_2590_ = l_Lean_Syntax_getArg(v_stx_1630_, v___x_2589_);
v___x_2591_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___closed__5));
lean_inc(v___x_2590_);
v___x_2592_ = l_Lean_Syntax_isOfKind(v___x_2590_, v___x_2591_);
if (v___x_2592_ == 0)
{
lean_dec(v___x_2590_);
if (!lean_is_scalar(v_id_x3f_1628_))
{
lean_object* v_val_2625_; lean_object* v___y_2626_; uint8_t v___y_2627_; 
lean_dec(v_id_1629_);
v_val_2625_ = lean_ctor_get(v_id_x3f_1628_, 0);
lean_inc(v_val_2625_);
lean_dec_ref_known(v_id_x3f_1628_, 1);
lean_inc(v_stx_1630_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_val_2625_, v_a_1631_, v_a_1632_);
v___y_2626_ = _res.v0;
v___y_2627_ = _res.v1;
}
if (v___y_2627_ == 0)
{
v_pat_1635_ = v___y_2626_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2628_; 
lean_dec(v_stx_1630_);
v_tag_2628_ = 1;
struct lean_results_1 _res = {v___y_2626_, v_tag_2628_};
return _res;
}
}
else
{
lean_object* v___y_2593_; uint8_t v___y_2594_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_1631_);
v___y_2593_ = _res.v0;
v___y_2594_ = _res.v1;
}
if (v___y_2594_ == 0)
{
lean_object* v___x_2595_; lean_object* v___y_2596_; uint8_t v___y_2597_; 
v___x_2595_ = l_Lean_SourceInfo_fromRef(v___y_2593_, v___x_2592_);
lean_dec(v___y_2593_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_1631_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
if (v___y_2597_ == 0)
{
lean_object* v_a_2599_; lean_object* v_quotContext_x3f_2618_; 
v_quotContext_x3f_2618_ = lean_ctor_get(v_a_1631_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2618_))
{
lean_object* v_val_2622_; 
v_val_2622_ = lean_ctor_get(v_quotContext_x3f_2618_, 0);
lean_inc(v_val_2622_);
v_a_2599_ = v_val_2622_;
goto v___jp_2598_;
}
else
{
lean_object* v___y_2619_; uint8_t v___y_2620_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_1632_);
v___y_2619_ = _res.v0;
v___y_2620_ = _res.v1;
}
if (v___y_2620_ == 0)
{
v_a_2599_ = v___y_2619_;
goto v___jp_2598_;
}
else
{
uint8_t v_tag_2621_; 
lean_dec(v___y_2596_);
lean_dec(v___x_2595_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2621_ = 1;
struct lean_results_1 _res = {v___y_2619_, v_tag_2621_};
return _res;
}
}
v___jp_2598_:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___y_2613_; uint8_t v___y_2614_; 
v___x_2600_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode_spec__4___closed__6));
v___x_2601_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__5);
v___x_2602_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__6));
v___x_2603_ = l_Lean_addMacroScope(v_a_2599_, v___x_2602_, v___y_2596_);
v___x_2604_ = lean_box(0);
lean_inc_n(v___x_2595_, 4);
v___x_2605_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2605_, 0, v___x_2595_);
lean_ctor_set(v___x_2605_, 1, v___x_2601_);
lean_ctor_set(v___x_2605_, 2, v___x_2603_);
lean_ctor_set(v___x_2605_, 3, v___x_2604_);
v___x_2606_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__7));
v___x_2607_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2595_);
lean_ctor_set(v___x_2607_, 1, v___x_2606_);
v___x_2608_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSplicePat___closed__1));
lean_inc(v_stx_1630_);
v___x_2609_ = l_Lean_Syntax_node1(v___x_2595_, v___x_2608_, v_stx_1630_);
v___x_2610_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__8));
v___x_2611_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___x_2595_);
lean_ctor_set(v___x_2611_, 1, v___x_2610_);
v___x_2612_ = l_Lean_Syntax_node4(v___x_2595_, v___x_2600_, v___x_2605_, v___x_2607_, v___x_2609_, v___x_2611_);
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode(v_stx_1630_, v_id_1629_, v_a_1631_, v_a_1632_);
v___y_2613_ = _res.v0;
v___y_2614_ = _res.v1;
}
if (v___y_2614_ == 0)
{
lean_object* v___x_2615_; uint8_t v_tag_2616_; 
v___x_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2612_);
lean_ctor_set(v___x_2615_, 1, v___y_2613_);
v_tag_2616_ = 0;
struct lean_results_1 _res = {v___x_2615_, v_tag_2616_};
return _res;
}
else
{
uint8_t v_tag_2617_; 
lean_dec(v___x_2612_);
v_tag_2617_ = 1;
struct lean_results_1 _res = {v___y_2613_, v_tag_2617_};
return _res;
}
}
}
else
{
uint8_t v_tag_2623_; 
lean_dec(v___x_2595_);
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2623_ = 1;
struct lean_results_1 _res = {v___y_2596_, v_tag_2623_};
return _res;
}
}
else
{
uint8_t v_tag_2624_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2624_ = 1;
struct lean_results_1 _res = {v___y_2593_, v_tag_2624_};
return _res;
}
}
}
else
{
lean_object* v___x_2629_; lean_object* v___y_2630_; uint8_t v___y_2631_; 
lean_dec(v_id_x3f_1628_);
v___x_2629_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_strLitToPattern___boxed), 3, 1);
lean_closure_set(v___x_2629_, 0, v___x_2590_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg(v___x_2629_, v_a_1631_, v_a_1632_);
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
if (v___y_2631_ == 0)
{
lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; 
v___x_2632_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__36));
v___x_2633_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__38);
v___x_2634_ = lean_obj_once(&l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40, &l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40_once, _init_l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___closed__40);
v___x_2635_ = lean_unsigned_to_nat(4u);
v___x_2636_ = lean_mk_empty_array_with_capacity(v___x_2635_);
v___x_2637_ = lean_array_push(v___x_2636_, v___y_2630_);
v___x_2638_ = lean_array_push(v___x_2637_, v___x_2633_);
v___x_2639_ = lean_array_push(v___x_2638_, v___x_2634_);
v___x_2640_ = lean_array_push(v___x_2639_, v_id_1629_);
v___x_2641_ = lean_box(2);
v___x_2642_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
lean_ctor_set(v___x_2642_, 1, v___x_2632_);
lean_ctor_set(v___x_2642_, 2, v___x_2640_);
v_pat_1635_ = v___x_2642_;
goto v___jp_1634_;
}
else
{
uint8_t v_tag_2643_; 
lean_dec(v_stx_1630_);
lean_dec(v_id_1629_);
v_tag_2643_ = 1;
struct lean_results_1 _res = {v___y_2630_, v_tag_2643_};
return _res;
}
}
}
v___jp_1634_:
{
lean_object* v___x_1636_; uint8_t v_tag_1637_; 
v___x_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1636_, 0, v_stx_1630_);
lean_ctor_set(v___x_1636_, 1, v_pat_1635_);
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___x_1636_, v_tag_1637_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat___boxed(lean_object* v_id_x3f_2644_, lean_object* v_id_2645_, lean_object* v_stx_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_){
_start:
{
lean_object* v_res_2650_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat(v_id_x3f_2644_, v_id_2645_, v_stx_2646_, v_a_2647_, v_a_2648_);
v_res_2650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2650_, 0, _res.v0);
}
lean_dec(v_a_2648_);
lean_dec_ref(v_a_2647_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3(lean_object* v_00_u03b1_2651_, lean_object* v_x_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v___x_2655_; 
v___x_2655_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___redArg(v_x_2652_, v___y_2654_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2656_, lean_object* v_x_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_){
_start:
{
lean_object* v_res_2660_; 
v_res_2660_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__3(v_00_u03b1_2656_, v_x_2657_, v___y_2658_, v___y_2659_);
lean_dec_ref(v___y_2658_);
lean_dec_ref(v_x_2657_);
return v_res_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8(lean_object* v_00_u03b1_2661_, lean_object* v_ref_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___redArg(v_ref_2662_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8___boxed(lean_object* v_00_u03b1_2668_, lean_object* v_ref_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_){
_start:
{
lean_object* v_res_2673_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__8(v_00_u03b1_2668_, v_ref_2669_, v___y_2670_, v___y_2671_);
v_res_2673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2673_, 0, _res.v0);
}
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
return v_res_2673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9(lean_object* v_00_u03b1_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___boxed(lean_object* v_00_u03b1_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_){
_start:
{
lean_object* v_res_2684_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9(v_00_u03b1_2680_, v___y_2681_, v___y_2682_);
v_res_2684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2684_, 0, _res.v0);
}
lean_dec(v___y_2682_);
lean_dec_ref(v___y_2681_);
return v_res_2684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2(lean_object* v_00_u03b1_2685_, lean_object* v_x_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___redArg(v_x_2686_, v___y_2687_, v___y_2688_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2___boxed(lean_object* v_00_u03b1_2692_, lean_object* v_x_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_){
_start:
{
lean_object* v_res_2697_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2(v_00_u03b1_2692_, v_x_2693_, v___y_2694_, v___y_2695_);
v_res_2697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2697_, 0, _res.v0);
}
lean_dec(v___y_2695_);
lean_dec_ref(v___y_2694_);
return v_res_2697_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5(lean_object* v_as_2698_, lean_object* v_as_x27_2699_, lean_object* v_b_2700_, lean_object* v_a_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___redArg(v_as_x27_2699_, v_b_2700_, v___y_2702_, v___y_2703_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5___boxed(lean_object* v_as_2707_, lean_object* v_as_x27_2708_, lean_object* v_b_2709_, lean_object* v_a_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
lean_object* v_res_2714_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__5(v_as_2707_, v_as_x27_2708_, v_b_2709_, v_a_2710_, v___y_2711_, v___y_2712_);
v_res_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2714_, 0, _res.v0);
}
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
lean_dec(v_as_x27_2708_);
lean_dec(v_as_2707_);
return v_res_2714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7(lean_object* v_00_u03b1_2715_, lean_object* v_ref_2716_, lean_object* v_msg_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___redArg(v_ref_2716_, v_msg_2717_, v___y_2718_, v___y_2719_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7___boxed(lean_object* v_00_u03b1_2723_, lean_object* v_ref_2724_, lean_object* v_msg_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_){
_start:
{
lean_object* v_res_2729_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__7(v_00_u03b1_2723_, v_ref_2724_, v_msg_2725_, v___y_2726_, v___y_2727_);
v_res_2729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2729_, 0, _res.v0);
}
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec(v_ref_2724_);
return v_res_2729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_2730_, lean_object* v_m_2731_, lean_object* v_a_2732_){
_start:
{
lean_object* v___x_2733_; 
v___x_2733_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___redArg(v_m_2731_, v_a_2732_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_2734_, lean_object* v_m_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v_res_2737_; 
v_res_2737_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7(v_00_u03b2_2734_, v_m_2735_, v_a_2736_);
lean_dec(v_a_2736_);
lean_dec_ref(v_m_2735_);
return v_res_2737_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8(lean_object* v_00_u03b2_2738_, lean_object* v_x_2739_, lean_object* v_x_2740_){
_start:
{
uint8_t v___x_2741_; 
v___x_2741_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___redArg(v_x_2739_, v_x_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8___boxed(lean_object* v_00_u03b2_2742_, lean_object* v_x_2743_, lean_object* v_x_2744_){
_start:
{
uint8_t v_res_2745_; lean_object* v_r_2746_; 
v_res_2745_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8(v_00_u03b2_2742_, v_x_2743_, v_x_2744_);
lean_dec_ref(v_x_2744_);
lean_dec_ref(v_x_2743_);
v_r_2746_ = lean_box(v_res_2745_);
return v_r_2746_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11(lean_object* v_00_u03b2_2747_, lean_object* v_a_2748_, lean_object* v_x_2749_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___redArg(v_a_2748_, v_x_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11___boxed(lean_object* v_00_u03b2_2751_, lean_object* v_a_2752_, lean_object* v_x_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__7_spec__11(v_00_u03b2_2751_, v_a_2752_, v_x_2753_);
lean_dec(v_x_2753_);
lean_dec(v_a_2752_);
return v_res_2754_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12(lean_object* v_00_u03b2_2755_, lean_object* v_x_2756_, size_t v_x_2757_, lean_object* v_x_2758_){
_start:
{
uint8_t v___x_2759_; 
v___x_2759_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___redArg(v_x_2756_, v_x_2757_, v_x_2758_);
return v___x_2759_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12___boxed(lean_object* v_00_u03b2_2760_, lean_object* v_x_2761_, lean_object* v_x_2762_, lean_object* v_x_2763_){
_start:
{
size_t v_x_40352__boxed_2764_; uint8_t v_res_2765_; lean_object* v_r_2766_; 
v_x_40352__boxed_2764_ = lean_unbox_usize(v_x_2762_);
lean_dec(v_x_2762_);
v_res_2765_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12(v_00_u03b2_2760_, v_x_2761_, v_x_40352__boxed_2764_, v_x_2763_);
lean_dec_ref(v_x_2763_);
lean_dec_ref(v_x_2761_);
v_r_2766_ = lean_box(v_res_2765_);
return v_r_2766_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15(lean_object* v_00_u03b2_2767_, lean_object* v_keys_2768_, lean_object* v_vals_2769_, lean_object* v_heq_2770_, lean_object* v_k_2771_, uint8_t v_miss_2772_, size_t v_i_2773_){
_start:
{
uint8_t v___x_2774_; 
v___x_2774_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___redArg(v_keys_2768_, v_k_2771_, v_miss_2772_, v_i_2773_);
return v___x_2774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15___boxed(lean_object* v_00_u03b2_2775_, lean_object* v_keys_2776_, lean_object* v_vals_2777_, lean_object* v_heq_2778_, lean_object* v_k_2779_, lean_object* v_miss_2780_, lean_object* v_i_2781_){
_start:
{
uint8_t v_miss_boxed_2782_; size_t v_i_boxed_2783_; uint8_t v_res_2784_; lean_object* v_r_2785_; 
v_miss_boxed_2782_ = lean_unbox(v_miss_2780_);
v_i_boxed_2783_ = lean_unbox_usize(v_i_2781_);
lean_dec(v_i_2781_);
v_res_2784_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__4_spec__5_spec__8_spec__12_spec__15(v_00_u03b2_2775_, v_keys_2776_, v_vals_2777_, v_heq_2778_, v_k_2779_, v_miss_boxed_2782_, v_i_boxed_2783_);
lean_dec_ref(v_k_2779_);
lean_dec_ref(v_vals_2777_);
lean_dec_ref(v_keys_2776_);
v_r_2785_ = lean_box(v_res_2784_);
return v_r_2785_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Command_expandMacroArg___lam__0(lean_object* v_x_2792_){
_start:
{
lean_object* v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = ((lean_object*)(l_Lean_Elab_Command_expandMacroArg___lam__0___closed__1));
v___x_2794_ = lean_name_eq(v_x_2792_, v___x_2793_);
if (v___x_2794_ == 0)
{
uint8_t v___x_2795_; 
v___x_2795_ = 1;
return v___x_2795_;
}
else
{
uint8_t v___x_2796_; 
v___x_2796_ = 0;
return v___x_2796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_expandMacroArg___lam__0___boxed(lean_object* v_x_2797_){
_start:
{
uint8_t v_res_2798_; lean_object* v_r_2799_; 
v_res_2798_ = l_Lean_Elab_Command_expandMacroArg___lam__0(v_x_2797_);
lean_dec(v_x_2797_);
v_r_2799_ = lean_box(v_res_2798_);
return v_r_2799_;
}
}
static lean_object* _init_l_Lean_Elab_Command_expandMacroArg___closed__5(void){
_start:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2809_ = ((lean_object*)(l_Lean_Elab_Command_expandMacroArg___closed__4));
v___x_2810_ = l_String_toRawSubstring_x27(v___x_2809_);
return v___x_2810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_expandMacroArg(lean_object* v_stx_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_){
_start:
{
lean_object* v___f_2817_; lean_object* v___x_2818_; lean_object* v___y_2819_; uint8_t v___y_2820_; 
v___f_2817_ = ((lean_object*)(l_Lean_Elab_Command_expandMacroArg___closed__0));
v___x_2818_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_expandMacrosReportingDeprecated___boxed), 9, 2);
lean_closure_set(v___x_2818_, 0, v_stx_2813_);
lean_closure_set(v___x_2818_, 1, v___f_2817_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___x_2818_, v_a_2814_, v_a_2815_);
v___y_2819_ = _res.v0;
v___y_2820_ = _res.v1;
}
if (v___y_2820_ == 0)
{
lean_object* v___x_2821_; uint8_t v___x_2822_; 
v___x_2821_ = ((lean_object*)(l_Lean_Elab_Command_expandMacroArg___closed__3));
lean_inc(v___y_2819_);
v___x_2822_ = l_Lean_Syntax_isOfKind(v___y_2819_, v___x_2821_);
if (v___x_2822_ == 0)
{
lean_object* v___y_2823_; uint8_t v___y_2824_; uint8_t v_tag_2825_; 
lean_dec(v___y_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
v___y_2823_ = _res.v0;
v___y_2824_ = _res.v1;
}
v_tag_2825_ = 1;
struct lean_results_1 _res = {v___y_2823_, v_tag_2825_};
return _res;
}
else
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; uint8_t v___x_2829_; 
v___x_2826_ = lean_unsigned_to_nat(0u);
v___x_2827_ = l_Lean_Syntax_getArg(v___y_2819_, v___x_2826_);
v___x_2828_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_2827_);
v___x_2829_ = l_Lean_Syntax_matchesNull(v___x_2827_, v___x_2828_);
if (v___x_2829_ == 0)
{
uint8_t v___x_2830_; 
v___x_2830_ = l_Lean_Syntax_matchesNull(v___x_2827_, v___x_2826_);
if (v___x_2830_ == 0)
{
lean_object* v___y_2831_; uint8_t v___y_2832_; uint8_t v_tag_2833_; 
lean_dec(v___y_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
v___y_2831_ = _res.v0;
v___y_2832_ = _res.v1;
}
v_tag_2833_ = 1;
struct lean_results_1 _res = {v___y_2831_, v_tag_2833_};
return _res;
}
else
{
lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___y_2836_; uint8_t v___y_2837_; 
v___x_2834_ = lean_unsigned_to_nat(1u);
v___x_2835_ = l_Lean_Syntax_getArg(v___y_2819_, v___x_2834_);
lean_dec(v___y_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_2814_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
if (v___y_2837_ == 0)
{
lean_object* v___x_2838_; lean_object* v___y_2839_; uint8_t v___y_2840_; 
v___x_2838_ = l_Lean_SourceInfo_fromRef(v___y_2836_, v___x_2829_);
lean_dec(v___y_2836_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_2814_);
v___y_2839_ = _res.v0;
v___y_2840_ = _res.v1;
}
if (v___y_2840_ == 0)
{
lean_object* v_a_2842_; lean_object* v_quotContext_x3f_2851_; 
v_quotContext_x3f_2851_ = lean_ctor_get(v_a_2814_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2851_))
{
lean_object* v_val_2854_; 
v_val_2854_ = lean_ctor_get(v_quotContext_x3f_2851_, 0);
lean_inc(v_val_2854_);
v_a_2842_ = v_val_2854_;
goto v___jp_2841_;
}
else
{
lean_object* v___y_2852_; uint8_t v___y_2853_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__0___redArg(v_a_2815_);
v___y_2852_ = _res.v0;
v___y_2853_ = _res.v1;
}
v_a_2842_ = v___y_2852_;
goto v___jp_2841_;
}
v___jp_2841_:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
v___x_2843_ = lean_obj_once(&l_Lean_Elab_Command_expandMacroArg___closed__5, &l_Lean_Elab_Command_expandMacroArg___closed__5_once, _init_l_Lean_Elab_Command_expandMacroArg___closed__5);
v___x_2844_ = ((lean_object*)(l_Lean_Elab_Command_expandMacroArg___closed__6));
v___x_2845_ = l_Lean_addMacroScope(v_a_2842_, v___x_2844_, v___y_2839_);
v___x_2846_ = lean_box(0);
v___x_2847_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2847_, 0, v___x_2838_);
lean_ctor_set(v___x_2847_, 1, v___x_2843_);
lean_ctor_set(v___x_2847_, 2, v___x_2845_);
lean_ctor_set(v___x_2847_, 3, v___x_2846_);
v___x_2848_ = lean_box(0);
return l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat(v___x_2848_, v___x_2847_, v___x_2835_, v_a_2814_, v_a_2815_);
}
}
else
{
uint8_t v_tag_2855_; 
lean_dec(v___x_2838_);
lean_dec(v___x_2835_);
v_tag_2855_ = 1;
struct lean_results_1 _res = {v___y_2839_, v_tag_2855_};
return _res;
}
}
else
{
uint8_t v_tag_2856_; 
lean_dec(v___x_2835_);
v_tag_2856_ = 1;
struct lean_results_1 _res = {v___y_2836_, v_tag_2856_};
return _res;
}
}
}
else
{
lean_object* v___x_2857_; lean_object* v___x_2858_; uint8_t v___x_2859_; 
v___x_2857_ = l_Lean_Syntax_getArg(v___x_2827_, v___x_2826_);
lean_dec(v___x_2827_);
v___x_2858_ = ((lean_object*)(l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkAntiquotNode___lam__0___closed__1));
lean_inc(v___x_2857_);
v___x_2859_ = l_Lean_Syntax_isOfKind(v___x_2857_, v___x_2858_);
if (v___x_2859_ == 0)
{
lean_object* v___y_2860_; uint8_t v___y_2861_; uint8_t v_tag_2862_; 
lean_dec(v___x_2857_);
lean_dec(v___y_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat_spec__2_spec__9___redArg();
v___y_2860_ = _res.v0;
v___y_2861_ = _res.v1;
}
v_tag_2862_ = 1;
struct lean_results_1 _res = {v___y_2860_, v_tag_2862_};
return _res;
}
else
{
lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; 
v___x_2863_ = lean_unsigned_to_nat(1u);
v___x_2864_ = l_Lean_Syntax_getArg(v___y_2819_, v___x_2863_);
lean_dec(v___y_2819_);
lean_inc(v___x_2857_);
v___x_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2857_);
return l___private_Lean_Elab_MacroArgUtil_0__Lean_Elab_Command_expandMacroArg_mkSyntaxAndPat(v___x_2865_, v___x_2857_, v___x_2864_, v_a_2814_, v_a_2815_);
}
}
}
}
else
{
uint8_t v_tag_2868_; 
v_tag_2868_ = 1;
struct lean_results_1 _res = {v___y_2819_, v_tag_2868_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_expandMacroArg___boxed(lean_object* v_stx_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_){
_start:
{
lean_object* v_res_2873_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_expandMacroArg(v_stx_2869_, v_a_2870_, v_a_2871_);
v_res_2873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2873_, 0, _res.v0);
}
lean_dec(v_a_2871_);
lean_dec_ref(v_a_2870_);
return v_res_2873_;
}
}
lean_object* runtime_initialize_Lean_Elab_Syntax(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_MacroArgUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_MacroArgUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Syntax(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_MacroArgUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_MacroArgUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_MacroArgUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_MacroArgUtil(builtin);
}
#ifdef __cplusplus
}
#endif
