// Lean compiler output
// Module: Lake.DSL.Targets
// Imports: public import Lake.DSL.Syntax public import Lake.Config.TargetConfig public import Lake.Config.FacetConfig public import Lake.Build.Job.Register public import Lake.Build.Infos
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
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
extern lean_object* l_Lake_instTypeNameLeanExeDecl;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lake_LeanExe_keyword;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_DSL_expandAttrs(lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Lake_Name_quoteFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Array_mkArray0___redArg();
struct lean_results_1 l_Lake_DSL_mkConfigDeclIdent(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Syntax_mkCApp(lean_object*, lean_object*);
lean_object* l_Lean_mkOptionalNode(lean_object*);
extern lean_object* l_Lake_LeanExeConfig_instConfigInfo;
struct lean_results_1 l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Elab_Command_elabCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_withMacroExpansion___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_BuildInfo_key(lean_object*);
lean_object* l_Lake_BuildKey_toSimpleString(lean_object*);
lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
lean_object* l_Lake_formatQuery___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_Package_keyword;
lean_object* l_Lean_Macro_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_DSL_expandOptSimpleBinder(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_instTypeNameInputDirDecl;
extern lean_object* l_Lake_InputDir_keyword;
extern lean_object* l_Lake_InputDirConfig_instConfigInfo;
extern lean_object* l_Lake_LeanLibConfig_instConfigInfo;
extern lean_object* l_Lean_Elab_macroAttribute;
lean_object* l_Lake_DSL_expandIdentOrStrAsIdent(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
extern lean_object* l_Lake_ExternLib_keyword;
extern lean_object* l_Lake_instTypeNameInputFileDecl;
extern lean_object* l_Lake_InputFile_keyword;
extern lean_object* l_Lake_InputFileConfig_instConfigInfo;
extern lean_object* l_Lake_Module_keyword;
lean_object* l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
extern lean_object* l_Lake_instTypeNameLeanLibDecl;
extern lean_object* l_Lake_LeanLib_keyword;
lean_object* l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_instMonadRefCommandElabM;
lean_object* l_Lean_mkIdentFromRef___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instMonadEnvCommandElabM;
lean_object* l_Lean_getMainModule___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lake_DSL_mkConfigDef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_modFacet"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0(lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "DSL"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "moduleFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__2_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__2_value),LEAN_SCALAR_PTR_LITERAL(48, 43, 74, 179, 42, 185, 17, 154)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "ill-formed module facet declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "abbrev"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10_value;
static const lean_array_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "optDeclSig"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lake.DSL.mkModuleFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__15 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__15_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__16;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "mkModuleFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__17 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__17_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__17_value),LEAN_SCALAR_PTR_LITERAL(101, 166, 145, 58, 129, 59, 145, 125)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__19 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__19_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__23 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__23_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__23_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__25 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__25_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__27_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__27 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__27_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__27_value)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33_value;
static const lean_array_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "moduleDataDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__35 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__35_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__36_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__35_value),LEAN_SCALAR_PTR_LITERAL(186, 236, 99, 131, 4, 228, 74, 185)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__36 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__36_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "module_data"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__37 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__37_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "attrInstance"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__43 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__43_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__43_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 14, .m_data = "«module_facet»"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__48 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__48_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__49;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "module_facet"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__50 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__50_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__50_value),LEAN_SCALAR_PTR_LITERAL(25, 251, 211, 5, 220, 66, 32, 131)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__51 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__51_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValSimple"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 47, 248, 145, 185, 135, 188)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61_value),LEAN_SCALAR_PTR_LITERAL(245, 187, 99, 45, 217, 244, 244, 120)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "whereDecls"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__63 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__63_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__63_value),LEAN_SCALAR_PTR_LITERAL(51, 156, 180, 247, 37, 30, 126, 62)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "buildDeclSig"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__65 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__65_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__65_value),LEAN_SCALAR_PTR_LITERAL(69, 196, 135, 185, 88, 103, 114, 194)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__1_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__1_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 152, 205, 91, 21, 95, 180)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__2_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__2_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(20, 230, 244, 102, 183, 225, 161, 156)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__3 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__3_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Targets"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__3_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(169, 128, 147, 138, 88, 110, 220, 59)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__5_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(236, 219, 106, 123, 42, 249, 248, 247)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__6 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__6_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__6_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 183, 3, 87, 249, 170, 132, 233)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__7_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__7_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(199, 131, 22, 174, 94, 154, 172, 181)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expandModuleFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__9 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__9_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(198, 31, 195, 165, 242, 16, 144, 69)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__10 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_pkgFacet"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0(lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "packageFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 92, 181, 116, 139, 59, 115, 98)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "ill-formed package facet declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__2_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lake.DSL.mkPackageFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__3 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__3_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__4;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "mkPackageFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__5_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__5_value),LEAN_SCALAR_PTR_LITERAL(247, 54, 46, 21, 214, 238, 186, 179)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__7_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "packageDataDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__8 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__8_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__9_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__8_value),LEAN_SCALAR_PTR_LITERAL(147, 160, 98, 6, 154, 122, 231, 28)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__9 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__9_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "package_data"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__10 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__10_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 15, .m_data = "«package_facet»"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__11 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__11_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__12;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "package_facet"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__13 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__13_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__13_value),LEAN_SCALAR_PTR_LITERAL(162, 6, 0, 83, 202, 204, 40, 130)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__14 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__14_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "ill-formed package facet signature"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expandPackageFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 244, 57, 182, 169, 235, 97, 188)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lean_lib"};
static const lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__0 = (const lean_object*)&l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 123, 8, 14, 20, 41, 164, 170)}};
static const lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1 = (const lean_object*)&l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_libFacet"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0(lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "libraryFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 169, 186, 57, 250, 57, 9, 172)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "ill-formed library facet declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__2_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LibraryFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__3 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__3_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__4;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(233, 143, 116, 100, 132, 175, 202, 81)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__5_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__6_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(165, 177, 142, 101, 208, 59, 154, 167)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__6 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__6_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__7_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lake.DSL.mkLibraryFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__8 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__8_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__9;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "mkLibraryFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__10 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__10_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__10_value),LEAN_SCALAR_PTR_LITERAL(107, 10, 32, 74, 246, 255, 98, 163)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__12 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__12_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "libraryDataDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__13 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__13_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__14_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__13_value),LEAN_SCALAR_PTR_LITERAL(95, 126, 44, 46, 121, 159, 210, 189)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__14 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__14_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "library_data"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__15 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__15_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 15, .m_data = "«library_facet»"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__16 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__16_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__17;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "library_facet"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__18 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__18_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__18_value),LEAN_SCALAR_PTR_LITERAL(110, 231, 35, 150, 227, 95, 59, 240)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__19 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__19_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "ill-formed library facet signature"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expandLibraryFacetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 53, 220, 74, 105, 218, 162, 138)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "def"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "configDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__2_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 147, 131, 157, 197, 143, 49, 84)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ConfigDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5_value),LEAN_SCALAR_PTR_LITERAL(207, 20, 160, 62, 19, 241, 115, 1)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5_value),LEAN_SCALAR_PTR_LITERAL(19, 115, 72, 196, 55, 38, 211, 152)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8_value)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__9 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__9_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "toConfigDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__12 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__12_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__12_value),LEAN_SCALAR_PTR_LITERAL(149, 207, 85, 195, 133, 192, 210, 39)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "targetCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__15 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__15_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__15_value),LEAN_SCALAR_PTR_LITERAL(53, 4, 31, 14, 49, 110, 122, 182)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "ill-formed target declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__17 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__17_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.DSL.mkTargetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__18 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__18_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__19;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mkTargetDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__20 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__20_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__20_value),LEAN_SCALAR_PTR_LITERAL(33, 11, 55, 116, 144, 3, 18, 143)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 8, .m_data = "«target»"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__22 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__22_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "target"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__24 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__24_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__24_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 62, 78, 55, 94, 255, 84)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "familyDef"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__26 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__26_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__26_value),LEAN_SCALAR_PTR_LITERAL(59, 240, 138, 11, 51, 35, 78, 153)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "family_def"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "CustomOut"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__29 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__29_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__29_value),LEAN_SCALAR_PTR_LITERAL(76, 34, 175, 91, 242, 206, 157, 75)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__29_value),LEAN_SCALAR_PTR_LITERAL(104, 189, 225, 248, 232, 79, 182, 148)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__33 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__33_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__33_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__34 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__34_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tuple"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "nameConst"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__36 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__36_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__36_value),LEAN_SCALAR_PTR_LITERAL(97, 173, 245, 76, 54, 29, 98, 170)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "__name__"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "ill-formed target signature"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "identOrStr"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__40 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__40_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(197, 188, 128, 7, 103, 245, 245, 49)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__42 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__42_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__42_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__43 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__43_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expandTargetCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 221, 72, 138, 240, 217, 53, 164)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.DSL.mkConfigDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__0_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mkConfigDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ConfigTarget"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__4_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__4_value),LEAN_SCALAR_PTR_LITERAL(167, 101, 41, 143, 158, 223, 248, 161)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__4_value),LEAN_SCALAR_PTR_LITERAL(139, 11, 226, 143, 106, 180, 28, 119)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7_value)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__10;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__11;
static const lean_closure_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__12 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__12_value;
static const lean_closure_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__13 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__13_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41_value),LEAN_SCALAR_PTR_LITERAL(241, 75, 242, 110, 47, 5, 20, 104)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value_aux_2),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__17 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__17_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__17_value),LEAN_SCALAR_PTR_LITERAL(207, 146, 87, 28, 198, 178, 209, 199)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "where"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "whereStructInst"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__1 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__1_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value_aux_2),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(164, 171, 248, 18, 201, 160, 43, 108)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__3 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__3_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(175, 253, 70, 178, 90, 186, 195, 40)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed configuration syntax"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__5 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__5_value;
static lean_once_cell_t l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "declValWhere"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__7 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__7_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__7_value),LEAN_SCALAR_PTR_LITERAL(151, 133, 86, 223, 245, 102, 246, 81)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValStruct"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__9 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__9_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__9_value),LEAN_SCALAR_PTR_LITERAL(133, 214, 189, 204, 150, 4, 239, 13)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "structVal"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__11 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__11_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(111, 76, 221, 200, 37, 245, 130, 150)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__13 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__13_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value_aux_2),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14_value;
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "leanLibCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 85, 99, 177, 237, 29, 129, 161)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed lean_lib declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__2_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__3;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LeanLibConfig"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__5_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(198, 170, 90, 64, 42, 217, 142, 231)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "elabLeanLibCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 46, 46, 74, 236, 225, 6, 72)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "leanExeCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 225, 151, 142, 11, 47, 160, 28)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed lean_exe declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__2_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__3;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LeanExeConfig"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__5_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(156, 243, 7, 226, 235, 231, 86, 77)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "elabLeanExeCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 205, 22, 167, 247, 111, 111, 161)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "inputFileCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 35, 118, 98, 33, 135, 119, 140)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "ill-formed input_file declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__2_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__3;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "InputFileConfig"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__5_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(191, 174, 82, 61, 179, 144, 212, 192)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "elabInputfileCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 32, 215, 107, 202, 0, 192, 28)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "inputDirCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 99, 104, 48, 39, 151, 172, 112)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "ill-formed input_dir declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__2_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__3;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "InputDirConfig"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__5_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 156, 246, 157, 165, 57, 171, 220)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "elabInputDirCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 210, 180, 129, 229, 24, 73, 221)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_DSL_mkExternLibDecl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_DSL_mkExternLibDecl___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_DSL_mkExternLibDecl___redArg___closed__0 = (const lean_object*)&l_Lake_DSL_mkExternLibDecl___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "static"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 194, 179, 196, 169, 155, 90, 128)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1(lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "externLibCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 102, 133, 13, 61, 107, 230, 129)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "ill-formed external library declaration"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__2_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ExternLibDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__3 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__3_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__4;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(163, 41, 160, 127, 177, 43, 114, 246)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__5_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__6_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(63, 78, 196, 197, 166, 50, 54, 117)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__6 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__6_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lake.DSL.mkExternLibDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__7 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__7_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__8;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "mkExternLibDecl"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__9 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__9_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(72, 202, 53, 221, 59, 16, 167, 251)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "FilePath"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__11 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__11_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__12;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__11_value),LEAN_SCALAR_PTR_LITERAL(162, 218, 51, 0, 50, 60, 180, 81)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__13 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__13_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "System"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__14 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__14_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__14_value),LEAN_SCALAR_PTR_LITERAL(244, 7, 92, 194, 164, 177, 167, 52)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__15_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__11_value),LEAN_SCALAR_PTR_LITERAL(249, 26, 71, 103, 26, 96, 3, 234)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__15 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__15_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__16 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__16_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "«extern_lib»"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__17 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__17_value;
static lean_once_cell_t l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__18;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "extern_lib"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__19 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__19_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__19_value),LEAN_SCALAR_PTR_LITERAL(160, 249, 245, 64, 44, 199, 117, 160)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__20 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__20_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "ill-formed external library signature"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21_value;
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "externLibDeclSpec"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__22 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__22_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23_value_aux_0),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23_value_aux_1),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__22_value),LEAN_SCALAR_PTR_LITERAL(153, 47, 189, 11, 205, 24, 206, 176)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expandExternLibCommand"};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 150, 240, 210, 26, 137, 106, 226)}};
static const lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0(lean_object* v_facet_1_, lean_object* v_f_2_, lean_object* v_inst_3_, lean_object* v_mod_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_lib_12_; lean_object* v_pkg_13_; lean_object* v_name_14_; lean_object* v_keyName_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; lean_object* v___x_24_; 
v_lib_12_ = lean_ctor_get(v_mod_4_, 0);
v_pkg_13_ = lean_ctor_get(v_lib_12_, 0);
v_name_14_ = lean_ctor_get(v_mod_4_, 1);
v_keyName_15_ = lean_ctor_get(v_pkg_13_, 2);
v___x_16_ = l_Lake_Module_keyword;
v___x_17_ = l_Lean_Name_append(v___x_16_, v_facet_1_);
lean_inc(v_name_14_);
lean_inc(v_keyName_15_);
v___x_18_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_18_, 0, v_keyName_15_);
lean_ctor_set(v___x_18_, 1, v_name_14_);
lean_inc_ref(v_mod_4_);
v___x_19_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___x_16_);
lean_ctor_set(v___x_19_, 2, v_mod_4_);
lean_ctor_set(v___x_19_, 3, v___x_17_);
v___x_20_ = l_Lake_BuildInfo_key(v___x_19_);
v___x_21_ = l_Lake_BuildKey_toSimpleString(v___x_20_);
v___x_22_ = lean_apply_1(v_f_2_, v_mod_4_);
v___x_23_ = 0;
v___x_24_ = l_Lake_ensureJob___redArg(v_inst_3_, v___x_22_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
if (lean_ptr_tag(v___x_24_) == 0)
{
lean_object* v_a_25_; lean_object* v_a_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_49_; 
v_a_25_ = lean_ctor_get(v___x_24_, 0);
v_a_26_ = lean_ctor_get(v___x_24_, 1);
v_isSharedCheck_49_ = !lean_is_exclusive(v___x_24_);
if (v_isSharedCheck_49_ == 0)
{
v___x_28_ = v___x_24_;
v_isShared_29_ = v_isSharedCheck_49_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_a_26_);
lean_inc(v_a_25_);
lean_dec(v___x_24_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_49_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v_task_30_; lean_object* v_kind_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_47_; 
v_task_30_ = lean_ctor_get(v_a_25_, 0);
v_kind_31_ = lean_ctor_get(v_a_25_, 1);
v_isSharedCheck_47_ = !lean_is_exclusive(v_a_25_);
if (v_isSharedCheck_47_ == 0)
{
lean_object* v_unused_48_; 
v_unused_48_ = lean_ctor_get(v_a_25_, 2);
lean_dec(v_unused_48_);
v___x_33_ = v_a_25_;
v_isShared_34_ = v_isSharedCheck_47_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_kind_31_);
lean_inc(v_task_30_);
lean_dec(v_a_25_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_47_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v_registeredJobs_35_; lean_object* v_job_37_; 
v_registeredJobs_35_ = lean_ctor_get(v___y_9_, 4);
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 2, v___x_21_);
v_job_37_ = v___x_33_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_task_30_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v_kind_31_);
lean_ctor_set(v_reuseFailAlloc_46_, 2, v___x_21_);
v_job_37_ = v_reuseFailAlloc_46_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_44_; 
lean_ctor_set_uint8(v_job_37_, sizeof(void*)*3, v___x_23_);
v___x_38_ = lean_st_ref_take(v_registeredJobs_35_);
lean_inc_ref(v_job_37_);
v___x_39_ = l_Lake_Job_toOpaque___redArg(v_job_37_);
v___x_40_ = lean_array_push(v___x_38_, v___x_39_);
v___x_41_ = lean_st_ref_put(v_registeredJobs_35_, v___x_40_);
v___x_42_ = l_Lake_Job_renew___redArg(v_job_37_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 0, v___x_42_);
v___x_44_ = v___x_28_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v___x_42_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v_a_26_);
v___x_44_ = v_reuseFailAlloc_45_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
return v___x_44_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_21_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0___boxed(lean_object* v_facet_50_, lean_object* v_f_51_, lean_object* v_inst_52_, lean_object* v_mod_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0(v_facet_50_, v_f_51_, v_inst_52_, v_mod_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec(v___y_56_);
lean_dec(v___y_55_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl___redArg(lean_object* v_facet_62_, lean_object* v_inst_63_, lean_object* v_inst_64_, lean_object* v_f_65_){
_start:
{
lean_object* v___f_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
lean_inc(v_inst_63_);
lean_inc(v_facet_62_);
v___f_66_ = lean_alloc_closure((void*)(l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_66_, 0, v_facet_62_);
lean_closure_set(v___f_66_, 1, v_f_65_);
lean_closure_set(v___f_66_, 2, v_inst_63_);
v___x_67_ = l_Lake_Module_keyword;
v___x_68_ = l_Lean_Name_append(v___x_67_, v_facet_62_);
v___x_69_ = 1;
v___x_70_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_70_, 0, lean_box(0));
lean_closure_set(v___x_70_, 1, v_inst_64_);
v___x_71_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_71_, 0, v___x_67_);
lean_ctor_set(v___x_71_, 1, v___f_66_);
lean_ctor_set(v___x_71_, 2, v_inst_63_);
lean_ctor_set(v___x_71_, 3, v___x_70_);
lean_ctor_set_uint8(v___x_71_, sizeof(void*)*4, v___x_69_);
lean_ctor_set_uint8(v___x_71_, sizeof(void*)*4 + 1, v___x_69_);
v___x_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_68_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkModuleFacetDecl(lean_object* v_00_u03b1_73_, lean_object* v_facet_74_, lean_object* v_inst_75_, lean_object* v_inst_76_, lean_object* v_inst_77_, lean_object* v_f_78_){
_start:
{
lean_object* v___f_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
lean_inc(v_inst_75_);
lean_inc(v_facet_74_);
v___f_79_ = lean_alloc_closure((void*)(l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_79_, 0, v_facet_74_);
lean_closure_set(v___f_79_, 1, v_f_78_);
lean_closure_set(v___f_79_, 2, v_inst_75_);
v___x_80_ = l_Lake_Module_keyword;
v___x_81_ = l_Lean_Name_append(v___x_80_, v_facet_74_);
v___x_82_ = 1;
v___x_83_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_83_, 0, lean_box(0));
lean_closure_set(v___x_83_, 1, v_inst_76_);
v___x_84_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_84_, 0, v___x_80_);
lean_ctor_set(v___x_84_, 1, v___f_79_);
lean_ctor_set(v___x_84_, 2, v_inst_75_);
lean_ctor_set(v___x_84_, 3, v___x_83_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*4, v___x_82_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*4 + 1, v___x_82_);
v___x_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_81_);
lean_ctor_set(v___x_85_, 1, v___x_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0(lean_object* v_x_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0___closed__0));
v___x_89_ = l_Lean_Name_str___override(v_x_87_, v___x_88_);
return v___x_89_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__16(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__15));
v___x_111_ = l_String_toRawSubstring_x27(v___x_110_);
return v___x_111_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__25));
v___x_128_ = l_String_toRawSubstring_x27(v___x_127_);
return v___x_128_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45(void){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = l_Array_mkArray0___redArg();
return v___x_154_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__49(void){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__48));
v___x_159_ = l_String_toRawSubstring_x27(v___x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl(lean_object* v_stx_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_204_; lean_object* v___y_205_; lean_object* v___y_206_; lean_object* v___y_207_; lean_object* v___y_208_; lean_object* v___y_209_; lean_object* v___y_210_; lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v___y_216_; lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3));
lean_inc(v_stx_197_);
v___x_225_ = l_Lean_Syntax_isOfKind(v_stx_197_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_227_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_197_, v___x_226_, v_a_198_, v_a_199_);
lean_dec(v_stx_197_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v___y_240_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v___y_253_; lean_object* v___y_254_; lean_object* v___y_255_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_350_; lean_object* v___y_351_; lean_object* v___y_352_; lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v___y_359_; lean_object* v___y_360_; lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___y_364_; uint8_t v___y_365_; lean_object* v___y_366_; lean_object* v___y_367_; lean_object* v___y_368_; lean_object* v___y_369_; lean_object* v___y_370_; lean_object* v___y_371_; lean_object* v___y_372_; lean_object* v___y_373_; lean_object* v___y_374_; lean_object* v_kw_401_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v___y_408_; lean_object* v___y_409_; lean_object* v___y_410_; lean_object* v___y_411_; lean_object* v___y_412_; lean_object* v___y_413_; lean_object* v___y_414_; lean_object* v_wds_x3f_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___y_472_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v_mod_x3f_475_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___x_519_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_536_; lean_object* v___x_547_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = l_Lean_Syntax_getArg(v_stx_197_, v___x_228_);
v___x_230_ = lean_unsigned_to_nat(1u);
v___x_231_ = l_Lean_Syntax_getArg(v_stx_197_, v___x_230_);
v___x_232_ = lean_unsigned_to_nat(2u);
v_kw_401_ = l_Lean_Syntax_getArg(v_stx_197_, v___x_232_);
v___x_469_ = lean_unsigned_to_nat(3u);
v___x_470_ = l_Lean_Syntax_getArg(v_stx_197_, v___x_469_);
lean_dec(v_stx_197_);
v___x_519_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66));
v___x_547_ = l_Lean_Syntax_getOptional_x3f(v___x_231_);
lean_dec(v___x_231_);
if (!lean_is_scalar(v___x_547_))
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_556_; 
v_val_549_ = lean_ctor_get(v___x_547_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_547_);
if (v_isSharedCheck_556_ == 0)
{
v___x_551_ = v___x_547_;
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v___x_547_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_554_; 
if (v_isShared_552_ == 0)
{
v___x_554_ = v___x_551_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_val_549_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
v___y_536_ = v___x_554_;
goto v___jp_535_;
}
}
}
else
{
lean_object* v___x_548_; 
v___x_548_ = lean_box(0);
v___y_536_ = v___x_548_;
goto v___jp_535_;
}
v___jp_233_:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
lean_inc_ref_n(v___y_249_, 2);
v___x_259_ = l_Array_append___redArg(v___y_249_, v___y_258_);
lean_dec_ref(v___y_258_);
lean_inc_n(v___y_235_, 6);
lean_inc_n(v___y_243_, 25);
v___x_260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_260_, 0, v___y_243_);
lean_ctor_set(v___x_260_, 1, v___y_235_);
lean_ctor_set(v___x_260_, 2, v___x_259_);
v___x_261_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
lean_inc_ref_n(v___y_245_, 6);
lean_inc_ref_n(v___y_256_, 11);
lean_inc_ref_n(v___y_238_, 14);
v___x_262_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_245_, v___x_261_);
v___x_263_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_264_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_264_, 0, v___y_243_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
v___x_265_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_266_ = l_Lean_Syntax_SepArray_ofElems(v___x_265_, v___y_234_);
lean_dec_ref(v___y_234_);
v___x_267_ = l_Array_append___redArg(v___y_249_, v___x_266_);
lean_dec_ref(v___x_266_);
v___x_268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_268_, 0, v___y_243_);
lean_ctor_set(v___x_268_, 1, v___y_235_);
lean_ctor_set(v___x_268_, 2, v___x_267_);
v___x_269_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_270_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_270_, 0, v___y_243_);
lean_ctor_set(v___x_270_, 1, v___x_269_);
v___x_271_ = l_Lean_Syntax_node3(v___y_243_, v___x_262_, v___x_264_, v___x_268_, v___x_270_);
v___x_272_ = l_Lean_Syntax_node1(v___y_243_, v___y_235_, v___x_271_);
lean_inc_n(v___y_246_, 9);
v___x_273_ = l_Lean_Syntax_node7(v___y_243_, v___y_248_, v___x_260_, v___x_272_, v___y_246_, v___y_246_, v___y_246_, v___y_246_, v___y_246_);
v___x_274_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_250_, 5);
v___x_275_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_250_, v___x_274_);
v___x_276_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_276_, 0, v___y_243_);
lean_ctor_set(v___x_276_, 1, v___x_274_);
v___x_277_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_278_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_250_, v___x_277_);
v___x_279_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_280_ = lean_box(2);
v___x_281_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v___y_235_);
lean_ctor_set(v___x_281_, 2, v___x_279_);
v___x_282_ = lean_mk_empty_array_with_capacity(v___x_232_);
v___x_283_ = lean_array_push(v___x_282_, v___y_251_);
v___x_284_ = lean_array_push(v___x_283_, v___x_281_);
v___x_285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_285_, 0, v___x_280_);
lean_ctor_set(v___x_285_, 1, v___x_278_);
lean_ctor_set(v___x_285_, 2, v___x_284_);
v___x_286_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_287_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_250_, v___x_286_);
v___x_288_ = l_Lean_Syntax_node2(v___y_243_, v___x_287_, v___y_246_, v___y_246_);
v___x_289_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_290_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_290_, 0, v___y_243_);
lean_ctor_set(v___x_290_, 1, v___x_289_);
v___x_291_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_292_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_245_, v___x_291_);
v___x_293_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__16, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__16_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__16);
v___x_294_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__18));
lean_inc(v___y_254_);
lean_inc(v___y_257_);
v___x_295_ = l_Lean_addMacroScope(v___y_257_, v___x_294_, v___y_254_);
v___x_296_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__19));
lean_inc_n(v___y_242_, 2);
v___x_297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
lean_ctor_set(v___x_297_, 1, v___y_242_);
v___x_298_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_298_, 0, v___y_243_);
lean_ctor_set(v___x_298_, 1, v___x_293_);
lean_ctor_set(v___x_298_, 2, v___x_295_);
lean_ctor_set(v___x_298_, 3, v___x_297_);
v___x_299_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20));
v___x_300_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_245_, v___x_299_);
v___x_301_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_302_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_245_, v___x_301_);
v___x_303_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_304_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_304_, 0, v___y_243_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_306_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_307_ = lean_box(0);
v___x_308_ = l_Lean_addMacroScope(v___y_257_, v___x_307_, v___y_254_);
v___x_309_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_310_ = l_Lean_Name_mkStr3(v___y_238_, v___y_256_, v___y_250_);
v___x_311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
v___x_312_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_313_ = l_Lean_Name_mkStr3(v___y_238_, v___x_312_, v___y_250_);
v___x_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
v___x_315_ = l_Lean_Name_mkStr2(v___y_238_, v___x_312_);
v___x_316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
v___x_317_ = l_Lean_Name_mkStr2(v___y_238_, v___y_256_);
v___x_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
v___x_319_ = l_Lean_Name_mkStr1(v___y_238_);
v___x_320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
v___x_321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___y_242_);
v___x_322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_322_, 0, v___x_318_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
v___x_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_316_);
lean_ctor_set(v___x_323_, 1, v___x_322_);
v___x_324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_324_, 0, v___x_314_);
lean_ctor_set(v___x_324_, 1, v___x_323_);
v___x_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_325_, 0, v___x_311_);
lean_ctor_set(v___x_325_, 1, v___x_324_);
v___x_326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_309_);
lean_ctor_set(v___x_326_, 1, v___x_325_);
v___x_327_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_327_, 0, v___y_243_);
lean_ctor_set(v___x_327_, 1, v___x_306_);
lean_ctor_set(v___x_327_, 2, v___x_308_);
lean_ctor_set(v___x_327_, 3, v___x_326_);
v___x_328_ = l_Lean_Syntax_node1(v___y_243_, v___x_305_, v___x_327_);
v___x_329_ = l_Lean_Syntax_node2(v___y_243_, v___x_302_, v___x_304_, v___x_328_);
v___x_330_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30));
v___x_331_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_245_, v___x_330_);
v___x_332_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_332_, 0, v___y_243_);
lean_ctor_set(v___x_332_, 1, v___x_330_);
v___x_333_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31));
v___x_334_ = l_Lean_Name_mkStr4(v___y_238_, v___y_256_, v___y_245_, v___x_333_);
v___x_335_ = l_Lean_Syntax_node1(v___y_243_, v___y_235_, v___y_237_);
v___x_336_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32));
v___x_337_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_337_, 0, v___y_243_);
lean_ctor_set(v___x_337_, 1, v___x_336_);
v___x_338_ = l_Lean_Syntax_node4(v___y_243_, v___x_334_, v___x_335_, v___y_246_, v___x_337_, v___y_240_);
v___x_339_ = l_Lean_Syntax_node2(v___y_243_, v___x_331_, v___x_332_, v___x_338_);
v___x_340_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_341_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_341_, 0, v___y_243_);
lean_ctor_set(v___x_341_, 1, v___x_340_);
v___x_342_ = l_Lean_Syntax_node3(v___y_243_, v___x_300_, v___x_329_, v___x_339_, v___x_341_);
v___x_343_ = l_Lean_Syntax_node3(v___y_243_, v___y_235_, v___y_253_, v___y_241_, v___x_342_);
v___x_344_ = l_Lean_Syntax_node2(v___y_243_, v___x_292_, v___x_298_, v___x_343_);
lean_inc(v___y_252_);
v___x_345_ = l_Lean_Syntax_node2(v___y_243_, v___y_252_, v___y_246_, v___y_246_);
if (lean_obj_tag(v___y_244_) == 1)
{
lean_object* v_val_346_; lean_object* v___x_347_; 
v_val_346_ = lean_ctor_get(v___y_244_, 0);
lean_inc(v_val_346_);
lean_dec_ref_known(v___y_244_, 1);
v___x_347_ = l_Array_mkArray1___redArg(v_val_346_);
v___y_201_ = v___x_275_;
v___y_202_ = v___y_235_;
v___y_203_ = v___y_236_;
v___y_204_ = v___x_276_;
v___y_205_ = v___x_288_;
v___y_206_ = v___y_239_;
v___y_207_ = v___x_290_;
v___y_208_ = v___y_243_;
v___y_209_ = v___x_285_;
v___y_210_ = v___x_345_;
v___y_211_ = v___y_247_;
v___y_212_ = v___y_249_;
v___y_213_ = v___y_255_;
v___y_214_ = v___x_344_;
v___y_215_ = v___x_273_;
v___y_216_ = v___x_347_;
goto v___jp_200_;
}
else
{
lean_object* v___x_348_; 
lean_dec(v___y_244_);
v___x_348_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_201_ = v___x_275_;
v___y_202_ = v___y_235_;
v___y_203_ = v___y_236_;
v___y_204_ = v___x_276_;
v___y_205_ = v___x_288_;
v___y_206_ = v___y_239_;
v___y_207_ = v___x_290_;
v___y_208_ = v___y_243_;
v___y_209_ = v___x_285_;
v___y_210_ = v___x_345_;
v___y_211_ = v___y_247_;
v___y_212_ = v___y_249_;
v___y_213_ = v___y_255_;
v___y_214_ = v___x_344_;
v___y_215_ = v___x_273_;
v___y_216_ = v___x_348_;
goto v___jp_200_;
}
}
v___jp_349_:
{
lean_object* v___x_375_; 
v___x_375_ = l_Lake_DSL_expandOptSimpleBinder(v___y_356_, v___y_354_, v___y_355_);
lean_dec_ref(v___y_354_);
if (lean_ptr_tag(v___x_375_) == 0)
{
lean_object* v_a_376_; lean_object* v_a_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_a_376_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_a_376_);
v_a_377_ = lean_ctor_get(v___x_375_, 1);
lean_inc(v_a_377_);
lean_dec_ref_known(v___x_375_, 2);
v___x_378_ = l_Lean_mkIdentFrom(v___y_351_, v___y_374_, v___y_365_);
v___x_379_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__36));
v___x_380_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__37));
lean_inc_n(v___y_361_, 3);
v___x_381_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_381_, 0, v___y_361_);
lean_ctor_set(v___x_381_, 1, v___x_380_);
v___x_382_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_383_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_383_, 0, v___y_361_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
lean_inc(v___y_371_);
lean_inc(v___y_364_);
v___x_384_ = l_Lean_Syntax_node5(v___y_361_, v___x_379_, v___y_364_, v___x_381_, v___y_351_, v___x_383_, v___y_371_);
v___x_385_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_367_, 2);
lean_inc_ref_n(v___y_372_, 2);
lean_inc_ref_n(v___y_357_, 2);
v___x_386_ = l_Lean_Name_mkStr4(v___y_357_, v___y_372_, v___y_367_, v___x_385_);
v___x_387_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_388_ = l_Lean_Name_mkStr4(v___y_357_, v___y_372_, v___y_367_, v___x_387_);
if (lean_obj_tag(v___y_368_) == 1)
{
lean_object* v_val_389_; lean_object* v___x_390_; 
v_val_389_ = lean_ctor_get(v___y_368_, 0);
lean_inc(v_val_389_);
lean_dec_ref_known(v___y_368_, 1);
v___x_390_ = l_Array_mkArray1___redArg(v_val_389_);
v___y_234_ = v___y_350_;
v___y_235_ = v___y_352_;
v___y_236_ = v___y_353_;
v___y_237_ = v_a_376_;
v___y_238_ = v___y_357_;
v___y_239_ = v___x_384_;
v___y_240_ = v___y_358_;
v___y_241_ = v___y_359_;
v___y_242_ = v___y_360_;
v___y_243_ = v___y_361_;
v___y_244_ = v___y_363_;
v___y_245_ = v___y_362_;
v___y_246_ = v___y_364_;
v___y_247_ = v___x_386_;
v___y_248_ = v___x_388_;
v___y_249_ = v___y_366_;
v___y_250_ = v___y_367_;
v___y_251_ = v___x_378_;
v___y_252_ = v___y_370_;
v___y_253_ = v___y_371_;
v___y_254_ = v___y_369_;
v___y_255_ = v_a_377_;
v___y_256_ = v___y_372_;
v___y_257_ = v___y_373_;
v___y_258_ = v___x_390_;
goto v___jp_233_;
}
else
{
lean_object* v___x_391_; 
lean_dec(v___y_368_);
v___x_391_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_234_ = v___y_350_;
v___y_235_ = v___y_352_;
v___y_236_ = v___y_353_;
v___y_237_ = v_a_376_;
v___y_238_ = v___y_357_;
v___y_239_ = v___x_384_;
v___y_240_ = v___y_358_;
v___y_241_ = v___y_359_;
v___y_242_ = v___y_360_;
v___y_243_ = v___y_361_;
v___y_244_ = v___y_363_;
v___y_245_ = v___y_362_;
v___y_246_ = v___y_364_;
v___y_247_ = v___x_386_;
v___y_248_ = v___x_388_;
v___y_249_ = v___y_366_;
v___y_250_ = v___y_367_;
v___y_251_ = v___x_378_;
v___y_252_ = v___y_370_;
v___y_253_ = v___y_371_;
v___y_254_ = v___y_369_;
v___y_255_ = v_a_377_;
v___y_256_ = v___y_372_;
v___y_257_ = v___y_373_;
v___y_258_ = v___x_391_;
goto v___jp_233_;
}
}
else
{
lean_object* v_a_392_; lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_400_; 
lean_dec(v___y_374_);
lean_dec(v___y_373_);
lean_dec(v___y_371_);
lean_dec(v___y_369_);
lean_dec(v___y_368_);
lean_dec(v___y_364_);
lean_dec(v___y_363_);
lean_dec(v___y_361_);
lean_dec(v___y_359_);
lean_dec(v___y_358_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
v_a_392_ = lean_ctor_get(v___x_375_, 0);
v_a_393_ = lean_ctor_get(v___x_375_, 1);
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_400_ == 0)
{
v___x_395_ = v___x_375_;
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_inc(v_a_392_);
lean_dec(v___x_375_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_398_; 
if (v_isShared_396_ == 0)
{
v___x_398_ = v___x_395_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_a_392_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_a_393_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
v___jp_402_:
{
lean_object* v_methods_418_; lean_object* v_quotContext_419_; lean_object* v_currMacroScope_420_; lean_object* v_currRecDepth_421_; lean_object* v_maxRecDepth_422_; lean_object* v_ref_423_; lean_object* v_ref_424_; lean_object* v___x_425_; uint8_t v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v_methods_418_ = lean_ctor_get(v___y_416_, 0);
v_quotContext_419_ = lean_ctor_get(v___y_416_, 1);
v_currMacroScope_420_ = lean_ctor_get(v___y_416_, 2);
v_currRecDepth_421_ = lean_ctor_get(v___y_416_, 3);
v_maxRecDepth_422_ = lean_ctor_get(v___y_416_, 4);
v_ref_423_ = lean_ctor_get(v___y_416_, 5);
v_ref_424_ = l_Lean_replaceRef(v_kw_401_, v_ref_423_);
lean_dec(v_kw_401_);
lean_inc(v_ref_424_);
lean_inc(v_maxRecDepth_422_);
lean_inc(v_currRecDepth_421_);
lean_inc_n(v_currMacroScope_420_, 2);
lean_inc_n(v_quotContext_419_, 2);
lean_inc(v_methods_418_);
v___x_425_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_425_, 0, v_methods_418_);
lean_ctor_set(v___x_425_, 1, v_quotContext_419_);
lean_ctor_set(v___x_425_, 2, v_currMacroScope_420_);
lean_ctor_set(v___x_425_, 3, v_currRecDepth_421_);
lean_ctor_set(v___x_425_, 4, v_maxRecDepth_422_);
lean_ctor_set(v___x_425_, 5, v_ref_424_);
v___x_426_ = 0;
v___x_427_ = l_Lean_SourceInfo_fromRef(v_ref_424_, v___x_426_);
lean_dec(v_ref_424_);
v___x_428_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41));
lean_inc_ref_n(v___y_403_, 2);
lean_inc_ref_n(v___y_413_, 3);
lean_inc_ref_n(v___y_411_, 3);
v___x_429_ = l_Lean_Name_mkStr4(v___y_411_, v___y_413_, v___y_403_, v___x_428_);
v___x_430_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42));
v___x_431_ = l_Lean_Name_mkStr4(v___y_411_, v___y_413_, v___y_403_, v___x_430_);
v___x_432_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_433_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___x_427_, 5);
v___x_434_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_434_, 0, v___x_427_);
lean_ctor_set(v___x_434_, 1, v___x_432_);
lean_ctor_set(v___x_434_, 2, v___x_433_);
lean_inc_ref_n(v___x_434_, 2);
v___x_435_ = l_Lean_Syntax_node1(v___x_427_, v___x_431_, v___x_434_);
v___x_436_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46));
v___x_437_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47));
v___x_438_ = l_Lean_Name_mkStr4(v___y_411_, v___y_413_, v___x_436_, v___x_437_);
v___x_439_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__49, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__49_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__49);
v___x_440_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__51));
v___x_441_ = l_Lean_addMacroScope(v_quotContext_419_, v___x_440_, v_currMacroScope_420_);
v___x_442_ = lean_box(0);
v___x_443_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_443_, 0, v___x_427_);
lean_ctor_set(v___x_443_, 1, v___x_439_);
lean_ctor_set(v___x_443_, 2, v___x_441_);
lean_ctor_set(v___x_443_, 3, v___x_442_);
v___x_444_ = l_Lean_Syntax_node2(v___x_427_, v___x_438_, v___x_443_, v___x_434_);
v___x_445_ = l_Lean_Syntax_node2(v___x_427_, v___x_429_, v___x_435_, v___x_444_);
v___x_446_ = lean_mk_empty_array_with_capacity(v___x_230_);
v___x_447_ = lean_array_push(v___x_446_, v___x_445_);
v___x_448_ = l_Lake_DSL_expandAttrs(v___y_406_);
v___x_449_ = l_Array_append___redArg(v___x_447_, v___x_448_);
lean_dec_ref(v___x_448_);
v___x_450_ = l_Lake_DSL_expandIdentOrStrAsIdent(v___y_414_);
v___x_451_ = l_Lean_TSyntax_getId(v___x_450_);
lean_inc(v___x_451_);
lean_inc(v___x_450_);
v___x_452_ = l_Lake_Name_quoteFrom(v___x_450_, v___x_451_, v___x_426_);
v___x_453_ = l_Lean_Name_hasMacroScopes(v___x_451_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; 
v___x_454_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0(v___x_451_);
lean_inc(v_quotContext_419_);
lean_inc(v_currMacroScope_420_);
v___y_350_ = v___x_449_;
v___y_351_ = v___x_450_;
v___y_352_ = v___x_432_;
v___y_353_ = v___y_404_;
v___y_354_ = v___x_425_;
v___y_355_ = v___y_417_;
v___y_356_ = v___y_410_;
v___y_357_ = v___y_411_;
v___y_358_ = v___y_412_;
v___y_359_ = v___x_452_;
v___y_360_ = v___x_442_;
v___y_361_ = v___x_427_;
v___y_362_ = v___y_403_;
v___y_363_ = v_wds_x3f_415_;
v___y_364_ = v___x_434_;
v___y_365_ = v___x_426_;
v___y_366_ = v___x_433_;
v___y_367_ = v___y_405_;
v___y_368_ = v___y_409_;
v___y_369_ = v_currMacroScope_420_;
v___y_370_ = v___y_408_;
v___y_371_ = v___y_407_;
v___y_372_ = v___y_413_;
v___y_373_ = v_quotContext_419_;
v___y_374_ = v___x_454_;
goto v___jp_349_;
}
else
{
lean_object* v_view_455_; lean_object* v_name_456_; lean_object* v_imported_457_; lean_object* v_ctx_458_; lean_object* v_scopes_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_468_; 
v_view_455_ = l_Lean_extractMacroScopes(v___x_451_);
v_name_456_ = lean_ctor_get(v_view_455_, 0);
v_imported_457_ = lean_ctor_get(v_view_455_, 1);
v_ctx_458_ = lean_ctor_get(v_view_455_, 2);
v_scopes_459_ = lean_ctor_get(v_view_455_, 3);
v_isSharedCheck_468_ = !lean_is_exclusive(v_view_455_);
if (v_isSharedCheck_468_ == 0)
{
v___x_461_ = v_view_455_;
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_scopes_459_);
lean_inc(v_ctx_458_);
lean_inc(v_imported_457_);
lean_inc(v_name_456_);
lean_dec(v_view_455_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v___x_465_; 
v___x_463_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___lam__0(v_name_456_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v___x_463_);
v___x_465_ = v___x_461_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_463_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_imported_457_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_ctx_458_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v_scopes_459_);
v___x_465_ = v_reuseFailAlloc_467_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_466_; 
v___x_466_ = l_Lean_MacroScopesView_review(v___x_465_);
lean_inc(v_quotContext_419_);
lean_inc(v_currMacroScope_420_);
v___y_350_ = v___x_449_;
v___y_351_ = v___x_450_;
v___y_352_ = v___x_432_;
v___y_353_ = v___y_404_;
v___y_354_ = v___x_425_;
v___y_355_ = v___y_417_;
v___y_356_ = v___y_410_;
v___y_357_ = v___y_411_;
v___y_358_ = v___y_412_;
v___y_359_ = v___x_452_;
v___y_360_ = v___x_442_;
v___y_361_ = v___x_427_;
v___y_362_ = v___y_403_;
v___y_363_ = v_wds_x3f_415_;
v___y_364_ = v___x_434_;
v___y_365_ = v___x_426_;
v___y_366_ = v___x_433_;
v___y_367_ = v___y_405_;
v___y_368_ = v___y_409_;
v___y_369_ = v_currMacroScope_420_;
v___y_370_ = v___y_408_;
v___y_371_ = v___y_407_;
v___y_372_ = v___y_413_;
v___y_373_ = v_quotContext_419_;
v___y_374_ = v___x_466_;
goto v___jp_349_;
}
}
}
}
v___jp_471_:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_478_ = l_Lean_Syntax_getArg(v___x_470_, v___x_232_);
v___x_479_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_480_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_481_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_482_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56));
lean_inc(v___x_478_);
v___x_483_ = l_Lean_Syntax_isOfKind(v___x_478_, v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; lean_object* v___x_485_; 
lean_dec(v___x_478_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_484_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_485_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_484_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_485_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v___x_489_; 
v___x_486_ = l_Lean_Syntax_getArg(v___x_470_, v___x_469_);
v___x_487_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_488_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59));
lean_inc(v___x_486_);
v___x_489_ = l_Lean_Syntax_isOfKind(v___x_486_, v___x_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_490_; lean_object* v___x_491_; 
lean_dec(v___x_486_);
lean_dec(v___x_478_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_490_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_491_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_490_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_491_;
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_492_ = l_Lean_Syntax_getArg(v___x_486_, v___x_232_);
v___x_493_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62));
lean_inc(v___x_492_);
v___x_494_ = l_Lean_Syntax_isOfKind(v___x_492_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___x_496_; 
lean_dec(v___x_492_);
lean_dec(v___x_486_);
lean_dec(v___x_478_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_495_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_496_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_495_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_496_;
}
else
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = l_Lean_Syntax_getArg(v___x_492_, v___x_228_);
v___x_498_ = l_Lean_Syntax_matchesNull(v___x_497_, v___x_228_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; lean_object* v___x_500_; 
lean_dec(v___x_492_);
lean_dec(v___x_486_);
lean_dec(v___x_478_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_499_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_500_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_499_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = l_Lean_Syntax_getArg(v___x_492_, v___x_230_);
lean_dec(v___x_492_);
v___x_502_ = l_Lean_Syntax_matchesNull(v___x_501_, v___x_228_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_504_; 
lean_dec(v___x_486_);
lean_dec(v___x_478_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_503_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_504_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_503_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_504_;
}
else
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_505_ = l_Lean_Syntax_getArg(v___x_478_, v___x_230_);
lean_dec(v___x_478_);
v___x_506_ = l_Lean_Syntax_getArg(v___x_486_, v___x_230_);
v___x_507_ = l_Lean_Syntax_getArg(v___x_486_, v___x_469_);
lean_dec(v___x_486_);
v___x_508_ = l_Lean_Syntax_isNone(v___x_507_);
if (v___x_508_ == 0)
{
uint8_t v___x_509_; 
lean_inc(v___x_507_);
v___x_509_ = l_Lean_Syntax_matchesNull(v___x_507_, v___x_230_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; lean_object* v___x_511_; 
lean_dec(v___x_507_);
lean_dec(v___x_506_);
lean_dec(v___x_505_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_510_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_511_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_510_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_511_;
}
else
{
lean_object* v_wds_x3f_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v_wds_x3f_512_ = l_Lean_Syntax_getArg(v___x_507_, v___x_228_);
lean_dec(v___x_507_);
v___x_513_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_512_);
v___x_514_ = l_Lean_Syntax_isOfKind(v_wds_x3f_512_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; 
lean_dec(v_wds_x3f_512_);
lean_dec(v___x_506_);
lean_dec(v___x_505_);
lean_dec(v_mod_x3f_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec(v___y_472_);
lean_dec(v_kw_401_);
v___x_515_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_516_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_515_, v___y_476_, v___y_477_);
lean_dec(v___x_470_);
return v___x_516_;
}
else
{
lean_object* v___x_517_; 
lean_dec(v___x_470_);
v___x_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_517_, 0, v_wds_x3f_512_);
v___y_403_ = v___x_481_;
v___y_404_ = v___x_488_;
v___y_405_ = v___x_487_;
v___y_406_ = v___y_472_;
v___y_407_ = v___x_505_;
v___y_408_ = v___x_493_;
v___y_409_ = v___y_473_;
v___y_410_ = v_mod_x3f_475_;
v___y_411_ = v___x_479_;
v___y_412_ = v___x_506_;
v___y_413_ = v___x_480_;
v___y_414_ = v___y_474_;
v_wds_x3f_415_ = v___x_517_;
v___y_416_ = v___y_476_;
v___y_417_ = v___y_477_;
goto v___jp_402_;
}
}
}
else
{
lean_object* v___x_518_; 
lean_dec(v___x_507_);
lean_dec(v___x_470_);
v___x_518_ = lean_box(0);
v___y_403_ = v___x_481_;
v___y_404_ = v___x_488_;
v___y_405_ = v___x_487_;
v___y_406_ = v___y_472_;
v___y_407_ = v___x_505_;
v___y_408_ = v___x_493_;
v___y_409_ = v___y_473_;
v___y_410_ = v_mod_x3f_475_;
v___y_411_ = v___x_479_;
v___y_412_ = v___x_506_;
v___y_413_ = v___x_480_;
v___y_414_ = v___y_474_;
v_wds_x3f_415_ = v___x_518_;
v___y_416_ = v___y_476_;
v___y_417_ = v___y_477_;
goto v___jp_402_;
}
}
}
}
}
}
}
v___jp_520_:
{
uint8_t v___x_523_; 
lean_inc(v___x_470_);
v___x_523_ = l_Lean_Syntax_isOfKind(v___x_470_, v___x_519_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; lean_object* v___x_525_; 
lean_dec(v___y_522_);
lean_dec(v___y_521_);
lean_dec(v_kw_401_);
v___x_524_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_525_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_524_, v_a_198_, v_a_199_);
lean_dec(v___x_470_);
return v___x_525_;
}
else
{
lean_object* v_nameStx_526_; lean_object* v___x_527_; uint8_t v___x_528_; 
v_nameStx_526_ = l_Lean_Syntax_getArg(v___x_470_, v___x_228_);
v___x_527_ = l_Lean_Syntax_getArg(v___x_470_, v___x_230_);
v___x_528_ = l_Lean_Syntax_isNone(v___x_527_);
if (v___x_528_ == 0)
{
uint8_t v___x_529_; 
lean_inc(v___x_527_);
v___x_529_ = l_Lean_Syntax_matchesNull(v___x_527_, v___x_230_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; lean_object* v___x_531_; 
lean_dec(v___x_527_);
lean_dec(v_nameStx_526_);
lean_dec(v___y_522_);
lean_dec(v___y_521_);
lean_dec(v_kw_401_);
v___x_530_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__4));
v___x_531_ = l_Lean_Macro_throwErrorAt___redArg(v___x_470_, v___x_530_, v_a_198_, v_a_199_);
lean_dec(v___x_470_);
return v___x_531_;
}
else
{
lean_object* v_mod_x3f_532_; lean_object* v___x_533_; 
v_mod_x3f_532_ = l_Lean_Syntax_getArg(v___x_527_, v___x_228_);
lean_dec(v___x_527_);
v___x_533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_533_, 0, v_mod_x3f_532_);
v___y_472_ = v___y_521_;
v___y_473_ = v___y_522_;
v___y_474_ = v_nameStx_526_;
v_mod_x3f_475_ = v___x_533_;
v___y_476_ = v_a_198_;
v___y_477_ = v_a_199_;
goto v___jp_471_;
}
}
else
{
lean_object* v___x_534_; 
lean_dec(v___x_527_);
v___x_534_ = lean_box(0);
v___y_472_ = v___y_521_;
v___y_473_ = v___y_522_;
v___y_474_ = v_nameStx_526_;
v_mod_x3f_475_ = v___x_534_;
v___y_476_ = v_a_198_;
v___y_477_ = v_a_199_;
goto v___jp_471_;
}
}
}
v___jp_535_:
{
lean_object* v___x_537_; 
v___x_537_ = l_Lean_Syntax_getOptional_x3f(v___x_229_);
lean_dec(v___x_229_);
if (!lean_is_scalar(v___x_537_))
{
lean_object* v_val_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_546_; 
v_val_539_ = lean_ctor_get(v___x_537_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_537_);
if (v_isSharedCheck_546_ == 0)
{
v___x_541_ = v___x_537_;
v_isShared_542_ = v_isSharedCheck_546_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_val_539_);
lean_dec(v___x_537_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_546_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_544_; 
if (v_isShared_542_ == 0)
{
v___x_544_ = v___x_541_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_val_539_);
v___x_544_ = v_reuseFailAlloc_545_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
v___y_521_ = v___y_536_;
v___y_522_ = v___x_544_;
goto v___jp_520_;
}
}
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_box(0);
v___y_521_ = v___y_536_;
v___y_522_ = v___x_538_;
goto v___jp_520_;
}
}
}
v___jp_200_:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
lean_inc_ref(v___y_212_);
v___x_217_ = l_Array_append___redArg(v___y_212_, v___y_216_);
lean_dec_ref(v___y_216_);
lean_inc_n(v___y_202_, 2);
lean_inc_n(v___y_208_, 4);
v___x_218_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_218_, 0, v___y_208_);
lean_ctor_set(v___x_218_, 1, v___y_202_);
lean_ctor_set(v___x_218_, 2, v___x_217_);
lean_inc(v___y_203_);
v___x_219_ = l_Lean_Syntax_node4(v___y_208_, v___y_203_, v___y_207_, v___y_214_, v___y_210_, v___x_218_);
v___x_220_ = l_Lean_Syntax_node4(v___y_208_, v___y_201_, v___y_204_, v___y_209_, v___y_205_, v___x_219_);
v___x_221_ = l_Lean_Syntax_node2(v___y_208_, v___y_211_, v___y_215_, v___x_220_);
v___x_222_ = l_Lean_Syntax_node2(v___y_208_, v___y_202_, v___y_206_, v___x_221_);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
lean_ctor_set(v___x_223_, 1, v___y_213_);
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___boxed(lean_object* v_stx_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl(v_stx_557_, v_a_558_, v_a_559_);
lean_dec_ref(v_a_558_);
return v_res_560_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1(){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_589_ = l_Lean_Elab_macroAttribute;
v___x_590_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__3));
v___x_591_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___closed__10));
v___x_592_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_589_, v___x_590_, v___x_591_, v___x_592_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___boxed(lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1();
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0(lean_object* v_facet_597_, lean_object* v_f_598_, lean_object* v_inst_599_, lean_object* v_pkg_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
lean_object* v_keyName_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; lean_object* v___x_617_; 
v_keyName_608_ = lean_ctor_get(v_pkg_600_, 2);
v___x_609_ = l_Lake_Package_keyword;
v___x_610_ = l_Lean_Name_append(v___x_609_, v_facet_597_);
lean_inc(v_keyName_608_);
v___x_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_611_, 0, v_keyName_608_);
lean_inc_ref(v_pkg_600_);
v___x_612_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
lean_ctor_set(v___x_612_, 1, v___x_609_);
lean_ctor_set(v___x_612_, 2, v_pkg_600_);
lean_ctor_set(v___x_612_, 3, v___x_610_);
v___x_613_ = l_Lake_BuildInfo_key(v___x_612_);
v___x_614_ = l_Lake_BuildKey_toSimpleString(v___x_613_);
v___x_615_ = lean_apply_1(v_f_598_, v_pkg_600_);
v___x_616_ = 0;
v___x_617_ = l_Lake_ensureJob___redArg(v_inst_599_, v___x_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
if (lean_ptr_tag(v___x_617_) == 0)
{
lean_object* v_a_618_; lean_object* v_a_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_642_; 
v_a_618_ = lean_ctor_get(v___x_617_, 0);
v_a_619_ = lean_ctor_get(v___x_617_, 1);
v_isSharedCheck_642_ = !lean_is_exclusive(v___x_617_);
if (v_isSharedCheck_642_ == 0)
{
v___x_621_ = v___x_617_;
v_isShared_622_ = v_isSharedCheck_642_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_a_619_);
lean_inc(v_a_618_);
lean_dec(v___x_617_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_642_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
lean_object* v_task_623_; lean_object* v_kind_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_640_; 
v_task_623_ = lean_ctor_get(v_a_618_, 0);
v_kind_624_ = lean_ctor_get(v_a_618_, 1);
v_isSharedCheck_640_ = !lean_is_exclusive(v_a_618_);
if (v_isSharedCheck_640_ == 0)
{
lean_object* v_unused_641_; 
v_unused_641_ = lean_ctor_get(v_a_618_, 2);
lean_dec(v_unused_641_);
v___x_626_ = v_a_618_;
v_isShared_627_ = v_isSharedCheck_640_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_kind_624_);
lean_inc(v_task_623_);
lean_dec(v_a_618_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_640_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v_registeredJobs_628_; lean_object* v_job_630_; 
v_registeredJobs_628_ = lean_ctor_get(v___y_605_, 4);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 2, v___x_614_);
v_job_630_ = v___x_626_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_task_623_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_kind_624_);
lean_ctor_set(v_reuseFailAlloc_639_, 2, v___x_614_);
v_job_630_ = v_reuseFailAlloc_639_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_ctor_set_uint8(v_job_630_, sizeof(void*)*3, v___x_616_);
v___x_631_ = lean_st_ref_take(v_registeredJobs_628_);
lean_inc_ref(v_job_630_);
v___x_632_ = l_Lake_Job_toOpaque___redArg(v_job_630_);
v___x_633_ = lean_array_push(v___x_631_, v___x_632_);
v___x_634_ = lean_st_ref_put(v_registeredJobs_628_, v___x_633_);
v___x_635_ = l_Lake_Job_renew___redArg(v_job_630_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 0, v___x_635_);
v___x_637_ = v___x_621_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_a_619_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_614_);
return v___x_617_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0___boxed(lean_object* v_facet_643_, lean_object* v_f_644_, lean_object* v_inst_645_, lean_object* v_pkg_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0(v_facet_643_, v_f_644_, v_inst_645_, v_pkg_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec(v___y_648_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl___redArg(lean_object* v_facet_655_, lean_object* v_inst_656_, lean_object* v_inst_657_, lean_object* v_f_658_){
_start:
{
lean_object* v___f_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
lean_inc(v_inst_656_);
lean_inc(v_facet_655_);
v___f_659_ = lean_alloc_closure((void*)(l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_659_, 0, v_facet_655_);
lean_closure_set(v___f_659_, 1, v_f_658_);
lean_closure_set(v___f_659_, 2, v_inst_656_);
v___x_660_ = l_Lake_Package_keyword;
v___x_661_ = l_Lean_Name_append(v___x_660_, v_facet_655_);
v___x_662_ = 1;
v___x_663_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_663_, 0, lean_box(0));
lean_closure_set(v___x_663_, 1, v_inst_657_);
v___x_664_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_664_, 0, v___x_660_);
lean_ctor_set(v___x_664_, 1, v___f_659_);
lean_ctor_set(v___x_664_, 2, v_inst_656_);
lean_ctor_set(v___x_664_, 3, v___x_663_);
lean_ctor_set_uint8(v___x_664_, sizeof(void*)*4, v___x_662_);
lean_ctor_set_uint8(v___x_664_, sizeof(void*)*4 + 1, v___x_662_);
v___x_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_665_, 0, v___x_661_);
lean_ctor_set(v___x_665_, 1, v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkPackageFacetDecl(lean_object* v_00_u03b1_666_, lean_object* v_facet_667_, lean_object* v_inst_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_f_671_){
_start:
{
lean_object* v___f_672_; lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
lean_inc(v_inst_668_);
lean_inc(v_facet_667_);
v___f_672_ = lean_alloc_closure((void*)(l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_672_, 0, v_facet_667_);
lean_closure_set(v___f_672_, 1, v_f_671_);
lean_closure_set(v___f_672_, 2, v_inst_668_);
v___x_673_ = l_Lake_Package_keyword;
v___x_674_ = l_Lean_Name_append(v___x_673_, v_facet_667_);
v___x_675_ = 1;
v___x_676_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_676_, 0, lean_box(0));
lean_closure_set(v___x_676_, 1, v_inst_669_);
v___x_677_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_677_, 0, v___x_673_);
lean_ctor_set(v___x_677_, 1, v___f_672_);
lean_ctor_set(v___x_677_, 2, v_inst_668_);
lean_ctor_set(v___x_677_, 3, v___x_676_);
lean_ctor_set_uint8(v___x_677_, sizeof(void*)*4, v___x_675_);
lean_ctor_set_uint8(v___x_677_, sizeof(void*)*4 + 1, v___x_675_);
v___x_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_678_, 0, v___x_674_);
lean_ctor_set(v___x_678_, 1, v___x_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0(lean_object* v_x_680_){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_681_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0___closed__0));
v___x_682_ = l_Lean_Name_str___override(v_x_680_, v___x_681_);
return v___x_682_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__4(void){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_690_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__3));
v___x_691_ = l_String_toRawSubstring_x27(v___x_690_);
return v___x_691_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__12(void){
_start:
{
lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_706_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__11));
v___x_707_ = l_String_toRawSubstring_x27(v___x_706_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl(lean_object* v_stx_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_739_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1));
lean_inc(v_stx_712_);
v___x_740_ = l_Lean_Syntax_isOfKind(v_stx_712_, v___x_739_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__2));
v___x_742_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_712_, v___x_741_, v_a_713_, v_a_714_);
lean_dec(v_stx_712_);
return v___x_742_;
}
else
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v___y_753_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_865_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___y_868_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; uint8_t v___y_888_; lean_object* v___y_889_; lean_object* v_kw_916_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; lean_object* v___y_929_; lean_object* v_wds_x3f_930_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v_pkg_x3f_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___x_1034_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1051_; lean_object* v___x_1062_; 
v___x_743_ = lean_unsigned_to_nat(0u);
v___x_744_ = l_Lean_Syntax_getArg(v_stx_712_, v___x_743_);
v___x_745_ = lean_unsigned_to_nat(1u);
v___x_746_ = l_Lean_Syntax_getArg(v_stx_712_, v___x_745_);
v___x_747_ = lean_unsigned_to_nat(2u);
v_kw_916_ = l_Lean_Syntax_getArg(v_stx_712_, v___x_747_);
v___x_984_ = lean_unsigned_to_nat(3u);
v___x_985_ = l_Lean_Syntax_getArg(v_stx_712_, v___x_984_);
lean_dec(v_stx_712_);
v___x_1034_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66));
v___x_1062_ = l_Lean_Syntax_getOptional_x3f(v___x_746_);
lean_dec(v___x_746_);
if (!lean_is_scalar(v___x_1062_))
{
lean_object* v_val_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1071_; 
v_val_1064_ = lean_ctor_get(v___x_1062_, 0);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1062_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1066_ = v___x_1062_;
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_val_1064_);
lean_dec(v___x_1062_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1069_; 
if (v_isShared_1067_ == 0)
{
v___x_1069_ = v___x_1066_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_val_1064_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
v___y_1051_ = v___x_1069_;
goto v___jp_1050_;
}
}
}
else
{
lean_object* v___x_1063_; 
v___x_1063_ = lean_box(0);
v___y_1051_ = v___x_1063_;
goto v___jp_1050_;
}
v___jp_748_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
lean_inc_ref_n(v___y_755_, 2);
v___x_774_ = l_Array_append___redArg(v___y_755_, v___y_773_);
lean_dec_ref(v___y_773_);
lean_inc_n(v___y_766_, 6);
lean_inc_n(v___y_763_, 25);
v___x_775_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_775_, 0, v___y_763_);
lean_ctor_set(v___x_775_, 1, v___y_766_);
lean_ctor_set(v___x_775_, 2, v___x_774_);
v___x_776_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
lean_inc_ref_n(v___y_756_, 6);
lean_inc_ref_n(v___y_758_, 11);
lean_inc_ref_n(v___y_757_, 14);
v___x_777_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_756_, v___x_776_);
v___x_778_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_779_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_779_, 0, v___y_763_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_781_ = l_Lean_Syntax_SepArray_ofElems(v___x_780_, v___y_760_);
lean_dec_ref(v___y_760_);
v___x_782_ = l_Array_append___redArg(v___y_755_, v___x_781_);
lean_dec_ref(v___x_781_);
v___x_783_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_783_, 0, v___y_763_);
lean_ctor_set(v___x_783_, 1, v___y_766_);
lean_ctor_set(v___x_783_, 2, v___x_782_);
v___x_784_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_785_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_785_, 0, v___y_763_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
v___x_786_ = l_Lean_Syntax_node3(v___y_763_, v___x_777_, v___x_779_, v___x_783_, v___x_785_);
v___x_787_ = l_Lean_Syntax_node1(v___y_763_, v___y_766_, v___x_786_);
lean_inc_n(v___y_767_, 9);
v___x_788_ = l_Lean_Syntax_node7(v___y_763_, v___y_761_, v___x_775_, v___x_787_, v___y_767_, v___y_767_, v___y_767_, v___y_767_, v___y_767_);
v___x_789_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_769_, 5);
v___x_790_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_769_, v___x_789_);
v___x_791_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_791_, 0, v___y_763_);
lean_ctor_set(v___x_791_, 1, v___x_789_);
v___x_792_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_793_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_769_, v___x_792_);
v___x_794_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_795_ = lean_box(2);
v___x_796_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
lean_ctor_set(v___x_796_, 1, v___y_766_);
lean_ctor_set(v___x_796_, 2, v___x_794_);
v___x_797_ = lean_mk_empty_array_with_capacity(v___x_747_);
v___x_798_ = lean_array_push(v___x_797_, v___y_762_);
v___x_799_ = lean_array_push(v___x_798_, v___x_796_);
v___x_800_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_800_, 0, v___x_795_);
lean_ctor_set(v___x_800_, 1, v___x_793_);
lean_ctor_set(v___x_800_, 2, v___x_799_);
v___x_801_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_802_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_769_, v___x_801_);
v___x_803_ = l_Lean_Syntax_node2(v___y_763_, v___x_802_, v___y_767_, v___y_767_);
v___x_804_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_805_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_805_, 0, v___y_763_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
v___x_806_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_807_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_756_, v___x_806_);
v___x_808_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__4, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__4_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__4);
v___x_809_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__6));
lean_inc(v___y_772_);
lean_inc(v___y_752_);
v___x_810_ = l_Lean_addMacroScope(v___y_752_, v___x_809_, v___y_772_);
v___x_811_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__7));
lean_inc_n(v___y_754_, 2);
v___x_812_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
lean_ctor_set(v___x_812_, 1, v___y_754_);
v___x_813_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_813_, 0, v___y_763_);
lean_ctor_set(v___x_813_, 1, v___x_808_);
lean_ctor_set(v___x_813_, 2, v___x_810_);
lean_ctor_set(v___x_813_, 3, v___x_812_);
v___x_814_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20));
v___x_815_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_756_, v___x_814_);
v___x_816_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_817_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_756_, v___x_816_);
v___x_818_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_819_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_819_, 0, v___y_763_);
lean_ctor_set(v___x_819_, 1, v___x_818_);
v___x_820_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_821_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_822_ = lean_box(0);
v___x_823_ = l_Lean_addMacroScope(v___y_752_, v___x_822_, v___y_772_);
v___x_824_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_825_ = l_Lean_Name_mkStr3(v___y_757_, v___y_758_, v___y_769_);
v___x_826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
v___x_827_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_828_ = l_Lean_Name_mkStr3(v___y_757_, v___x_827_, v___y_769_);
v___x_829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
v___x_830_ = l_Lean_Name_mkStr2(v___y_757_, v___x_827_);
v___x_831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
v___x_832_ = l_Lean_Name_mkStr2(v___y_757_, v___y_758_);
v___x_833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
v___x_834_ = l_Lean_Name_mkStr1(v___y_757_);
v___x_835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
v___x_836_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
lean_ctor_set(v___x_836_, 1, v___y_754_);
v___x_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_833_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
v___x_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_831_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_829_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_840_, 0, v___x_826_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
v___x_841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_841_, 0, v___x_824_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
v___x_842_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_842_, 0, v___y_763_);
lean_ctor_set(v___x_842_, 1, v___x_821_);
lean_ctor_set(v___x_842_, 2, v___x_823_);
lean_ctor_set(v___x_842_, 3, v___x_841_);
v___x_843_ = l_Lean_Syntax_node1(v___y_763_, v___x_820_, v___x_842_);
v___x_844_ = l_Lean_Syntax_node2(v___y_763_, v___x_817_, v___x_819_, v___x_843_);
v___x_845_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30));
v___x_846_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_756_, v___x_845_);
v___x_847_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_847_, 0, v___y_763_);
lean_ctor_set(v___x_847_, 1, v___x_845_);
v___x_848_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31));
v___x_849_ = l_Lean_Name_mkStr4(v___y_757_, v___y_758_, v___y_756_, v___x_848_);
v___x_850_ = l_Lean_Syntax_node1(v___y_763_, v___y_766_, v___y_751_);
v___x_851_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32));
v___x_852_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_852_, 0, v___y_763_);
lean_ctor_set(v___x_852_, 1, v___x_851_);
v___x_853_ = l_Lean_Syntax_node4(v___y_763_, v___x_849_, v___x_850_, v___y_767_, v___x_852_, v___y_750_);
v___x_854_ = l_Lean_Syntax_node2(v___y_763_, v___x_846_, v___x_847_, v___x_853_);
v___x_855_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_856_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_856_, 0, v___y_763_);
lean_ctor_set(v___x_856_, 1, v___x_855_);
v___x_857_ = l_Lean_Syntax_node3(v___y_763_, v___x_815_, v___x_844_, v___x_854_, v___x_856_);
v___x_858_ = l_Lean_Syntax_node3(v___y_763_, v___y_766_, v___y_765_, v___y_770_, v___x_857_);
v___x_859_ = l_Lean_Syntax_node2(v___y_763_, v___x_807_, v___x_813_, v___x_858_);
lean_inc(v___y_749_);
v___x_860_ = l_Lean_Syntax_node2(v___y_763_, v___y_749_, v___y_767_, v___y_767_);
if (lean_obj_tag(v___y_764_) == 1)
{
lean_object* v_val_861_; lean_object* v___x_862_; 
v_val_861_ = lean_ctor_get(v___y_764_, 0);
lean_inc(v_val_861_);
lean_dec_ref_known(v___y_764_, 1);
v___x_862_ = l_Array_mkArray1___redArg(v_val_861_);
v___y_716_ = v___x_800_;
v___y_717_ = v___x_805_;
v___y_718_ = v___y_753_;
v___y_719_ = v___x_859_;
v___y_720_ = v___x_860_;
v___y_721_ = v___x_790_;
v___y_722_ = v___x_788_;
v___y_723_ = v___y_755_;
v___y_724_ = v___y_759_;
v___y_725_ = v___x_791_;
v___y_726_ = v___x_803_;
v___y_727_ = v___y_763_;
v___y_728_ = v___y_766_;
v___y_729_ = v___y_768_;
v___y_730_ = v___y_771_;
v___y_731_ = v___x_862_;
goto v___jp_715_;
}
else
{
lean_object* v___x_863_; 
lean_dec(v___y_764_);
v___x_863_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_716_ = v___x_800_;
v___y_717_ = v___x_805_;
v___y_718_ = v___y_753_;
v___y_719_ = v___x_859_;
v___y_720_ = v___x_860_;
v___y_721_ = v___x_790_;
v___y_722_ = v___x_788_;
v___y_723_ = v___y_755_;
v___y_724_ = v___y_759_;
v___y_725_ = v___x_791_;
v___y_726_ = v___x_803_;
v___y_727_ = v___y_763_;
v___y_728_ = v___y_766_;
v___y_729_ = v___y_768_;
v___y_730_ = v___y_771_;
v___y_731_ = v___x_863_;
goto v___jp_715_;
}
}
v___jp_864_:
{
lean_object* v___x_890_; 
v___x_890_ = l_Lake_DSL_expandOptSimpleBinder(v___y_869_, v___y_882_, v___y_881_);
lean_dec_ref(v___y_882_);
if (lean_ptr_tag(v___x_890_) == 0)
{
lean_object* v_a_891_; lean_object* v_a_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v_a_891_ = lean_ctor_get(v___x_890_, 0);
lean_inc(v_a_891_);
v_a_892_ = lean_ctor_get(v___x_890_, 1);
lean_inc(v_a_892_);
lean_dec_ref_known(v___x_890_, 2);
v___x_893_ = l_Lean_mkIdentFrom(v___y_879_, v___y_889_, v___y_888_);
v___x_894_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__9));
v___x_895_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__10));
lean_inc_n(v___y_876_, 3);
v___x_896_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_896_, 0, v___y_876_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_898_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_898_, 0, v___y_876_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
lean_inc(v___y_878_);
lean_inc(v___y_883_);
v___x_899_ = l_Lean_Syntax_node5(v___y_876_, v___x_894_, v___y_883_, v___x_896_, v___y_879_, v___x_898_, v___y_878_);
v___x_900_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_885_, 2);
lean_inc_ref_n(v___y_874_, 2);
lean_inc_ref_n(v___y_873_, 2);
v___x_901_ = l_Lean_Name_mkStr4(v___y_873_, v___y_874_, v___y_885_, v___x_900_);
v___x_902_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_903_ = l_Lean_Name_mkStr4(v___y_873_, v___y_874_, v___y_885_, v___x_902_);
if (lean_obj_tag(v___y_868_) == 1)
{
lean_object* v_val_904_; lean_object* v___x_905_; 
v_val_904_ = lean_ctor_get(v___y_868_, 0);
lean_inc(v_val_904_);
lean_dec_ref_known(v___y_868_, 1);
v___x_905_ = l_Array_mkArray1___redArg(v_val_904_);
v___y_749_ = v___y_865_;
v___y_750_ = v___y_866_;
v___y_751_ = v_a_891_;
v___y_752_ = v___y_867_;
v___y_753_ = v_a_892_;
v___y_754_ = v___y_870_;
v___y_755_ = v___y_871_;
v___y_756_ = v___y_872_;
v___y_757_ = v___y_873_;
v___y_758_ = v___y_874_;
v___y_759_ = v___x_899_;
v___y_760_ = v___y_875_;
v___y_761_ = v___x_903_;
v___y_762_ = v___x_893_;
v___y_763_ = v___y_876_;
v___y_764_ = v___y_877_;
v___y_765_ = v___y_878_;
v___y_766_ = v___y_880_;
v___y_767_ = v___y_883_;
v___y_768_ = v___y_884_;
v___y_769_ = v___y_885_;
v___y_770_ = v___y_886_;
v___y_771_ = v___x_901_;
v___y_772_ = v___y_887_;
v___y_773_ = v___x_905_;
goto v___jp_748_;
}
else
{
lean_object* v___x_906_; 
lean_dec(v___y_868_);
v___x_906_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_749_ = v___y_865_;
v___y_750_ = v___y_866_;
v___y_751_ = v_a_891_;
v___y_752_ = v___y_867_;
v___y_753_ = v_a_892_;
v___y_754_ = v___y_870_;
v___y_755_ = v___y_871_;
v___y_756_ = v___y_872_;
v___y_757_ = v___y_873_;
v___y_758_ = v___y_874_;
v___y_759_ = v___x_899_;
v___y_760_ = v___y_875_;
v___y_761_ = v___x_903_;
v___y_762_ = v___x_893_;
v___y_763_ = v___y_876_;
v___y_764_ = v___y_877_;
v___y_765_ = v___y_878_;
v___y_766_ = v___y_880_;
v___y_767_ = v___y_883_;
v___y_768_ = v___y_884_;
v___y_769_ = v___y_885_;
v___y_770_ = v___y_886_;
v___y_771_ = v___x_901_;
v___y_772_ = v___y_887_;
v___y_773_ = v___x_906_;
goto v___jp_748_;
}
}
else
{
lean_object* v_a_907_; lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_915_; 
lean_dec(v___y_889_);
lean_dec(v___y_887_);
lean_dec(v___y_886_);
lean_dec(v___y_883_);
lean_dec(v___y_879_);
lean_dec(v___y_878_);
lean_dec(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_868_);
lean_dec(v___y_867_);
lean_dec(v___y_866_);
v_a_907_ = lean_ctor_get(v___x_890_, 0);
v_a_908_ = lean_ctor_get(v___x_890_, 1);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_890_);
if (v_isSharedCheck_915_ == 0)
{
v___x_910_ = v___x_890_;
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_inc(v_a_907_);
lean_dec(v___x_890_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_907_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v_a_908_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
v___jp_917_:
{
lean_object* v_methods_933_; lean_object* v_quotContext_934_; lean_object* v_currMacroScope_935_; lean_object* v_currRecDepth_936_; lean_object* v_maxRecDepth_937_; lean_object* v_ref_938_; lean_object* v_ref_939_; lean_object* v___x_940_; uint8_t v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; 
v_methods_933_ = lean_ctor_get(v___y_931_, 0);
v_quotContext_934_ = lean_ctor_get(v___y_931_, 1);
v_currMacroScope_935_ = lean_ctor_get(v___y_931_, 2);
v_currRecDepth_936_ = lean_ctor_get(v___y_931_, 3);
v_maxRecDepth_937_ = lean_ctor_get(v___y_931_, 4);
v_ref_938_ = lean_ctor_get(v___y_931_, 5);
v_ref_939_ = l_Lean_replaceRef(v_kw_916_, v_ref_938_);
lean_dec(v_kw_916_);
lean_inc(v_ref_939_);
lean_inc(v_maxRecDepth_937_);
lean_inc(v_currRecDepth_936_);
lean_inc_n(v_currMacroScope_935_, 2);
lean_inc_n(v_quotContext_934_, 2);
lean_inc(v_methods_933_);
v___x_940_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_940_, 0, v_methods_933_);
lean_ctor_set(v___x_940_, 1, v_quotContext_934_);
lean_ctor_set(v___x_940_, 2, v_currMacroScope_935_);
lean_ctor_set(v___x_940_, 3, v_currRecDepth_936_);
lean_ctor_set(v___x_940_, 4, v_maxRecDepth_937_);
lean_ctor_set(v___x_940_, 5, v_ref_939_);
v___x_941_ = 0;
v___x_942_ = l_Lean_SourceInfo_fromRef(v_ref_939_, v___x_941_);
lean_dec(v_ref_939_);
v___x_943_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41));
lean_inc_ref_n(v___y_925_, 2);
lean_inc_ref_n(v___y_926_, 3);
lean_inc_ref_n(v___y_927_, 3);
v___x_944_ = l_Lean_Name_mkStr4(v___y_927_, v___y_926_, v___y_925_, v___x_943_);
v___x_945_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42));
v___x_946_ = l_Lean_Name_mkStr4(v___y_927_, v___y_926_, v___y_925_, v___x_945_);
v___x_947_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_948_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___x_942_, 5);
v___x_949_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_949_, 0, v___x_942_);
lean_ctor_set(v___x_949_, 1, v___x_947_);
lean_ctor_set(v___x_949_, 2, v___x_948_);
lean_inc_ref_n(v___x_949_, 2);
v___x_950_ = l_Lean_Syntax_node1(v___x_942_, v___x_946_, v___x_949_);
v___x_951_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46));
v___x_952_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47));
v___x_953_ = l_Lean_Name_mkStr4(v___y_927_, v___y_926_, v___x_951_, v___x_952_);
v___x_954_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__12, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__12_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__12);
v___x_955_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__14));
v___x_956_ = l_Lean_addMacroScope(v_quotContext_934_, v___x_955_, v_currMacroScope_935_);
v___x_957_ = lean_box(0);
v___x_958_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_958_, 0, v___x_942_);
lean_ctor_set(v___x_958_, 1, v___x_954_);
lean_ctor_set(v___x_958_, 2, v___x_956_);
lean_ctor_set(v___x_958_, 3, v___x_957_);
v___x_959_ = l_Lean_Syntax_node2(v___x_942_, v___x_953_, v___x_958_, v___x_949_);
v___x_960_ = l_Lean_Syntax_node2(v___x_942_, v___x_944_, v___x_950_, v___x_959_);
v___x_961_ = lean_mk_empty_array_with_capacity(v___x_745_);
v___x_962_ = lean_array_push(v___x_961_, v___x_960_);
v___x_963_ = l_Lake_DSL_expandAttrs(v___y_924_);
v___x_964_ = l_Array_append___redArg(v___x_962_, v___x_963_);
lean_dec_ref(v___x_963_);
v___x_965_ = l_Lake_DSL_expandIdentOrStrAsIdent(v___y_923_);
v___x_966_ = l_Lean_TSyntax_getId(v___x_965_);
lean_inc(v___x_966_);
lean_inc(v___x_965_);
v___x_967_ = l_Lake_Name_quoteFrom(v___x_965_, v___x_966_, v___x_941_);
v___x_968_ = l_Lean_Name_hasMacroScopes(v___x_966_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; 
v___x_969_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0(v___x_966_);
lean_inc(v_currMacroScope_935_);
lean_inc(v_quotContext_934_);
v___y_865_ = v___y_919_;
v___y_866_ = v___y_918_;
v___y_867_ = v_quotContext_934_;
v___y_868_ = v___y_921_;
v___y_869_ = v___y_922_;
v___y_870_ = v___x_957_;
v___y_871_ = v___x_948_;
v___y_872_ = v___y_925_;
v___y_873_ = v___y_927_;
v___y_874_ = v___y_926_;
v___y_875_ = v___x_964_;
v___y_876_ = v___x_942_;
v___y_877_ = v_wds_x3f_930_;
v___y_878_ = v___y_920_;
v___y_879_ = v___x_965_;
v___y_880_ = v___x_947_;
v___y_881_ = v___y_932_;
v___y_882_ = v___x_940_;
v___y_883_ = v___x_949_;
v___y_884_ = v___y_929_;
v___y_885_ = v___y_928_;
v___y_886_ = v___x_967_;
v___y_887_ = v_currMacroScope_935_;
v___y_888_ = v___x_941_;
v___y_889_ = v___x_969_;
goto v___jp_864_;
}
else
{
lean_object* v_view_970_; lean_object* v_name_971_; lean_object* v_imported_972_; lean_object* v_ctx_973_; lean_object* v_scopes_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_983_; 
v_view_970_ = l_Lean_extractMacroScopes(v___x_966_);
v_name_971_ = lean_ctor_get(v_view_970_, 0);
v_imported_972_ = lean_ctor_get(v_view_970_, 1);
v_ctx_973_ = lean_ctor_get(v_view_970_, 2);
v_scopes_974_ = lean_ctor_get(v_view_970_, 3);
v_isSharedCheck_983_ = !lean_is_exclusive(v_view_970_);
if (v_isSharedCheck_983_ == 0)
{
v___x_976_ = v_view_970_;
v_isShared_977_ = v_isSharedCheck_983_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_scopes_974_);
lean_inc(v_ctx_973_);
lean_inc(v_imported_972_);
lean_inc(v_name_971_);
lean_dec(v_view_970_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_983_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_978_; lean_object* v___x_980_; 
v___x_978_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___lam__0(v_name_971_);
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 0, v___x_978_);
v___x_980_ = v___x_976_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v___x_978_);
lean_ctor_set(v_reuseFailAlloc_982_, 1, v_imported_972_);
lean_ctor_set(v_reuseFailAlloc_982_, 2, v_ctx_973_);
lean_ctor_set(v_reuseFailAlloc_982_, 3, v_scopes_974_);
v___x_980_ = v_reuseFailAlloc_982_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_981_; 
v___x_981_ = l_Lean_MacroScopesView_review(v___x_980_);
lean_inc(v_currMacroScope_935_);
lean_inc(v_quotContext_934_);
v___y_865_ = v___y_919_;
v___y_866_ = v___y_918_;
v___y_867_ = v_quotContext_934_;
v___y_868_ = v___y_921_;
v___y_869_ = v___y_922_;
v___y_870_ = v___x_957_;
v___y_871_ = v___x_948_;
v___y_872_ = v___y_925_;
v___y_873_ = v___y_927_;
v___y_874_ = v___y_926_;
v___y_875_ = v___x_964_;
v___y_876_ = v___x_942_;
v___y_877_ = v_wds_x3f_930_;
v___y_878_ = v___y_920_;
v___y_879_ = v___x_965_;
v___y_880_ = v___x_947_;
v___y_881_ = v___y_932_;
v___y_882_ = v___x_940_;
v___y_883_ = v___x_949_;
v___y_884_ = v___y_929_;
v___y_885_ = v___y_928_;
v___y_886_ = v___x_967_;
v___y_887_ = v_currMacroScope_935_;
v___y_888_ = v___x_941_;
v___y_889_ = v___x_981_;
goto v___jp_864_;
}
}
}
}
v___jp_986_:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_993_ = l_Lean_Syntax_getArg(v___x_985_, v___x_747_);
v___x_994_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_995_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_996_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_997_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56));
lean_inc(v___x_993_);
v___x_998_ = l_Lean_Syntax_isOfKind(v___x_993_, v___x_997_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
lean_dec(v___x_993_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_999_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1000_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_999_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1000_;
}
else
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1001_ = l_Lean_Syntax_getArg(v___x_985_, v___x_984_);
v___x_1002_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_1003_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59));
lean_inc(v___x_1001_);
v___x_1004_ = l_Lean_Syntax_isOfKind(v___x_1001_, v___x_1003_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; 
lean_dec(v___x_1001_);
lean_dec(v___x_993_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_1005_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1006_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1005_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1006_;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; 
v___x_1007_ = l_Lean_Syntax_getArg(v___x_1001_, v___x_747_);
v___x_1008_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62));
lean_inc(v___x_1007_);
v___x_1009_ = l_Lean_Syntax_isOfKind(v___x_1007_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_dec(v___x_1007_);
lean_dec(v___x_1001_);
lean_dec(v___x_993_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_1010_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1011_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1010_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1011_;
}
else
{
lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = l_Lean_Syntax_getArg(v___x_1007_, v___x_743_);
v___x_1013_ = l_Lean_Syntax_matchesNull(v___x_1012_, v___x_743_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
lean_dec(v___x_1007_);
lean_dec(v___x_1001_);
lean_dec(v___x_993_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_1014_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1015_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1014_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1015_;
}
else
{
lean_object* v___x_1016_; uint8_t v___x_1017_; 
v___x_1016_ = l_Lean_Syntax_getArg(v___x_1007_, v___x_745_);
lean_dec(v___x_1007_);
v___x_1017_ = l_Lean_Syntax_matchesNull(v___x_1016_, v___x_743_);
if (v___x_1017_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
lean_dec(v___x_1001_);
lean_dec(v___x_993_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_1018_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1019_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1018_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1019_;
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1020_ = l_Lean_Syntax_getArg(v___x_993_, v___x_745_);
lean_dec(v___x_993_);
v___x_1021_ = l_Lean_Syntax_getArg(v___x_1001_, v___x_745_);
v___x_1022_ = l_Lean_Syntax_getArg(v___x_1001_, v___x_984_);
lean_dec(v___x_1001_);
v___x_1023_ = l_Lean_Syntax_isNone(v___x_1022_);
if (v___x_1023_ == 0)
{
uint8_t v___x_1024_; 
lean_inc(v___x_1022_);
v___x_1024_ = l_Lean_Syntax_matchesNull(v___x_1022_, v___x_745_);
if (v___x_1024_ == 0)
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
lean_dec(v___x_1022_);
lean_dec(v___x_1021_);
lean_dec(v___x_1020_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_1025_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1026_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1025_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1026_;
}
else
{
lean_object* v_wds_x3f_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v_wds_x3f_1027_ = l_Lean_Syntax_getArg(v___x_1022_, v___x_743_);
lean_dec(v___x_1022_);
v___x_1028_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_1027_);
v___x_1029_ = l_Lean_Syntax_isOfKind(v_wds_x3f_1027_, v___x_1028_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
lean_dec(v_wds_x3f_1027_);
lean_dec(v___x_1021_);
lean_dec(v___x_1020_);
lean_dec(v_pkg_x3f_990_);
lean_dec(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v_kw_916_);
v___x_1030_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1031_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1030_, v___y_991_, v___y_992_);
lean_dec(v___x_985_);
return v___x_1031_;
}
else
{
lean_object* v___x_1032_; 
lean_dec(v___x_985_);
v___x_1032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1032_, 0, v_wds_x3f_1027_);
v___y_918_ = v___x_1021_;
v___y_919_ = v___x_1008_;
v___y_920_ = v___x_1020_;
v___y_921_ = v___y_987_;
v___y_922_ = v_pkg_x3f_990_;
v___y_923_ = v___y_988_;
v___y_924_ = v___y_989_;
v___y_925_ = v___x_996_;
v___y_926_ = v___x_995_;
v___y_927_ = v___x_994_;
v___y_928_ = v___x_1002_;
v___y_929_ = v___x_1003_;
v_wds_x3f_930_ = v___x_1032_;
v___y_931_ = v___y_991_;
v___y_932_ = v___y_992_;
goto v___jp_917_;
}
}
}
else
{
lean_object* v___x_1033_; 
lean_dec(v___x_1022_);
lean_dec(v___x_985_);
v___x_1033_ = lean_box(0);
v___y_918_ = v___x_1021_;
v___y_919_ = v___x_1008_;
v___y_920_ = v___x_1020_;
v___y_921_ = v___y_987_;
v___y_922_ = v_pkg_x3f_990_;
v___y_923_ = v___y_988_;
v___y_924_ = v___y_989_;
v___y_925_ = v___x_996_;
v___y_926_ = v___x_995_;
v___y_927_ = v___x_994_;
v___y_928_ = v___x_1002_;
v___y_929_ = v___x_1003_;
v_wds_x3f_930_ = v___x_1033_;
v___y_931_ = v___y_991_;
v___y_932_ = v___y_992_;
goto v___jp_917_;
}
}
}
}
}
}
}
v___jp_1035_:
{
uint8_t v___x_1038_; 
lean_inc(v___x_985_);
v___x_1038_ = l_Lean_Syntax_isOfKind(v___x_985_, v___x_1034_);
if (v___x_1038_ == 0)
{
lean_object* v___x_1039_; lean_object* v___x_1040_; 
lean_dec(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec(v_kw_916_);
v___x_1039_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1040_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1039_, v_a_713_, v_a_714_);
lean_dec(v___x_985_);
return v___x_1040_;
}
else
{
lean_object* v_nameStx_1041_; lean_object* v___x_1042_; uint8_t v___x_1043_; 
v_nameStx_1041_ = l_Lean_Syntax_getArg(v___x_985_, v___x_743_);
v___x_1042_ = l_Lean_Syntax_getArg(v___x_985_, v___x_745_);
v___x_1043_ = l_Lean_Syntax_isNone(v___x_1042_);
if (v___x_1043_ == 0)
{
uint8_t v___x_1044_; 
lean_inc(v___x_1042_);
v___x_1044_ = l_Lean_Syntax_matchesNull(v___x_1042_, v___x_745_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
lean_dec(v___x_1042_);
lean_dec(v_nameStx_1041_);
lean_dec(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec(v_kw_916_);
v___x_1045_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__15));
v___x_1046_ = l_Lean_Macro_throwErrorAt___redArg(v___x_985_, v___x_1045_, v_a_713_, v_a_714_);
lean_dec(v___x_985_);
return v___x_1046_;
}
else
{
lean_object* v_pkg_x3f_1047_; lean_object* v___x_1048_; 
v_pkg_x3f_1047_ = l_Lean_Syntax_getArg(v___x_1042_, v___x_743_);
lean_dec(v___x_1042_);
v___x_1048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1048_, 0, v_pkg_x3f_1047_);
v___y_987_ = v___y_1037_;
v___y_988_ = v_nameStx_1041_;
v___y_989_ = v___y_1036_;
v_pkg_x3f_990_ = v___x_1048_;
v___y_991_ = v_a_713_;
v___y_992_ = v_a_714_;
goto v___jp_986_;
}
}
else
{
lean_object* v___x_1049_; 
lean_dec(v___x_1042_);
v___x_1049_ = lean_box(0);
v___y_987_ = v___y_1037_;
v___y_988_ = v_nameStx_1041_;
v___y_989_ = v___y_1036_;
v_pkg_x3f_990_ = v___x_1049_;
v___y_991_ = v_a_713_;
v___y_992_ = v_a_714_;
goto v___jp_986_;
}
}
}
v___jp_1050_:
{
lean_object* v___x_1052_; 
v___x_1052_ = l_Lean_Syntax_getOptional_x3f(v___x_744_);
lean_dec(v___x_744_);
if (!lean_is_scalar(v___x_1052_))
{
lean_object* v_val_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1061_; 
v_val_1054_ = lean_ctor_get(v___x_1052_, 0);
v_isSharedCheck_1061_ = !lean_is_exclusive(v___x_1052_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1056_ = v___x_1052_;
v_isShared_1057_ = v_isSharedCheck_1061_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_val_1054_);
lean_dec(v___x_1052_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1061_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1059_; 
if (v_isShared_1057_ == 0)
{
v___x_1059_ = v___x_1056_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_val_1054_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
v___y_1036_ = v___y_1051_;
v___y_1037_ = v___x_1059_;
goto v___jp_1035_;
}
}
}
else
{
lean_object* v___x_1053_; 
v___x_1053_ = lean_box(0);
v___y_1036_ = v___y_1051_;
v___y_1037_ = v___x_1053_;
goto v___jp_1035_;
}
}
}
v___jp_715_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; 
lean_inc_ref(v___y_723_);
v___x_732_ = l_Array_append___redArg(v___y_723_, v___y_731_);
lean_dec_ref(v___y_731_);
lean_inc_n(v___y_728_, 2);
lean_inc_n(v___y_727_, 4);
v___x_733_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_733_, 0, v___y_727_);
lean_ctor_set(v___x_733_, 1, v___y_728_);
lean_ctor_set(v___x_733_, 2, v___x_732_);
lean_inc(v___y_729_);
v___x_734_ = l_Lean_Syntax_node4(v___y_727_, v___y_729_, v___y_717_, v___y_719_, v___y_720_, v___x_733_);
v___x_735_ = l_Lean_Syntax_node4(v___y_727_, v___y_721_, v___y_725_, v___y_716_, v___y_726_, v___x_734_);
v___x_736_ = l_Lean_Syntax_node2(v___y_727_, v___y_730_, v___y_722_, v___x_735_);
v___x_737_ = l_Lean_Syntax_node2(v___y_727_, v___y_728_, v___y_724_, v___x_736_);
v___x_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_738_, 0, v___x_737_);
lean_ctor_set(v___x_738_, 1, v___y_718_);
return v___x_738_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___boxed(lean_object* v_stx_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl(v_stx_1072_, v_a_1073_, v_a_1074_);
lean_dec_ref(v_a_1073_);
return v_res_1075_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1(){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1081_ = l_Lean_Elab_macroAttribute;
v___x_1082_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___closed__1));
v___x_1083_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___closed__1));
v___x_1084_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1081_, v___x_1082_, v___x_1083_, v___x_1084_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___boxed(lean_object* v_a_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1();
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0(lean_object* v_facet_1092_, lean_object* v_f_1093_, lean_object* v_inst_1094_, lean_object* v_lib_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_pkg_1103_; lean_object* v_name_1104_; lean_object* v_keyName_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; lean_object* v___x_1114_; 
v_pkg_1103_ = lean_ctor_get(v_lib_1095_, 0);
v_name_1104_ = lean_ctor_get(v_lib_1095_, 1);
v_keyName_1105_ = lean_ctor_get(v_pkg_1103_, 2);
v___x_1106_ = ((lean_object*)(l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1));
v___x_1107_ = l_Lean_Name_append(v___x_1106_, v_facet_1092_);
lean_inc(v_name_1104_);
lean_inc(v_keyName_1105_);
v___x_1108_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1108_, 0, v_keyName_1105_);
lean_ctor_set(v___x_1108_, 1, v_name_1104_);
lean_inc_ref(v_lib_1095_);
v___x_1109_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v___x_1106_);
lean_ctor_set(v___x_1109_, 2, v_lib_1095_);
lean_ctor_set(v___x_1109_, 3, v___x_1107_);
v___x_1110_ = l_Lake_BuildInfo_key(v___x_1109_);
v___x_1111_ = l_Lake_BuildKey_toSimpleString(v___x_1110_);
v___x_1112_ = lean_apply_1(v_f_1093_, v_lib_1095_);
v___x_1113_ = 0;
v___x_1114_ = l_Lake_ensureJob___redArg(v_inst_1094_, v___x_1112_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; lean_object* v_a_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1139_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 0);
v_a_1116_ = lean_ctor_get(v___x_1114_, 1);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1114_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1118_ = v___x_1114_;
v_isShared_1119_ = v_isSharedCheck_1139_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_a_1116_);
lean_inc(v_a_1115_);
lean_dec(v___x_1114_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1139_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v_task_1120_; lean_object* v_kind_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1137_; 
v_task_1120_ = lean_ctor_get(v_a_1115_, 0);
v_kind_1121_ = lean_ctor_get(v_a_1115_, 1);
v_isSharedCheck_1137_ = !lean_is_exclusive(v_a_1115_);
if (v_isSharedCheck_1137_ == 0)
{
lean_object* v_unused_1138_; 
v_unused_1138_ = lean_ctor_get(v_a_1115_, 2);
lean_dec(v_unused_1138_);
v___x_1123_ = v_a_1115_;
v_isShared_1124_ = v_isSharedCheck_1137_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_kind_1121_);
lean_inc(v_task_1120_);
lean_dec(v_a_1115_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1137_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v_registeredJobs_1125_; lean_object* v_job_1127_; 
v_registeredJobs_1125_ = lean_ctor_get(v___y_1100_, 4);
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 2, v___x_1111_);
v_job_1127_ = v___x_1123_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v_task_1120_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v_kind_1121_);
lean_ctor_set(v_reuseFailAlloc_1136_, 2, v___x_1111_);
v_job_1127_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1134_; 
lean_ctor_set_uint8(v_job_1127_, sizeof(void*)*3, v___x_1113_);
v___x_1128_ = lean_st_ref_take(v_registeredJobs_1125_);
lean_inc_ref(v_job_1127_);
v___x_1129_ = l_Lake_Job_toOpaque___redArg(v_job_1127_);
v___x_1130_ = lean_array_push(v___x_1128_, v___x_1129_);
v___x_1131_ = lean_st_ref_put(v_registeredJobs_1125_, v___x_1130_);
v___x_1132_ = l_Lake_Job_renew___redArg(v_job_1127_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 0, v___x_1132_);
v___x_1134_ = v___x_1118_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v___x_1132_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_a_1116_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
return v___x_1134_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1111_);
return v___x_1114_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___boxed(lean_object* v_facet_1140_, lean_object* v_f_1141_, lean_object* v_inst_1142_, lean_object* v_lib_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0(v_facet_1140_, v_f_1141_, v_inst_1142_, v_lib_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec_ref(v___y_1147_);
lean_dec(v___y_1146_);
lean_dec(v___y_1145_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl___redArg(lean_object* v_facet_1152_, lean_object* v_inst_1153_, lean_object* v_inst_1154_, lean_object* v_f_1155_){
_start:
{
lean_object* v___f_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
lean_inc(v_inst_1153_);
lean_inc(v_facet_1152_);
v___f_1156_ = lean_alloc_closure((void*)(l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1156_, 0, v_facet_1152_);
lean_closure_set(v___f_1156_, 1, v_f_1155_);
lean_closure_set(v___f_1156_, 2, v_inst_1153_);
v___x_1157_ = ((lean_object*)(l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1));
v___x_1158_ = l_Lean_Name_append(v___x_1157_, v_facet_1152_);
v___x_1159_ = 1;
v___x_1160_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_1160_, 0, lean_box(0));
lean_closure_set(v___x_1160_, 1, v_inst_1154_);
v___x_1161_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1161_, 0, v___x_1157_);
lean_ctor_set(v___x_1161_, 1, v___f_1156_);
lean_ctor_set(v___x_1161_, 2, v_inst_1153_);
lean_ctor_set(v___x_1161_, 3, v___x_1160_);
lean_ctor_set_uint8(v___x_1161_, sizeof(void*)*4, v___x_1159_);
lean_ctor_set_uint8(v___x_1161_, sizeof(void*)*4 + 1, v___x_1159_);
v___x_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1158_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkLibraryFacetDecl(lean_object* v_00_u03b1_1163_, lean_object* v_facet_1164_, lean_object* v_inst_1165_, lean_object* v_inst_1166_, lean_object* v_inst_1167_, lean_object* v_f_1168_){
_start:
{
lean_object* v___f_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
lean_inc(v_inst_1165_);
lean_inc(v_facet_1164_);
v___f_1169_ = lean_alloc_closure((void*)(l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1169_, 0, v_facet_1164_);
lean_closure_set(v___f_1169_, 1, v_f_1168_);
lean_closure_set(v___f_1169_, 2, v_inst_1165_);
v___x_1170_ = ((lean_object*)(l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1));
v___x_1171_ = l_Lean_Name_append(v___x_1170_, v_facet_1164_);
v___x_1172_ = 1;
v___x_1173_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_1173_, 0, lean_box(0));
lean_closure_set(v___x_1173_, 1, v_inst_1166_);
v___x_1174_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1174_, 0, v___x_1170_);
lean_ctor_set(v___x_1174_, 1, v___f_1169_);
lean_ctor_set(v___x_1174_, 2, v_inst_1165_);
lean_ctor_set(v___x_1174_, 3, v___x_1173_);
lean_ctor_set_uint8(v___x_1174_, sizeof(void*)*4, v___x_1172_);
lean_ctor_set_uint8(v___x_1174_, sizeof(void*)*4 + 1, v___x_1172_);
v___x_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1171_);
lean_ctor_set(v___x_1175_, 1, v___x_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0(lean_object* v_x_1177_){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1178_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0___closed__0));
v___x_1179_ = l_Lean_Name_str___override(v_x_1177_, v___x_1178_);
return v___x_1179_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__4(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__3));
v___x_1188_ = l_String_toRawSubstring_x27(v___x_1187_);
return v___x_1188_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__9(void){
_start:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1198_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__8));
v___x_1199_ = l_String_toRawSubstring_x27(v___x_1198_);
return v___x_1199_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__17(void){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__16));
v___x_1215_ = l_String_toRawSubstring_x27(v___x_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl(lean_object* v_stx_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v___y_1230_; lean_object* v___y_1231_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1));
lean_inc(v_stx_1220_);
v___x_1248_ = l_Lean_Syntax_isOfKind(v_stx_1220_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1249_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__2));
v___x_1250_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1220_, v___x_1249_, v_a_1221_, v_a_1222_);
lean_dec(v_stx_1220_);
return v___x_1250_;
}
else
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; uint8_t v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___y_1395_; lean_object* v___y_1396_; lean_object* v___y_1397_; lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v_kw_1435_; lean_object* v___y_1437_; lean_object* v___y_1438_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v_wds_x3f_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v_lib_x3f_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___x_1554_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1571_; lean_object* v___x_1582_; 
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = l_Lean_Syntax_getArg(v_stx_1220_, v___x_1251_);
v___x_1253_ = lean_unsigned_to_nat(1u);
v___x_1254_ = l_Lean_Syntax_getArg(v_stx_1220_, v___x_1253_);
v___x_1255_ = lean_unsigned_to_nat(2u);
v_kw_1435_ = l_Lean_Syntax_getArg(v_stx_1220_, v___x_1255_);
v___x_1504_ = lean_unsigned_to_nat(3u);
v___x_1505_ = l_Lean_Syntax_getArg(v_stx_1220_, v___x_1504_);
lean_dec(v_stx_1220_);
v___x_1554_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66));
v___x_1582_ = l_Lean_Syntax_getOptional_x3f(v___x_1254_);
lean_dec(v___x_1254_);
if (!lean_is_scalar(v___x_1582_))
{
lean_object* v_val_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1591_; 
v_val_1584_ = lean_ctor_get(v___x_1582_, 0);
v_isSharedCheck_1591_ = !lean_is_exclusive(v___x_1582_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1586_ = v___x_1582_;
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_val_1584_);
lean_dec(v___x_1582_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1589_; 
if (v_isShared_1587_ == 0)
{
v___x_1589_ = v___x_1586_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v_val_1584_);
v___x_1589_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
v___y_1571_ = v___x_1589_;
goto v___jp_1570_;
}
}
}
else
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_box(0);
v___y_1571_ = v___x_1583_;
goto v___jp_1570_;
}
v___jp_1256_:
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
lean_inc_ref_n(v___y_1264_, 2);
v___x_1284_ = l_Array_append___redArg(v___y_1264_, v___y_1283_);
lean_dec_ref(v___y_1283_);
lean_inc_n(v___y_1268_, 7);
lean_inc_n(v___y_1269_, 28);
v___x_1285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1285_, 0, v___y_1269_);
lean_ctor_set(v___x_1285_, 1, v___y_1268_);
lean_ctor_set(v___x_1285_, 2, v___x_1284_);
v___x_1286_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
lean_inc_ref_n(v___y_1276_, 6);
lean_inc_ref_n(v___y_1280_, 11);
lean_inc_ref_n(v___y_1266_, 14);
v___x_1287_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1276_, v___x_1286_);
v___x_1288_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_1289_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1289_, 0, v___y_1269_);
lean_ctor_set(v___x_1289_, 1, v___x_1288_);
v___x_1290_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_1291_ = l_Lean_Syntax_SepArray_ofElems(v___x_1290_, v___y_1257_);
lean_dec_ref(v___y_1257_);
v___x_1292_ = l_Array_append___redArg(v___y_1264_, v___x_1291_);
lean_dec_ref(v___x_1291_);
v___x_1293_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1293_, 0, v___y_1269_);
lean_ctor_set(v___x_1293_, 1, v___y_1268_);
lean_ctor_set(v___x_1293_, 2, v___x_1292_);
v___x_1294_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_1295_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___y_1269_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
v___x_1296_ = l_Lean_Syntax_node3(v___y_1269_, v___x_1287_, v___x_1289_, v___x_1293_, v___x_1295_);
v___x_1297_ = l_Lean_Syntax_node1(v___y_1269_, v___y_1268_, v___x_1296_);
lean_inc_n(v___y_1279_, 8);
v___x_1298_ = l_Lean_Syntax_node7(v___y_1269_, v___y_1270_, v___x_1285_, v___x_1297_, v___y_1279_, v___y_1279_, v___y_1279_, v___y_1279_, v___y_1279_);
v___x_1299_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_1282_, 5);
v___x_1300_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1282_, v___x_1299_);
v___x_1301_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___y_1269_);
lean_ctor_set(v___x_1301_, 1, v___x_1299_);
v___x_1302_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_1303_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1282_, v___x_1302_);
v___x_1304_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_1305_ = lean_box(2);
v___x_1306_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1305_);
lean_ctor_set(v___x_1306_, 1, v___y_1268_);
lean_ctor_set(v___x_1306_, 2, v___x_1304_);
v___x_1307_ = lean_mk_empty_array_with_capacity(v___x_1255_);
v___x_1308_ = lean_array_push(v___x_1307_, v___y_1277_);
v___x_1309_ = lean_array_push(v___x_1308_, v___x_1306_);
v___x_1310_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1305_);
lean_ctor_set(v___x_1310_, 1, v___x_1303_);
lean_ctor_set(v___x_1310_, 2, v___x_1309_);
v___x_1311_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_1312_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1282_, v___x_1311_);
v___x_1313_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__4, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__4_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__4);
v___x_1314_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__5));
lean_inc_n(v___y_1281_, 2);
lean_inc_n(v___y_1265_, 2);
v___x_1315_ = l_Lean_addMacroScope(v___y_1265_, v___x_1314_, v___y_1281_);
v___x_1316_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__7));
lean_inc_n(v___y_1271_, 3);
v___x_1317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1317_, 0, v___x_1316_);
lean_ctor_set(v___x_1317_, 1, v___y_1271_);
v___x_1318_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1318_, 0, v___y_1269_);
lean_ctor_set(v___x_1318_, 1, v___x_1313_);
lean_ctor_set(v___x_1318_, 2, v___x_1315_);
lean_ctor_set(v___x_1318_, 3, v___x_1317_);
lean_inc(v___y_1274_);
v___x_1319_ = l_Lean_Syntax_node2(v___y_1269_, v___y_1274_, v___y_1259_, v___x_1318_);
v___x_1320_ = l_Lean_Syntax_node1(v___y_1269_, v___y_1268_, v___x_1319_);
v___x_1321_ = l_Lean_Syntax_node2(v___y_1269_, v___x_1312_, v___y_1279_, v___x_1320_);
v___x_1322_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_1323_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___y_1269_);
lean_ctor_set(v___x_1323_, 1, v___x_1322_);
v___x_1324_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_1325_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1276_, v___x_1324_);
v___x_1326_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__9, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__9_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__9);
v___x_1327_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__11));
v___x_1328_ = l_Lean_addMacroScope(v___y_1265_, v___x_1327_, v___y_1281_);
v___x_1329_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__12));
v___x_1330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
lean_ctor_set(v___x_1330_, 1, v___y_1271_);
v___x_1331_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1331_, 0, v___y_1269_);
lean_ctor_set(v___x_1331_, 1, v___x_1326_);
lean_ctor_set(v___x_1331_, 2, v___x_1328_);
lean_ctor_set(v___x_1331_, 3, v___x_1330_);
v___x_1332_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20));
v___x_1333_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1276_, v___x_1332_);
v___x_1334_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_1335_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1276_, v___x_1334_);
v___x_1336_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_1337_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___y_1269_);
lean_ctor_set(v___x_1337_, 1, v___x_1336_);
v___x_1338_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_1339_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_1340_ = lean_box(0);
v___x_1341_ = l_Lean_addMacroScope(v___y_1265_, v___x_1340_, v___y_1281_);
v___x_1342_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_1343_ = l_Lean_Name_mkStr3(v___y_1266_, v___y_1280_, v___y_1282_);
v___x_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
v___x_1345_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_1346_ = l_Lean_Name_mkStr3(v___y_1266_, v___x_1345_, v___y_1282_);
v___x_1347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1346_);
v___x_1348_ = l_Lean_Name_mkStr2(v___y_1266_, v___x_1345_);
v___x_1349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
v___x_1350_ = l_Lean_Name_mkStr2(v___y_1266_, v___y_1280_);
v___x_1351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
v___x_1352_ = l_Lean_Name_mkStr1(v___y_1266_);
v___x_1353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
v___x_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
lean_ctor_set(v___x_1354_, 1, v___y_1271_);
v___x_1355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1351_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
v___x_1356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1349_);
lean_ctor_set(v___x_1356_, 1, v___x_1355_);
v___x_1357_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1347_);
lean_ctor_set(v___x_1357_, 1, v___x_1356_);
v___x_1358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1344_);
lean_ctor_set(v___x_1358_, 1, v___x_1357_);
v___x_1359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1342_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
v___x_1360_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1360_, 0, v___y_1269_);
lean_ctor_set(v___x_1360_, 1, v___x_1339_);
lean_ctor_set(v___x_1360_, 2, v___x_1341_);
lean_ctor_set(v___x_1360_, 3, v___x_1359_);
v___x_1361_ = l_Lean_Syntax_node1(v___y_1269_, v___x_1338_, v___x_1360_);
v___x_1362_ = l_Lean_Syntax_node2(v___y_1269_, v___x_1335_, v___x_1337_, v___x_1361_);
v___x_1363_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30));
v___x_1364_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1276_, v___x_1363_);
v___x_1365_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___y_1269_);
lean_ctor_set(v___x_1365_, 1, v___x_1363_);
v___x_1366_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31));
v___x_1367_ = l_Lean_Name_mkStr4(v___y_1266_, v___y_1280_, v___y_1276_, v___x_1366_);
v___x_1368_ = l_Lean_Syntax_node1(v___y_1269_, v___y_1268_, v___y_1278_);
v___x_1369_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32));
v___x_1370_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___y_1269_);
lean_ctor_set(v___x_1370_, 1, v___x_1369_);
v___x_1371_ = l_Lean_Syntax_node4(v___y_1269_, v___x_1367_, v___x_1368_, v___y_1279_, v___x_1370_, v___y_1273_);
v___x_1372_ = l_Lean_Syntax_node2(v___y_1269_, v___x_1364_, v___x_1365_, v___x_1371_);
v___x_1373_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_1374_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1374_, 0, v___y_1269_);
lean_ctor_set(v___x_1374_, 1, v___x_1373_);
v___x_1375_ = l_Lean_Syntax_node3(v___y_1269_, v___x_1333_, v___x_1362_, v___x_1372_, v___x_1374_);
v___x_1376_ = l_Lean_Syntax_node3(v___y_1269_, v___y_1268_, v___y_1263_, v___y_1260_, v___x_1375_);
v___x_1377_ = l_Lean_Syntax_node2(v___y_1269_, v___x_1325_, v___x_1331_, v___x_1376_);
lean_inc(v___y_1261_);
v___x_1378_ = l_Lean_Syntax_node2(v___y_1269_, v___y_1261_, v___y_1279_, v___y_1279_);
if (lean_obj_tag(v___y_1272_) == 1)
{
lean_object* v_val_1379_; lean_object* v___x_1380_; 
v_val_1379_ = lean_ctor_get(v___y_1272_, 0);
lean_inc(v_val_1379_);
lean_dec_ref_known(v___y_1272_, 1);
v___x_1380_ = l_Array_mkArray1___redArg(v_val_1379_);
v___y_1224_ = v___x_1323_;
v___y_1225_ = v___y_1258_;
v___y_1226_ = v___y_1268_;
v___y_1227_ = v___x_1310_;
v___y_1228_ = v___y_1269_;
v___y_1229_ = v___x_1300_;
v___y_1230_ = v___y_1275_;
v___y_1231_ = v___y_1262_;
v___y_1232_ = v___y_1264_;
v___y_1233_ = v___x_1298_;
v___y_1234_ = v___x_1377_;
v___y_1235_ = v___x_1301_;
v___y_1236_ = v___x_1378_;
v___y_1237_ = v___y_1267_;
v___y_1238_ = v___x_1321_;
v___y_1239_ = v___x_1380_;
goto v___jp_1223_;
}
else
{
lean_object* v___x_1381_; 
lean_dec(v___y_1272_);
v___x_1381_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_1224_ = v___x_1323_;
v___y_1225_ = v___y_1258_;
v___y_1226_ = v___y_1268_;
v___y_1227_ = v___x_1310_;
v___y_1228_ = v___y_1269_;
v___y_1229_ = v___x_1300_;
v___y_1230_ = v___y_1275_;
v___y_1231_ = v___y_1262_;
v___y_1232_ = v___y_1264_;
v___y_1233_ = v___x_1298_;
v___y_1234_ = v___x_1377_;
v___y_1235_ = v___x_1301_;
v___y_1236_ = v___x_1378_;
v___y_1237_ = v___y_1267_;
v___y_1238_ = v___x_1321_;
v___y_1239_ = v___x_1381_;
goto v___jp_1223_;
}
}
v___jp_1382_:
{
lean_object* v___x_1409_; 
v___x_1409_ = l_Lake_DSL_expandOptSimpleBinder(v___y_1402_, v___y_1401_, v___y_1392_);
lean_dec_ref(v___y_1401_);
if (lean_ptr_tag(v___x_1409_) == 0)
{
lean_object* v_a_1410_; lean_object* v_a_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v_a_1410_ = lean_ctor_get(v___x_1409_, 0);
lean_inc(v_a_1410_);
v_a_1411_ = lean_ctor_get(v___x_1409_, 1);
lean_inc(v_a_1411_);
lean_dec_ref_known(v___x_1409_, 2);
v___x_1412_ = l_Lean_mkIdentFrom(v___y_1403_, v___y_1408_, v___y_1387_);
v___x_1413_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__14));
v___x_1414_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__15));
lean_inc_n(v___y_1394_, 3);
v___x_1415_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___y_1394_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
v___x_1416_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_1417_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1417_, 0, v___y_1394_);
lean_ctor_set(v___x_1417_, 1, v___x_1416_);
lean_inc(v___y_1388_);
lean_inc_ref(v___x_1417_);
lean_inc(v___y_1404_);
v___x_1418_ = l_Lean_Syntax_node5(v___y_1394_, v___x_1413_, v___y_1404_, v___x_1415_, v___y_1403_, v___x_1417_, v___y_1388_);
v___x_1419_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_1407_, 2);
lean_inc_ref_n(v___y_1405_, 2);
lean_inc_ref_n(v___y_1391_, 2);
v___x_1420_ = l_Lean_Name_mkStr4(v___y_1391_, v___y_1405_, v___y_1407_, v___x_1419_);
v___x_1421_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_1422_ = l_Lean_Name_mkStr4(v___y_1391_, v___y_1405_, v___y_1407_, v___x_1421_);
if (lean_obj_tag(v___y_1399_) == 1)
{
lean_object* v_val_1423_; lean_object* v___x_1424_; 
v_val_1423_ = lean_ctor_get(v___y_1399_, 0);
lean_inc(v_val_1423_);
lean_dec_ref_known(v___y_1399_, 1);
v___x_1424_ = l_Array_mkArray1___redArg(v_val_1423_);
v___y_1257_ = v___y_1384_;
v___y_1258_ = v___y_1383_;
v___y_1259_ = v___x_1417_;
v___y_1260_ = v___y_1385_;
v___y_1261_ = v___y_1386_;
v___y_1262_ = v___x_1420_;
v___y_1263_ = v___y_1388_;
v___y_1264_ = v___y_1389_;
v___y_1265_ = v___y_1390_;
v___y_1266_ = v___y_1391_;
v___y_1267_ = v___x_1418_;
v___y_1268_ = v___y_1393_;
v___y_1269_ = v___y_1394_;
v___y_1270_ = v___x_1422_;
v___y_1271_ = v___y_1395_;
v___y_1272_ = v___y_1396_;
v___y_1273_ = v___y_1397_;
v___y_1274_ = v___y_1398_;
v___y_1275_ = v_a_1411_;
v___y_1276_ = v___y_1400_;
v___y_1277_ = v___x_1412_;
v___y_1278_ = v_a_1410_;
v___y_1279_ = v___y_1404_;
v___y_1280_ = v___y_1405_;
v___y_1281_ = v___y_1406_;
v___y_1282_ = v___y_1407_;
v___y_1283_ = v___x_1424_;
goto v___jp_1256_;
}
else
{
lean_object* v___x_1425_; 
lean_dec(v___y_1399_);
v___x_1425_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_1257_ = v___y_1384_;
v___y_1258_ = v___y_1383_;
v___y_1259_ = v___x_1417_;
v___y_1260_ = v___y_1385_;
v___y_1261_ = v___y_1386_;
v___y_1262_ = v___x_1420_;
v___y_1263_ = v___y_1388_;
v___y_1264_ = v___y_1389_;
v___y_1265_ = v___y_1390_;
v___y_1266_ = v___y_1391_;
v___y_1267_ = v___x_1418_;
v___y_1268_ = v___y_1393_;
v___y_1269_ = v___y_1394_;
v___y_1270_ = v___x_1422_;
v___y_1271_ = v___y_1395_;
v___y_1272_ = v___y_1396_;
v___y_1273_ = v___y_1397_;
v___y_1274_ = v___y_1398_;
v___y_1275_ = v_a_1411_;
v___y_1276_ = v___y_1400_;
v___y_1277_ = v___x_1412_;
v___y_1278_ = v_a_1410_;
v___y_1279_ = v___y_1404_;
v___y_1280_ = v___y_1405_;
v___y_1281_ = v___y_1406_;
v___y_1282_ = v___y_1407_;
v___y_1283_ = v___x_1425_;
goto v___jp_1256_;
}
}
else
{
lean_object* v_a_1426_; lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1434_; 
lean_dec(v___y_1408_);
lean_dec(v___y_1406_);
lean_dec(v___y_1404_);
lean_dec(v___y_1403_);
lean_dec(v___y_1399_);
lean_dec(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec(v___y_1394_);
lean_dec(v___y_1390_);
lean_dec(v___y_1388_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
v_a_1426_ = lean_ctor_get(v___x_1409_, 0);
v_a_1427_ = lean_ctor_get(v___x_1409_, 1);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1409_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1429_ = v___x_1409_;
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_inc(v_a_1426_);
lean_dec(v___x_1409_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1432_; 
if (v_isShared_1430_ == 0)
{
v___x_1432_ = v___x_1429_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_a_1426_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_a_1427_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
}
v___jp_1436_:
{
lean_object* v_methods_1453_; lean_object* v_quotContext_1454_; lean_object* v_currMacroScope_1455_; lean_object* v_currRecDepth_1456_; lean_object* v_maxRecDepth_1457_; lean_object* v_ref_1458_; lean_object* v_ref_1459_; lean_object* v___x_1460_; uint8_t v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; uint8_t v___x_1488_; 
v_methods_1453_ = lean_ctor_get(v___y_1451_, 0);
v_quotContext_1454_ = lean_ctor_get(v___y_1451_, 1);
v_currMacroScope_1455_ = lean_ctor_get(v___y_1451_, 2);
v_currRecDepth_1456_ = lean_ctor_get(v___y_1451_, 3);
v_maxRecDepth_1457_ = lean_ctor_get(v___y_1451_, 4);
v_ref_1458_ = lean_ctor_get(v___y_1451_, 5);
v_ref_1459_ = l_Lean_replaceRef(v_kw_1435_, v_ref_1458_);
lean_dec(v_kw_1435_);
lean_inc(v_ref_1459_);
lean_inc(v_maxRecDepth_1457_);
lean_inc(v_currRecDepth_1456_);
lean_inc_n(v_currMacroScope_1455_, 2);
lean_inc_n(v_quotContext_1454_, 2);
lean_inc(v_methods_1453_);
v___x_1460_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1460_, 0, v_methods_1453_);
lean_ctor_set(v___x_1460_, 1, v_quotContext_1454_);
lean_ctor_set(v___x_1460_, 2, v_currMacroScope_1455_);
lean_ctor_set(v___x_1460_, 3, v_currRecDepth_1456_);
lean_ctor_set(v___x_1460_, 4, v_maxRecDepth_1457_);
lean_ctor_set(v___x_1460_, 5, v_ref_1459_);
v___x_1461_ = 0;
v___x_1462_ = l_Lean_SourceInfo_fromRef(v_ref_1459_, v___x_1461_);
lean_dec(v_ref_1459_);
v___x_1463_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41));
lean_inc_ref_n(v___y_1443_, 2);
lean_inc_ref_n(v___y_1447_, 3);
lean_inc_ref_n(v___y_1446_, 3);
v___x_1464_ = l_Lean_Name_mkStr4(v___y_1446_, v___y_1447_, v___y_1443_, v___x_1463_);
v___x_1465_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42));
v___x_1466_ = l_Lean_Name_mkStr4(v___y_1446_, v___y_1447_, v___y_1443_, v___x_1465_);
v___x_1467_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_1468_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___x_1462_, 5);
v___x_1469_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1462_);
lean_ctor_set(v___x_1469_, 1, v___x_1467_);
lean_ctor_set(v___x_1469_, 2, v___x_1468_);
lean_inc_ref_n(v___x_1469_, 2);
v___x_1470_ = l_Lean_Syntax_node1(v___x_1462_, v___x_1466_, v___x_1469_);
v___x_1471_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46));
v___x_1472_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47));
v___x_1473_ = l_Lean_Name_mkStr4(v___y_1446_, v___y_1447_, v___x_1471_, v___x_1472_);
v___x_1474_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__17, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__17_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__17);
v___x_1475_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__19));
v___x_1476_ = l_Lean_addMacroScope(v_quotContext_1454_, v___x_1475_, v_currMacroScope_1455_);
v___x_1477_ = lean_box(0);
v___x_1478_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1462_);
lean_ctor_set(v___x_1478_, 1, v___x_1474_);
lean_ctor_set(v___x_1478_, 2, v___x_1476_);
lean_ctor_set(v___x_1478_, 3, v___x_1477_);
v___x_1479_ = l_Lean_Syntax_node2(v___x_1462_, v___x_1473_, v___x_1478_, v___x_1469_);
v___x_1480_ = l_Lean_Syntax_node2(v___x_1462_, v___x_1464_, v___x_1470_, v___x_1479_);
v___x_1481_ = lean_mk_empty_array_with_capacity(v___x_1253_);
v___x_1482_ = lean_array_push(v___x_1481_, v___x_1480_);
v___x_1483_ = l_Lake_DSL_expandAttrs(v___y_1448_);
v___x_1484_ = l_Array_append___redArg(v___x_1482_, v___x_1483_);
lean_dec_ref(v___x_1483_);
v___x_1485_ = l_Lake_DSL_expandIdentOrStrAsIdent(v___y_1442_);
v___x_1486_ = l_Lean_TSyntax_getId(v___x_1485_);
lean_inc(v___x_1486_);
lean_inc(v___x_1485_);
v___x_1487_ = l_Lake_Name_quoteFrom(v___x_1485_, v___x_1486_, v___x_1461_);
v___x_1488_ = l_Lean_Name_hasMacroScopes(v___x_1486_);
if (v___x_1488_ == 0)
{
lean_object* v___x_1489_; 
v___x_1489_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0(v___x_1486_);
lean_inc(v_currMacroScope_1455_);
lean_inc(v_quotContext_1454_);
v___y_1383_ = v___y_1437_;
v___y_1384_ = v___x_1484_;
v___y_1385_ = v___x_1487_;
v___y_1386_ = v___y_1438_;
v___y_1387_ = v___x_1461_;
v___y_1388_ = v___y_1444_;
v___y_1389_ = v___x_1468_;
v___y_1390_ = v_quotContext_1454_;
v___y_1391_ = v___y_1446_;
v___y_1392_ = v___y_1452_;
v___y_1393_ = v___x_1467_;
v___y_1394_ = v___x_1462_;
v___y_1395_ = v___x_1477_;
v___y_1396_ = v_wds_x3f_1450_;
v___y_1397_ = v___y_1439_;
v___y_1398_ = v___y_1440_;
v___y_1399_ = v___y_1441_;
v___y_1400_ = v___y_1443_;
v___y_1401_ = v___x_1460_;
v___y_1402_ = v___y_1445_;
v___y_1403_ = v___x_1485_;
v___y_1404_ = v___x_1469_;
v___y_1405_ = v___y_1447_;
v___y_1406_ = v_currMacroScope_1455_;
v___y_1407_ = v___y_1449_;
v___y_1408_ = v___x_1489_;
goto v___jp_1382_;
}
else
{
lean_object* v_view_1490_; lean_object* v_name_1491_; lean_object* v_imported_1492_; lean_object* v_ctx_1493_; lean_object* v_scopes_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1503_; 
v_view_1490_ = l_Lean_extractMacroScopes(v___x_1486_);
v_name_1491_ = lean_ctor_get(v_view_1490_, 0);
v_imported_1492_ = lean_ctor_get(v_view_1490_, 1);
v_ctx_1493_ = lean_ctor_get(v_view_1490_, 2);
v_scopes_1494_ = lean_ctor_get(v_view_1490_, 3);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_view_1490_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1496_ = v_view_1490_;
v_isShared_1497_ = v_isSharedCheck_1503_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_scopes_1494_);
lean_inc(v_ctx_1493_);
lean_inc(v_imported_1492_);
lean_inc(v_name_1491_);
lean_dec(v_view_1490_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1503_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1498_; lean_object* v___x_1500_; 
v___x_1498_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___lam__0(v_name_1491_);
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 0, v___x_1498_);
v___x_1500_ = v___x_1496_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_imported_1492_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_ctx_1493_);
lean_ctor_set(v_reuseFailAlloc_1502_, 3, v_scopes_1494_);
v___x_1500_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Lean_MacroScopesView_review(v___x_1500_);
lean_inc(v_currMacroScope_1455_);
lean_inc(v_quotContext_1454_);
v___y_1383_ = v___y_1437_;
v___y_1384_ = v___x_1484_;
v___y_1385_ = v___x_1487_;
v___y_1386_ = v___y_1438_;
v___y_1387_ = v___x_1461_;
v___y_1388_ = v___y_1444_;
v___y_1389_ = v___x_1468_;
v___y_1390_ = v_quotContext_1454_;
v___y_1391_ = v___y_1446_;
v___y_1392_ = v___y_1452_;
v___y_1393_ = v___x_1467_;
v___y_1394_ = v___x_1462_;
v___y_1395_ = v___x_1477_;
v___y_1396_ = v_wds_x3f_1450_;
v___y_1397_ = v___y_1439_;
v___y_1398_ = v___y_1440_;
v___y_1399_ = v___y_1441_;
v___y_1400_ = v___y_1443_;
v___y_1401_ = v___x_1460_;
v___y_1402_ = v___y_1445_;
v___y_1403_ = v___x_1485_;
v___y_1404_ = v___x_1469_;
v___y_1405_ = v___y_1447_;
v___y_1406_ = v_currMacroScope_1455_;
v___y_1407_ = v___y_1449_;
v___y_1408_ = v___x_1501_;
goto v___jp_1382_;
}
}
}
}
v___jp_1506_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; uint8_t v___x_1518_; 
v___x_1513_ = l_Lean_Syntax_getArg(v___x_1505_, v___x_1255_);
v___x_1514_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_1515_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_1516_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_1517_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56));
lean_inc(v___x_1513_);
v___x_1518_ = l_Lean_Syntax_isOfKind(v___x_1513_, v___x_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec(v___x_1513_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1519_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1520_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1519_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1520_;
}
else
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1521_ = l_Lean_Syntax_getArg(v___x_1505_, v___x_1504_);
v___x_1522_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_1523_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59));
lean_inc(v___x_1521_);
v___x_1524_ = l_Lean_Syntax_isOfKind(v___x_1521_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
lean_dec(v___x_1521_);
lean_dec(v___x_1513_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1525_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1526_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1525_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1526_;
}
else
{
lean_object* v___x_1527_; lean_object* v___x_1528_; uint8_t v___x_1529_; 
v___x_1527_ = l_Lean_Syntax_getArg(v___x_1521_, v___x_1255_);
v___x_1528_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62));
lean_inc(v___x_1527_);
v___x_1529_ = l_Lean_Syntax_isOfKind(v___x_1527_, v___x_1528_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
lean_dec(v___x_1527_);
lean_dec(v___x_1521_);
lean_dec(v___x_1513_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1530_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1531_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1530_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1531_;
}
else
{
lean_object* v___x_1532_; uint8_t v___x_1533_; 
v___x_1532_ = l_Lean_Syntax_getArg(v___x_1527_, v___x_1251_);
v___x_1533_ = l_Lean_Syntax_matchesNull(v___x_1532_, v___x_1251_);
if (v___x_1533_ == 0)
{
lean_object* v___x_1534_; lean_object* v___x_1535_; 
lean_dec(v___x_1527_);
lean_dec(v___x_1521_);
lean_dec(v___x_1513_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1534_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1535_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1534_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1535_;
}
else
{
lean_object* v___x_1536_; uint8_t v___x_1537_; 
v___x_1536_ = l_Lean_Syntax_getArg(v___x_1527_, v___x_1253_);
lean_dec(v___x_1527_);
v___x_1537_ = l_Lean_Syntax_matchesNull(v___x_1536_, v___x_1251_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; lean_object* v___x_1539_; 
lean_dec(v___x_1521_);
lean_dec(v___x_1513_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1538_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1539_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1538_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1539_;
}
else
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; uint8_t v___x_1543_; 
v___x_1540_ = l_Lean_Syntax_getArg(v___x_1513_, v___x_1253_);
lean_dec(v___x_1513_);
v___x_1541_ = l_Lean_Syntax_getArg(v___x_1521_, v___x_1253_);
v___x_1542_ = l_Lean_Syntax_getArg(v___x_1521_, v___x_1504_);
lean_dec(v___x_1521_);
v___x_1543_ = l_Lean_Syntax_isNone(v___x_1542_);
if (v___x_1543_ == 0)
{
uint8_t v___x_1544_; 
lean_inc(v___x_1542_);
v___x_1544_ = l_Lean_Syntax_matchesNull(v___x_1542_, v___x_1253_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
lean_dec(v___x_1542_);
lean_dec(v___x_1541_);
lean_dec(v___x_1540_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1545_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1546_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1545_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1546_;
}
else
{
lean_object* v_wds_x3f_1547_; lean_object* v___x_1548_; uint8_t v___x_1549_; 
v_wds_x3f_1547_ = l_Lean_Syntax_getArg(v___x_1542_, v___x_1251_);
lean_dec(v___x_1542_);
v___x_1548_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_1547_);
v___x_1549_ = l_Lean_Syntax_isOfKind(v_wds_x3f_1547_, v___x_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
lean_dec(v_wds_x3f_1547_);
lean_dec(v___x_1541_);
lean_dec(v___x_1540_);
lean_dec(v_lib_x3f_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v_kw_1435_);
v___x_1550_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1551_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1550_, v___y_1511_, v___y_1512_);
lean_dec(v___x_1505_);
return v___x_1551_;
}
else
{
lean_object* v___x_1552_; 
lean_dec(v___x_1505_);
v___x_1552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1552_, 0, v_wds_x3f_1547_);
v___y_1437_ = v___x_1523_;
v___y_1438_ = v___x_1528_;
v___y_1439_ = v___x_1541_;
v___y_1440_ = v___x_1517_;
v___y_1441_ = v___y_1509_;
v___y_1442_ = v___y_1507_;
v___y_1443_ = v___x_1516_;
v___y_1444_ = v___x_1540_;
v___y_1445_ = v_lib_x3f_1510_;
v___y_1446_ = v___x_1514_;
v___y_1447_ = v___x_1515_;
v___y_1448_ = v___y_1508_;
v___y_1449_ = v___x_1522_;
v_wds_x3f_1450_ = v___x_1552_;
v___y_1451_ = v___y_1511_;
v___y_1452_ = v___y_1512_;
goto v___jp_1436_;
}
}
}
else
{
lean_object* v___x_1553_; 
lean_dec(v___x_1542_);
lean_dec(v___x_1505_);
v___x_1553_ = lean_box(0);
v___y_1437_ = v___x_1523_;
v___y_1438_ = v___x_1528_;
v___y_1439_ = v___x_1541_;
v___y_1440_ = v___x_1517_;
v___y_1441_ = v___y_1509_;
v___y_1442_ = v___y_1507_;
v___y_1443_ = v___x_1516_;
v___y_1444_ = v___x_1540_;
v___y_1445_ = v_lib_x3f_1510_;
v___y_1446_ = v___x_1514_;
v___y_1447_ = v___x_1515_;
v___y_1448_ = v___y_1508_;
v___y_1449_ = v___x_1522_;
v_wds_x3f_1450_ = v___x_1553_;
v___y_1451_ = v___y_1511_;
v___y_1452_ = v___y_1512_;
goto v___jp_1436_;
}
}
}
}
}
}
}
v___jp_1555_:
{
uint8_t v___x_1558_; 
lean_inc(v___x_1505_);
v___x_1558_ = l_Lean_Syntax_isOfKind(v___x_1505_, v___x_1554_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
lean_dec(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec(v_kw_1435_);
v___x_1559_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1560_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1559_, v_a_1221_, v_a_1222_);
lean_dec(v___x_1505_);
return v___x_1560_;
}
else
{
lean_object* v_nameStx_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
v_nameStx_1561_ = l_Lean_Syntax_getArg(v___x_1505_, v___x_1251_);
v___x_1562_ = l_Lean_Syntax_getArg(v___x_1505_, v___x_1253_);
v___x_1563_ = l_Lean_Syntax_isNone(v___x_1562_);
if (v___x_1563_ == 0)
{
uint8_t v___x_1564_; 
lean_inc(v___x_1562_);
v___x_1564_ = l_Lean_Syntax_matchesNull(v___x_1562_, v___x_1253_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_dec(v___x_1562_);
lean_dec(v_nameStx_1561_);
lean_dec(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec(v_kw_1435_);
v___x_1565_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__20));
v___x_1566_ = l_Lean_Macro_throwErrorAt___redArg(v___x_1505_, v___x_1565_, v_a_1221_, v_a_1222_);
lean_dec(v___x_1505_);
return v___x_1566_;
}
else
{
lean_object* v_lib_x3f_1567_; lean_object* v___x_1568_; 
v_lib_x3f_1567_ = l_Lean_Syntax_getArg(v___x_1562_, v___x_1251_);
lean_dec(v___x_1562_);
v___x_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1568_, 0, v_lib_x3f_1567_);
v___y_1507_ = v_nameStx_1561_;
v___y_1508_ = v___y_1556_;
v___y_1509_ = v___y_1557_;
v_lib_x3f_1510_ = v___x_1568_;
v___y_1511_ = v_a_1221_;
v___y_1512_ = v_a_1222_;
goto v___jp_1506_;
}
}
else
{
lean_object* v___x_1569_; 
lean_dec(v___x_1562_);
v___x_1569_ = lean_box(0);
v___y_1507_ = v_nameStx_1561_;
v___y_1508_ = v___y_1556_;
v___y_1509_ = v___y_1557_;
v_lib_x3f_1510_ = v___x_1569_;
v___y_1511_ = v_a_1221_;
v___y_1512_ = v_a_1222_;
goto v___jp_1506_;
}
}
}
v___jp_1570_:
{
lean_object* v___x_1572_; 
v___x_1572_ = l_Lean_Syntax_getOptional_x3f(v___x_1252_);
lean_dec(v___x_1252_);
if (!lean_is_scalar(v___x_1572_))
{
lean_object* v_val_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1581_; 
v_val_1574_ = lean_ctor_get(v___x_1572_, 0);
v_isSharedCheck_1581_ = !lean_is_exclusive(v___x_1572_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1576_ = v___x_1572_;
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_val_1574_);
lean_dec(v___x_1572_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_val_1574_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
v___y_1556_ = v___y_1571_;
v___y_1557_ = v___x_1579_;
goto v___jp_1555_;
}
}
}
else
{
lean_object* v___x_1573_; 
v___x_1573_ = lean_box(0);
v___y_1556_ = v___y_1571_;
v___y_1557_ = v___x_1573_;
goto v___jp_1555_;
}
}
}
v___jp_1223_:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
lean_inc_ref(v___y_1232_);
v___x_1240_ = l_Array_append___redArg(v___y_1232_, v___y_1239_);
lean_dec_ref(v___y_1239_);
lean_inc_n(v___y_1226_, 2);
lean_inc_n(v___y_1228_, 4);
v___x_1241_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1241_, 0, v___y_1228_);
lean_ctor_set(v___x_1241_, 1, v___y_1226_);
lean_ctor_set(v___x_1241_, 2, v___x_1240_);
lean_inc(v___y_1225_);
v___x_1242_ = l_Lean_Syntax_node4(v___y_1228_, v___y_1225_, v___y_1224_, v___y_1234_, v___y_1236_, v___x_1241_);
v___x_1243_ = l_Lean_Syntax_node4(v___y_1228_, v___y_1229_, v___y_1235_, v___y_1227_, v___y_1238_, v___x_1242_);
v___x_1244_ = l_Lean_Syntax_node2(v___y_1228_, v___y_1231_, v___y_1233_, v___x_1243_);
v___x_1245_ = l_Lean_Syntax_node2(v___y_1228_, v___y_1226_, v___y_1237_, v___x_1244_);
v___x_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1245_);
lean_ctor_set(v___x_1246_, 1, v___y_1230_);
return v___x_1246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___boxed(lean_object* v_stx_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_){
_start:
{
lean_object* v_res_1595_; 
v_res_1595_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl(v_stx_1592_, v_a_1593_, v_a_1594_);
lean_dec_ref(v_a_1593_);
return v_res_1595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1(){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1601_ = l_Lean_Elab_macroAttribute;
v___x_1602_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___closed__1));
v___x_1603_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___closed__1));
v___x_1604_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1601_, v___x_1602_, v___x_1603_, v___x_1604_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___boxed(lean_object* v_a_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1();
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl___redArg___lam__0(lean_object* v_target_1609_, lean_object* v_f_1610_, lean_object* v_inst_1611_, lean_object* v_pkg_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; uint8_t v___x_1624_; lean_object* v___x_1625_; 
lean_inc_ref(v_pkg_1612_);
v___x_1620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1620_, 0, v_pkg_1612_);
lean_ctor_set(v___x_1620_, 1, v_target_1609_);
v___x_1621_ = l_Lake_BuildInfo_key(v___x_1620_);
v___x_1622_ = l_Lake_BuildKey_toSimpleString(v___x_1621_);
v___x_1623_ = lean_apply_1(v_f_1610_, v_pkg_1612_);
v___x_1624_ = 0;
v___x_1625_ = l_Lake_ensureJob___redArg(v_inst_1611_, v___x_1623_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1625_) == 0)
{
lean_object* v_a_1626_; lean_object* v_a_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1650_; 
v_a_1626_ = lean_ctor_get(v___x_1625_, 0);
v_a_1627_ = lean_ctor_get(v___x_1625_, 1);
v_isSharedCheck_1650_ = !lean_is_exclusive(v___x_1625_);
if (v_isSharedCheck_1650_ == 0)
{
v___x_1629_ = v___x_1625_;
v_isShared_1630_ = v_isSharedCheck_1650_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_a_1627_);
lean_inc(v_a_1626_);
lean_dec(v___x_1625_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1650_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v_task_1631_; lean_object* v_kind_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1648_; 
v_task_1631_ = lean_ctor_get(v_a_1626_, 0);
v_kind_1632_ = lean_ctor_get(v_a_1626_, 1);
v_isSharedCheck_1648_ = !lean_is_exclusive(v_a_1626_);
if (v_isSharedCheck_1648_ == 0)
{
lean_object* v_unused_1649_; 
v_unused_1649_ = lean_ctor_get(v_a_1626_, 2);
lean_dec(v_unused_1649_);
v___x_1634_ = v_a_1626_;
v_isShared_1635_ = v_isSharedCheck_1648_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_kind_1632_);
lean_inc(v_task_1631_);
lean_dec(v_a_1626_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1648_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v_registeredJobs_1636_; lean_object* v_job_1638_; 
v_registeredJobs_1636_ = lean_ctor_get(v___y_1617_, 4);
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 2, v___x_1622_);
v_job_1638_ = v___x_1634_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_task_1631_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_kind_1632_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v___x_1622_);
v_job_1638_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1645_; 
lean_ctor_set_uint8(v_job_1638_, sizeof(void*)*3, v___x_1624_);
v___x_1639_ = lean_st_ref_take(v_registeredJobs_1636_);
lean_inc_ref(v_job_1638_);
v___x_1640_ = l_Lake_Job_toOpaque___redArg(v_job_1638_);
v___x_1641_ = lean_array_push(v___x_1639_, v___x_1640_);
v___x_1642_ = lean_st_ref_put(v_registeredJobs_1636_, v___x_1641_);
v___x_1643_ = l_Lake_Job_renew___redArg(v_job_1638_);
if (v_isShared_1630_ == 0)
{
lean_ctor_set(v___x_1629_, 0, v___x_1643_);
v___x_1645_ = v___x_1629_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v___x_1643_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_a_1627_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1622_);
return v___x_1625_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl___redArg___lam__0___boxed(lean_object* v_target_1651_, lean_object* v_f_1652_, lean_object* v_inst_1653_, lean_object* v_pkg_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
v_res_1662_ = l_Lake_DSL_mkTargetDecl___redArg___lam__0(v_target_1651_, v_f_1652_, v_inst_1653_, v_pkg_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec(v___y_1656_);
return v_res_1662_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl___redArg(lean_object* v_pkgName_1663_, lean_object* v_target_1664_, lean_object* v_inst_1665_, lean_object* v_inst_1666_, lean_object* v_f_1667_){
_start:
{
lean_object* v___f_1668_; lean_object* v___x_1669_; lean_object* v_cfg_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
lean_inc(v_target_1664_);
v___f_1668_ = lean_alloc_closure((void*)(l_Lake_DSL_mkTargetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1668_, 0, v_target_1664_);
lean_closure_set(v___f_1668_, 1, v_f_1667_);
lean_closure_set(v___f_1668_, 2, v_inst_1665_);
v___x_1669_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_1669_, 0, lean_box(0));
lean_closure_set(v___x_1669_, 1, v_inst_1666_);
v_cfg_1670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_1670_, 0, v___f_1668_);
lean_ctor_set(v_cfg_1670_, 1, v___x_1669_);
v___x_1671_ = lean_box(0);
v___x_1672_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1672_, 0, v_pkgName_1663_);
lean_ctor_set(v___x_1672_, 1, v_target_1664_);
lean_ctor_set(v___x_1672_, 2, v___x_1671_);
lean_ctor_set(v___x_1672_, 3, v_cfg_1670_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkTargetDecl(lean_object* v_00_u03b1_1673_, lean_object* v_pkgName_1674_, lean_object* v_target_1675_, lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_inst_1678_, lean_object* v_f_1679_){
_start:
{
lean_object* v___f_1680_; lean_object* v___x_1681_; lean_object* v_cfg_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
lean_inc(v_target_1675_);
v___f_1680_ = lean_alloc_closure((void*)(l_Lake_DSL_mkTargetDecl___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1680_, 0, v_target_1675_);
lean_closure_set(v___f_1680_, 1, v_f_1679_);
lean_closure_set(v___f_1680_, 2, v_inst_1676_);
v___x_1681_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_1681_, 0, lean_box(0));
lean_closure_set(v___x_1681_, 1, v_inst_1677_);
v_cfg_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_1682_, 0, v___f_1680_);
lean_ctor_set(v_cfg_1682_, 1, v___x_1681_);
v___x_1683_ = lean_box(0);
v___x_1684_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1684_, 0, v_pkgName_1674_);
lean_ctor_set(v___x_1684_, 1, v_target_1675_);
lean_ctor_set(v___x_1684_, 2, v___x_1683_);
lean_ctor_set(v___x_1684_, 3, v_cfg_1682_);
return v___x_1684_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3(void){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1688_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__2));
v___x_1689_ = l_String_toRawSubstring_x27(v___x_1688_);
return v___x_1689_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6(void){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5));
v___x_1694_ = l_String_toRawSubstring_x27(v___x_1693_);
return v___x_1694_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13(void){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; 
v___x_1705_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__12));
v___x_1706_ = l_String_toRawSubstring_x27(v___x_1705_);
return v___x_1706_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__19(void){
_start:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; 
v___x_1716_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__18));
v___x_1717_ = l_String_toRawSubstring_x27(v___x_1716_);
return v___x_1717_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23(void){
_start:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1724_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__22));
v___x_1725_ = l_String_toRawSubstring_x27(v___x_1724_);
return v___x_1725_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30(void){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__29));
v___x_1736_ = l_String_toRawSubstring_x27(v___x_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand(lean_object* v_stx_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_){
_start:
{
lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v___y_1770_; lean_object* v___y_1771_; lean_object* v___y_1772_; lean_object* v___y_1773_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1777_; lean_object* v___y_1778_; lean_object* v___y_1779_; lean_object* v___y_1780_; lean_object* v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___y_1786_; lean_object* v___y_1787_; lean_object* v___y_1788_; lean_object* v___y_1789_; lean_object* v___y_1790_; lean_object* v___y_1791_; lean_object* v___y_1792_; lean_object* v___y_1793_; lean_object* v___y_1794_; lean_object* v___y_1795_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16));
lean_inc(v_stx_1764_);
v___x_1854_ = l_Lean_Syntax_isOfKind(v_stx_1764_, v___x_1853_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1855_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__17));
v___x_1856_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1764_, v___x_1855_, v_a_1765_, v_a_1766_);
lean_dec(v_stx_1764_);
return v___x_1856_;
}
else
{
lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v___y_1866_; lean_object* v___y_1867_; lean_object* v___y_1868_; lean_object* v___y_1869_; lean_object* v___y_1870_; lean_object* v___y_1871_; lean_object* v___y_1872_; lean_object* v___y_1873_; lean_object* v___y_1874_; lean_object* v___y_1875_; lean_object* v___y_1876_; lean_object* v___y_1877_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___y_1883_; lean_object* v___y_1884_; lean_object* v___y_1885_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1891_; lean_object* v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1894_; lean_object* v___y_1895_; lean_object* v_kw_1941_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v_wds_x3f_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___y_2070_; lean_object* v___y_2071_; lean_object* v___y_2072_; lean_object* v_pkg_x3f_2073_; lean_object* v___y_2074_; lean_object* v___y_2075_; lean_object* v___x_2117_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2143_; lean_object* v___x_2154_; 
v___x_1857_ = lean_unsigned_to_nat(0u);
v___x_1858_ = l_Lean_Syntax_getArg(v_stx_1764_, v___x_1857_);
v___x_1859_ = lean_unsigned_to_nat(1u);
v___x_1860_ = l_Lean_Syntax_getArg(v_stx_1764_, v___x_1859_);
v___x_1861_ = lean_unsigned_to_nat(2u);
v_kw_1941_ = l_Lean_Syntax_getArg(v_stx_1764_, v___x_1861_);
v___x_2067_ = lean_unsigned_to_nat(3u);
v___x_2068_ = l_Lean_Syntax_getArg(v_stx_1764_, v___x_2067_);
lean_dec(v_stx_1764_);
v___x_2117_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66));
v___x_2154_ = l_Lean_Syntax_getOptional_x3f(v___x_1860_);
lean_dec(v___x_1860_);
if (!lean_is_scalar(v___x_2154_))
{
lean_object* v_val_2156_; lean_object* v___x_2158_; uint8_t v_isShared_2159_; uint8_t v_isSharedCheck_2163_; 
v_val_2156_ = lean_ctor_get(v___x_2154_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___x_2154_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2158_ = v___x_2154_;
v_isShared_2159_ = v_isSharedCheck_2163_;
goto v_resetjp_2157_;
}
else
{
lean_inc(v_val_2156_);
lean_dec(v___x_2154_);
v___x_2158_ = lean_box(0);
v_isShared_2159_ = v_isSharedCheck_2163_;
goto v_resetjp_2157_;
}
v_resetjp_2157_:
{
lean_object* v___x_2161_; 
if (v_isShared_2159_ == 0)
{
v___x_2161_ = v___x_2158_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_val_2156_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
v___y_2143_ = v___x_2161_;
goto v___jp_2142_;
}
}
}
else
{
lean_object* v___x_2155_; 
v___x_2155_ = lean_box(0);
v___y_2143_ = v___x_2155_;
goto v___jp_2142_;
}
v___jp_1862_:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
lean_inc_ref(v___y_1883_);
v___x_1896_ = l_Array_append___redArg(v___y_1883_, v___y_1895_);
lean_dec_ref(v___y_1895_);
lean_inc_n(v___y_1873_, 4);
lean_inc_n(v___y_1892_, 14);
v___x_1897_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1897_, 0, v___y_1892_);
lean_ctor_set(v___x_1897_, 1, v___y_1873_);
lean_ctor_set(v___x_1897_, 2, v___x_1896_);
lean_inc_n(v___y_1885_, 11);
lean_inc(v___y_1894_);
v___x_1898_ = l_Lean_Syntax_node7(v___y_1892_, v___y_1894_, v___x_1897_, v___y_1885_, v___y_1885_, v___y_1885_, v___y_1885_, v___y_1885_, v___y_1885_);
v___x_1899_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_1877_, 3);
lean_inc_ref_n(v___y_1880_, 7);
lean_inc_ref_n(v___y_1891_, 7);
v___x_1900_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1877_, v___x_1899_);
v___x_1901_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___y_1892_);
lean_ctor_set(v___x_1901_, 1, v___x_1899_);
v___x_1902_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_1903_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1877_, v___x_1902_);
v___x_1904_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_1905_ = lean_box(2);
v___x_1906_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
lean_ctor_set(v___x_1906_, 1, v___y_1873_);
lean_ctor_set(v___x_1906_, 2, v___x_1904_);
v___x_1907_ = lean_mk_empty_array_with_capacity(v___x_1861_);
lean_inc(v___y_1884_);
v___x_1908_ = lean_array_push(v___x_1907_, v___y_1884_);
v___x_1909_ = lean_array_push(v___x_1908_, v___x_1906_);
lean_inc(v___x_1903_);
v___x_1910_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1905_);
lean_ctor_set(v___x_1910_, 1, v___x_1903_);
lean_ctor_set(v___x_1910_, 2, v___x_1909_);
v___x_1911_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_1912_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1877_, v___x_1911_);
lean_inc(v___x_1912_);
v___x_1913_ = l_Lean_Syntax_node2(v___y_1892_, v___x_1912_, v___y_1885_, v___y_1885_);
v___x_1914_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
lean_inc_ref_n(v___y_1866_, 4);
v___x_1915_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1866_, v___x_1914_);
v___x_1916_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__19, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__19_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__19);
v___x_1917_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__21));
lean_inc(v___y_1889_);
lean_inc(v___y_1878_);
v___x_1918_ = l_Lean_addMacroScope(v___y_1878_, v___x_1917_, v___y_1889_);
lean_inc(v___y_1890_);
v___x_1919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1917_);
lean_ctor_set(v___x_1919_, 1, v___y_1890_);
lean_inc(v___y_1864_);
v___x_1920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v___y_1864_);
v___x_1921_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1921_, 0, v___y_1892_);
lean_ctor_set(v___x_1921_, 1, v___x_1916_);
lean_ctor_set(v___x_1921_, 2, v___x_1918_);
lean_ctor_set(v___x_1921_, 3, v___x_1920_);
v___x_1922_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__20));
v___x_1923_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1866_, v___x_1922_);
v___x_1924_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__30));
v___x_1925_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1866_, v___x_1924_);
v___x_1926_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___y_1892_);
lean_ctor_set(v___x_1926_, 1, v___x_1924_);
v___x_1927_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__31));
v___x_1928_ = l_Lean_Name_mkStr4(v___y_1891_, v___y_1880_, v___y_1866_, v___x_1927_);
v___x_1929_ = l_Lean_Syntax_node1(v___y_1892_, v___y_1873_, v___y_1874_);
v___x_1930_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__32));
v___x_1931_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___y_1892_);
lean_ctor_set(v___x_1931_, 1, v___x_1930_);
v___x_1932_ = l_Lean_Syntax_node4(v___y_1892_, v___x_1928_, v___x_1929_, v___y_1885_, v___x_1931_, v___y_1879_);
v___x_1933_ = l_Lean_Syntax_node2(v___y_1892_, v___x_1925_, v___x_1926_, v___x_1932_);
v___x_1934_ = l_Lean_Syntax_node3(v___y_1892_, v___x_1923_, v___y_1882_, v___x_1933_, v___y_1886_);
v___x_1935_ = l_Lean_Syntax_node4(v___y_1892_, v___y_1873_, v___y_1871_, v___y_1876_, v___y_1867_, v___x_1934_);
v___x_1936_ = l_Lean_Syntax_node2(v___y_1892_, v___x_1915_, v___x_1921_, v___x_1935_);
lean_inc(v___y_1893_);
v___x_1937_ = l_Lean_Syntax_node2(v___y_1892_, v___y_1893_, v___y_1885_, v___y_1885_);
if (lean_obj_tag(v___y_1881_) == 1)
{
lean_object* v_val_1938_; lean_object* v___x_1939_; 
v_val_1938_ = lean_ctor_get(v___y_1881_, 0);
lean_inc(v_val_1938_);
lean_dec_ref_known(v___y_1881_, 1);
v___x_1939_ = l_Array_mkArray1___redArg(v_val_1938_);
v___y_1768_ = v___y_1863_;
v___y_1769_ = v___x_1937_;
v___y_1770_ = v___x_1913_;
v___y_1771_ = v___y_1865_;
v___y_1772_ = v___y_1864_;
v___y_1773_ = v___y_1866_;
v___y_1774_ = v___y_1868_;
v___y_1775_ = v___y_1869_;
v___y_1776_ = v___y_1870_;
v___y_1777_ = v___y_1872_;
v___y_1778_ = v___x_1912_;
v___y_1779_ = v___y_1873_;
v___y_1780_ = v___x_1903_;
v___y_1781_ = v___y_1875_;
v___y_1782_ = v___y_1877_;
v___y_1783_ = v___y_1878_;
v___y_1784_ = v___y_1880_;
v___y_1785_ = v___x_1910_;
v___y_1786_ = v___y_1883_;
v___y_1787_ = v___y_1884_;
v___y_1788_ = v___y_1885_;
v___y_1789_ = v___x_1900_;
v___y_1790_ = v___x_1936_;
v___y_1791_ = v___y_1887_;
v___y_1792_ = v___y_1888_;
v___y_1793_ = v___y_1889_;
v___y_1794_ = v___y_1890_;
v___y_1795_ = v___y_1891_;
v___y_1796_ = v___x_1898_;
v___y_1797_ = v___y_1892_;
v___y_1798_ = v___x_1901_;
v___y_1799_ = v___y_1894_;
v___y_1800_ = v___x_1939_;
goto v___jp_1767_;
}
else
{
lean_object* v___x_1940_; 
lean_dec(v___y_1881_);
v___x_1940_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_1768_ = v___y_1863_;
v___y_1769_ = v___x_1937_;
v___y_1770_ = v___x_1913_;
v___y_1771_ = v___y_1865_;
v___y_1772_ = v___y_1864_;
v___y_1773_ = v___y_1866_;
v___y_1774_ = v___y_1868_;
v___y_1775_ = v___y_1869_;
v___y_1776_ = v___y_1870_;
v___y_1777_ = v___y_1872_;
v___y_1778_ = v___x_1912_;
v___y_1779_ = v___y_1873_;
v___y_1780_ = v___x_1903_;
v___y_1781_ = v___y_1875_;
v___y_1782_ = v___y_1877_;
v___y_1783_ = v___y_1878_;
v___y_1784_ = v___y_1880_;
v___y_1785_ = v___x_1910_;
v___y_1786_ = v___y_1883_;
v___y_1787_ = v___y_1884_;
v___y_1788_ = v___y_1885_;
v___y_1789_ = v___x_1900_;
v___y_1790_ = v___x_1936_;
v___y_1791_ = v___y_1887_;
v___y_1792_ = v___y_1888_;
v___y_1793_ = v___y_1889_;
v___y_1794_ = v___y_1890_;
v___y_1795_ = v___y_1891_;
v___y_1796_ = v___x_1898_;
v___y_1797_ = v___y_1892_;
v___y_1798_ = v___x_1901_;
v___y_1799_ = v___y_1894_;
v___y_1800_ = v___x_1940_;
goto v___jp_1767_;
}
}
v___jp_1942_:
{
lean_object* v_methods_1959_; lean_object* v_quotContext_1960_; lean_object* v_currMacroScope_1961_; lean_object* v_currRecDepth_1962_; lean_object* v_maxRecDepth_1963_; lean_object* v_ref_1964_; lean_object* v_ref_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v_methods_1959_ = lean_ctor_get(v___y_1957_, 0);
v_quotContext_1960_ = lean_ctor_get(v___y_1957_, 1);
v_currMacroScope_1961_ = lean_ctor_get(v___y_1957_, 2);
v_currRecDepth_1962_ = lean_ctor_get(v___y_1957_, 3);
v_maxRecDepth_1963_ = lean_ctor_get(v___y_1957_, 4);
v_ref_1964_ = lean_ctor_get(v___y_1957_, 5);
v_ref_1965_ = l_Lean_replaceRef(v_kw_1941_, v_ref_1964_);
lean_dec(v_kw_1941_);
lean_inc(v_ref_1965_);
lean_inc(v_maxRecDepth_1963_);
lean_inc(v_currRecDepth_1962_);
lean_inc(v_currMacroScope_1961_);
lean_inc(v_quotContext_1960_);
lean_inc(v_methods_1959_);
v___x_1966_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1966_, 0, v_methods_1959_);
lean_ctor_set(v___x_1966_, 1, v_quotContext_1960_);
lean_ctor_set(v___x_1966_, 2, v_currMacroScope_1961_);
lean_ctor_set(v___x_1966_, 3, v_currRecDepth_1962_);
lean_ctor_set(v___x_1966_, 4, v_maxRecDepth_1963_);
lean_ctor_set(v___x_1966_, 5, v_ref_1965_);
v___x_1967_ = 0;
v___x_1968_ = l_Lean_SourceInfo_fromRef(v_ref_1965_, v___x_1967_);
lean_dec(v_ref_1965_);
v___x_1969_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41));
lean_inc_ref_n(v___y_1944_, 2);
lean_inc_ref_n(v___y_1952_, 2);
lean_inc_ref_n(v___y_1953_, 2);
v___x_1970_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___y_1944_, v___x_1969_);
v___x_1971_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42));
v___x_1972_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___y_1944_, v___x_1971_);
v___x_1973_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_1974_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___x_1968_, 2);
v___x_1975_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1968_);
lean_ctor_set(v___x_1975_, 1, v___x_1973_);
lean_ctor_set(v___x_1975_, 2, v___x_1974_);
lean_inc_ref(v___x_1975_);
v___x_1976_ = l_Lean_Syntax_node1(v___x_1968_, v___x_1972_, v___x_1975_);
v___x_1977_ = l_Lake_DSL_expandOptSimpleBinder(v___y_1954_, v___x_1966_, v___y_1958_);
lean_dec_ref_known(v___x_1966_, 6);
if (lean_ptr_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; lean_object* v_a_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
lean_inc(v_a_1978_);
v_a_1979_ = lean_ctor_get(v___x_1977_, 1);
lean_inc(v_a_1979_);
lean_dec_ref_known(v___x_1977_, 2);
v___x_1980_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_1981_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
lean_inc_n(v_currMacroScope_1961_, 3);
lean_inc_n(v_quotContext_1960_, 3);
v___x_1982_ = l_Lean_addMacroScope(v_quotContext_1960_, v___x_1981_, v_currMacroScope_1961_);
v___x_1983_ = lean_box(0);
lean_inc_n(v___x_1968_, 19);
v___x_1984_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1968_);
lean_ctor_set(v___x_1984_, 1, v___x_1980_);
lean_ctor_set(v___x_1984_, 2, v___x_1982_);
lean_ctor_set(v___x_1984_, 3, v___x_1983_);
v___x_1985_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46));
v___x_1986_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47));
lean_inc_ref_n(v___y_1952_, 7);
lean_inc_ref_n(v___y_1953_, 10);
v___x_1987_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___x_1985_, v___x_1986_);
lean_inc_ref_n(v___x_1975_, 2);
v___x_1988_ = l_Lean_Syntax_node2(v___x_1968_, v___x_1987_, v___x_1984_, v___x_1975_);
v___x_1989_ = l_Lean_Syntax_node2(v___x_1968_, v___x_1970_, v___x_1976_, v___x_1988_);
v___x_1990_ = lean_mk_empty_array_with_capacity(v___x_1859_);
v___x_1991_ = lean_array_push(v___x_1990_, v___x_1989_);
v___x_1992_ = l_Lake_DSL_expandAttrs(v___y_1947_);
v___x_1993_ = l_Array_append___redArg(v___x_1991_, v___x_1992_);
lean_dec_ref(v___x_1992_);
v___x_1994_ = l_Lean_TSyntax_getId(v___y_1943_);
lean_inc_n(v___y_1943_, 2);
v___x_1995_ = l_Lake_Name_quoteFrom(v___y_1943_, v___x_1994_, v___x_1967_);
v___x_1996_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
v___x_1997_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_1998_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1968_);
lean_ctor_set(v___x_1998_, 1, v___x_1997_);
v___x_1999_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_2000_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1968_);
lean_ctor_set(v___x_2000_, 1, v___x_1999_);
v___x_2001_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_2002_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
v___x_2003_ = l_Lean_addMacroScope(v_quotContext_1960_, v___x_2002_, v_currMacroScope_1961_);
v___x_2004_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__34));
v___x_2005_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2005_, 0, v___x_1968_);
lean_ctor_set(v___x_2005_, 1, v___x_2001_);
lean_ctor_set(v___x_2005_, 2, v___x_2003_);
lean_ctor_set(v___x_2005_, 3, v___x_2004_);
v___x_2006_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_1944_, 2);
v___x_2007_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___y_1944_, v___x_2006_);
v___x_2008_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_2009_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___y_1944_, v___x_2008_);
v___x_2010_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_2011_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___x_1968_);
lean_ctor_set(v___x_2011_, 1, v___x_2010_);
v___x_2012_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_2013_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_2014_ = lean_box(0);
v___x_2015_ = l_Lean_addMacroScope(v_quotContext_1960_, v___x_2014_, v_currMacroScope_1961_);
v___x_2016_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
lean_inc_ref_n(v___y_1949_, 4);
v___x_2017_ = l_Lean_Name_mkStr3(v___y_1953_, v___y_1952_, v___y_1949_);
v___x_2018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2017_);
v___x_2019_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_2020_ = l_Lean_Name_mkStr3(v___y_1953_, v___x_2019_, v___y_1949_);
v___x_2021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2020_);
v___x_2022_ = l_Lean_Name_mkStr2(v___y_1953_, v___x_2019_);
v___x_2023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2023_, 0, v___x_2022_);
v___x_2024_ = l_Lean_Name_mkStr2(v___y_1953_, v___y_1952_);
v___x_2025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2024_);
v___x_2026_ = l_Lean_Name_mkStr1(v___y_1953_);
v___x_2027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2026_);
v___x_2028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2027_);
lean_ctor_set(v___x_2028_, 1, v___x_1983_);
v___x_2029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2029_, 0, v___x_2025_);
lean_ctor_set(v___x_2029_, 1, v___x_2028_);
v___x_2030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2023_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
v___x_2031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2021_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2018_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
v___x_2033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2016_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
v___x_2034_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2034_, 0, v___x_1968_);
lean_ctor_set(v___x_2034_, 1, v___x_2013_);
lean_ctor_set(v___x_2034_, 2, v___x_2015_);
lean_ctor_set(v___x_2034_, 3, v___x_2033_);
v___x_2035_ = l_Lean_Syntax_node1(v___x_1968_, v___x_2012_, v___x_2034_);
v___x_2036_ = l_Lean_Syntax_node2(v___x_1968_, v___x_2009_, v___x_2011_, v___x_2035_);
v___x_2037_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_2038_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_2039_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___x_1968_);
lean_ctor_set(v___x_2039_, 1, v___x_2038_);
v___x_2040_ = l_Lean_Syntax_node1(v___x_1968_, v___x_2037_, v___x_2039_);
v___x_2041_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_2042_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___x_1968_);
lean_ctor_set(v___x_2042_, 1, v___x_2041_);
lean_inc(v___x_1995_);
v___x_2043_ = l_Lean_Syntax_node1(v___x_1968_, v___x_1973_, v___x_1995_);
lean_inc(v___x_2040_);
v___x_2044_ = l_Lean_Syntax_node3(v___x_1968_, v___x_1973_, v___x_2040_, v___x_2042_, v___x_2043_);
v___x_2045_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_2046_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2046_, 0, v___x_1968_);
lean_ctor_set(v___x_2046_, 1, v___x_2045_);
lean_inc_ref(v___x_2046_);
lean_inc(v___x_2036_);
v___x_2047_ = l_Lean_Syntax_node3(v___x_1968_, v___x_2007_, v___x_2036_, v___x_2044_, v___x_2046_);
v___x_2048_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_2049_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2049_, 0, v___x_1968_);
lean_ctor_set(v___x_2049_, 1, v___x_2048_);
lean_inc(v___y_1945_);
lean_inc_ref(v___x_2049_);
lean_inc_ref(v___x_2000_);
v___x_2050_ = l_Lean_Syntax_node8(v___x_1968_, v___x_1996_, v___x_1975_, v___x_1998_, v___y_1943_, v___x_2000_, v___x_2005_, v___x_2047_, v___x_2049_, v___y_1945_);
v___x_2051_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_2052_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___y_1949_, v___x_2051_);
v___x_2053_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_2054_ = l_Lean_Name_mkStr4(v___y_1953_, v___y_1952_, v___y_1949_, v___x_2053_);
if (lean_obj_tag(v___y_1950_) == 1)
{
lean_object* v_val_2055_; lean_object* v___x_2056_; 
v_val_2055_ = lean_ctor_get(v___y_1950_, 0);
lean_inc(v_val_2055_);
lean_dec_ref_known(v___y_1950_, 1);
v___x_2056_ = l_Array_mkArray1___redArg(v_val_2055_);
lean_inc(v_currMacroScope_1961_);
lean_inc(v_quotContext_1960_);
v___y_1863_ = v_a_1979_;
v___y_1864_ = v___x_1983_;
v___y_1865_ = v___x_2000_;
v___y_1866_ = v___y_1944_;
v___y_1867_ = v___x_1995_;
v___y_1868_ = v___x_2041_;
v___y_1869_ = v___x_2052_;
v___y_1870_ = v___x_2049_;
v___y_1871_ = v___y_1945_;
v___y_1872_ = v___x_2050_;
v___y_1873_ = v___x_1973_;
v___y_1874_ = v_a_1978_;
v___y_1875_ = v___y_1946_;
v___y_1876_ = v___x_2040_;
v___y_1877_ = v___y_1949_;
v___y_1878_ = v_quotContext_1960_;
v___y_1879_ = v___y_1951_;
v___y_1880_ = v___y_1952_;
v___y_1881_ = v_wds_x3f_1956_;
v___y_1882_ = v___x_2036_;
v___y_1883_ = v___x_1974_;
v___y_1884_ = v___y_1943_;
v___y_1885_ = v___x_1975_;
v___y_1886_ = v___x_2046_;
v___y_1887_ = v___x_1993_;
v___y_1888_ = v___y_1948_;
v___y_1889_ = v_currMacroScope_1961_;
v___y_1890_ = v___x_1983_;
v___y_1891_ = v___y_1953_;
v___y_1892_ = v___x_1968_;
v___y_1893_ = v___y_1955_;
v___y_1894_ = v___x_2054_;
v___y_1895_ = v___x_2056_;
goto v___jp_1862_;
}
else
{
lean_object* v___x_2057_; 
lean_dec(v___y_1950_);
v___x_2057_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
lean_inc(v_currMacroScope_1961_);
lean_inc(v_quotContext_1960_);
v___y_1863_ = v_a_1979_;
v___y_1864_ = v___x_1983_;
v___y_1865_ = v___x_2000_;
v___y_1866_ = v___y_1944_;
v___y_1867_ = v___x_1995_;
v___y_1868_ = v___x_2041_;
v___y_1869_ = v___x_2052_;
v___y_1870_ = v___x_2049_;
v___y_1871_ = v___y_1945_;
v___y_1872_ = v___x_2050_;
v___y_1873_ = v___x_1973_;
v___y_1874_ = v_a_1978_;
v___y_1875_ = v___y_1946_;
v___y_1876_ = v___x_2040_;
v___y_1877_ = v___y_1949_;
v___y_1878_ = v_quotContext_1960_;
v___y_1879_ = v___y_1951_;
v___y_1880_ = v___y_1952_;
v___y_1881_ = v_wds_x3f_1956_;
v___y_1882_ = v___x_2036_;
v___y_1883_ = v___x_1974_;
v___y_1884_ = v___y_1943_;
v___y_1885_ = v___x_1975_;
v___y_1886_ = v___x_2046_;
v___y_1887_ = v___x_1993_;
v___y_1888_ = v___y_1948_;
v___y_1889_ = v_currMacroScope_1961_;
v___y_1890_ = v___x_1983_;
v___y_1891_ = v___y_1953_;
v___y_1892_ = v___x_1968_;
v___y_1893_ = v___y_1955_;
v___y_1894_ = v___x_2054_;
v___y_1895_ = v___x_2057_;
goto v___jp_1862_;
}
}
else
{
lean_object* v_a_2058_; lean_object* v_a_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2066_; 
lean_dec(v___x_1976_);
lean_dec_ref_known(v___x_1975_, 3);
lean_dec(v___x_1970_);
lean_dec(v___x_1968_);
lean_dec(v_wds_x3f_1956_);
lean_dec(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec(v___y_1947_);
lean_dec(v___y_1945_);
lean_dec(v___y_1943_);
v_a_2058_ = lean_ctor_get(v___x_1977_, 0);
v_a_2059_ = lean_ctor_get(v___x_1977_, 1);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2061_ = v___x_1977_;
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_a_2059_);
lean_inc(v_a_2058_);
lean_dec(v___x_1977_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2064_; 
if (v_isShared_2062_ == 0)
{
v___x_2064_ = v___x_2061_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_a_2058_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v_a_2059_);
v___x_2064_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
return v___x_2064_;
}
}
}
}
v___jp_2069_:
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; uint8_t v___x_2081_; 
v___x_2076_ = l_Lean_Syntax_getArg(v___x_2068_, v___x_1861_);
v___x_2077_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_2078_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_2079_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_2080_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__56));
lean_inc(v___x_2076_);
v___x_2081_ = l_Lean_Syntax_isOfKind(v___x_2076_, v___x_2080_);
if (v___x_2081_ == 0)
{
lean_object* v___x_2082_; lean_object* v___x_2083_; 
lean_dec(v___x_2076_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2082_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2083_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2082_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2083_;
}
else
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; uint8_t v___x_2087_; 
v___x_2084_ = l_Lean_Syntax_getArg(v___x_2068_, v___x_2067_);
v___x_2085_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_2086_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59));
lean_inc(v___x_2084_);
v___x_2087_ = l_Lean_Syntax_isOfKind(v___x_2084_, v___x_2086_);
if (v___x_2087_ == 0)
{
lean_object* v___x_2088_; lean_object* v___x_2089_; 
lean_dec(v___x_2084_);
lean_dec(v___x_2076_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2088_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2089_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2088_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2089_;
}
else
{
lean_object* v___x_2090_; lean_object* v___x_2091_; uint8_t v___x_2092_; 
v___x_2090_ = l_Lean_Syntax_getArg(v___x_2084_, v___x_1861_);
v___x_2091_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62));
lean_inc(v___x_2090_);
v___x_2092_ = l_Lean_Syntax_isOfKind(v___x_2090_, v___x_2091_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2093_; lean_object* v___x_2094_; 
lean_dec(v___x_2090_);
lean_dec(v___x_2084_);
lean_dec(v___x_2076_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2093_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2094_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2093_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2094_;
}
else
{
lean_object* v___x_2095_; uint8_t v___x_2096_; 
v___x_2095_ = l_Lean_Syntax_getArg(v___x_2090_, v___x_1857_);
v___x_2096_ = l_Lean_Syntax_matchesNull(v___x_2095_, v___x_1857_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; lean_object* v___x_2098_; 
lean_dec(v___x_2090_);
lean_dec(v___x_2084_);
lean_dec(v___x_2076_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2097_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2098_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2097_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2098_;
}
else
{
lean_object* v___x_2099_; uint8_t v___x_2100_; 
v___x_2099_ = l_Lean_Syntax_getArg(v___x_2090_, v___x_1859_);
lean_dec(v___x_2090_);
v___x_2100_ = l_Lean_Syntax_matchesNull(v___x_2099_, v___x_1857_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; 
lean_dec(v___x_2084_);
lean_dec(v___x_2076_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2101_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2102_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2101_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2102_;
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; uint8_t v___x_2106_; 
v___x_2103_ = l_Lean_Syntax_getArg(v___x_2076_, v___x_1859_);
lean_dec(v___x_2076_);
v___x_2104_ = l_Lean_Syntax_getArg(v___x_2084_, v___x_1859_);
v___x_2105_ = l_Lean_Syntax_getArg(v___x_2084_, v___x_2067_);
lean_dec(v___x_2084_);
v___x_2106_ = l_Lean_Syntax_isNone(v___x_2105_);
if (v___x_2106_ == 0)
{
uint8_t v___x_2107_; 
lean_inc(v___x_2105_);
v___x_2107_ = l_Lean_Syntax_matchesNull(v___x_2105_, v___x_1859_);
if (v___x_2107_ == 0)
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
lean_dec(v___x_2105_);
lean_dec(v___x_2104_);
lean_dec(v___x_2103_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2108_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2109_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2108_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2109_;
}
else
{
lean_object* v_wds_x3f_2110_; lean_object* v___x_2111_; uint8_t v___x_2112_; 
v_wds_x3f_2110_ = l_Lean_Syntax_getArg(v___x_2105_, v___x_1857_);
lean_dec(v___x_2105_);
v___x_2111_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_2110_);
v___x_2112_ = l_Lean_Syntax_isOfKind(v_wds_x3f_2110_, v___x_2111_);
if (v___x_2112_ == 0)
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
lean_dec(v_wds_x3f_2110_);
lean_dec(v___x_2104_);
lean_dec(v___x_2103_);
lean_dec(v_pkg_x3f_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec(v_kw_1941_);
v___x_2113_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2114_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2113_, v___y_2074_, v___y_2075_);
lean_dec(v___x_2068_);
return v___x_2114_;
}
else
{
lean_object* v___x_2115_; 
lean_dec(v___x_2068_);
v___x_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2115_, 0, v_wds_x3f_2110_);
v___y_1943_ = v___y_2071_;
v___y_1944_ = v___x_2079_;
v___y_1945_ = v___x_2103_;
v___y_1946_ = v___x_2080_;
v___y_1947_ = v___y_2070_;
v___y_1948_ = v___x_2086_;
v___y_1949_ = v___x_2085_;
v___y_1950_ = v___y_2072_;
v___y_1951_ = v___x_2104_;
v___y_1952_ = v___x_2078_;
v___y_1953_ = v___x_2077_;
v___y_1954_ = v_pkg_x3f_2073_;
v___y_1955_ = v___x_2091_;
v_wds_x3f_1956_ = v___x_2115_;
v___y_1957_ = v___y_2074_;
v___y_1958_ = v___y_2075_;
goto v___jp_1942_;
}
}
}
else
{
lean_object* v___x_2116_; 
lean_dec(v___x_2105_);
lean_dec(v___x_2068_);
v___x_2116_ = lean_box(0);
v___y_1943_ = v___y_2071_;
v___y_1944_ = v___x_2079_;
v___y_1945_ = v___x_2103_;
v___y_1946_ = v___x_2080_;
v___y_1947_ = v___y_2070_;
v___y_1948_ = v___x_2086_;
v___y_1949_ = v___x_2085_;
v___y_1950_ = v___y_2072_;
v___y_1951_ = v___x_2104_;
v___y_1952_ = v___x_2078_;
v___y_1953_ = v___x_2077_;
v___y_1954_ = v_pkg_x3f_2073_;
v___y_1955_ = v___x_2091_;
v_wds_x3f_1956_ = v___x_2116_;
v___y_1957_ = v___y_2074_;
v___y_1958_ = v___y_2075_;
goto v___jp_1942_;
}
}
}
}
}
}
}
v___jp_2118_:
{
uint8_t v___x_2121_; 
lean_inc(v___x_2068_);
v___x_2121_ = l_Lean_Syntax_isOfKind(v___x_2068_, v___x_2117_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_dec(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec(v_kw_1941_);
v___x_2122_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2123_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2122_, v_a_1765_, v_a_1766_);
lean_dec(v___x_2068_);
return v___x_2123_;
}
else
{
lean_object* v___x_2124_; lean_object* v___x_2125_; uint8_t v___x_2126_; 
v___x_2124_ = l_Lean_Syntax_getArg(v___x_2068_, v___x_1857_);
v___x_2125_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41));
lean_inc(v___x_2124_);
v___x_2126_ = l_Lean_Syntax_isOfKind(v___x_2124_, v___x_2125_);
if (v___x_2126_ == 0)
{
lean_object* v___x_2127_; lean_object* v___x_2128_; 
lean_dec(v___x_2124_);
lean_dec(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec(v_kw_1941_);
v___x_2127_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2128_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2127_, v_a_1765_, v_a_1766_);
lean_dec(v___x_2068_);
return v___x_2128_;
}
else
{
lean_object* v_id_2129_; lean_object* v___x_2130_; uint8_t v___x_2131_; 
v_id_2129_ = l_Lean_Syntax_getArg(v___x_2124_, v___x_1857_);
lean_dec(v___x_2124_);
v___x_2130_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__43));
lean_inc(v_id_2129_);
v___x_2131_ = l_Lean_Syntax_isOfKind(v_id_2129_, v___x_2130_);
if (v___x_2131_ == 0)
{
lean_object* v___x_2132_; lean_object* v___x_2133_; 
lean_dec(v_id_2129_);
lean_dec(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec(v_kw_1941_);
v___x_2132_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2133_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2132_, v_a_1765_, v_a_1766_);
lean_dec(v___x_2068_);
return v___x_2133_;
}
else
{
lean_object* v___x_2134_; uint8_t v___x_2135_; 
v___x_2134_ = l_Lean_Syntax_getArg(v___x_2068_, v___x_1859_);
v___x_2135_ = l_Lean_Syntax_isNone(v___x_2134_);
if (v___x_2135_ == 0)
{
uint8_t v___x_2136_; 
lean_inc(v___x_2134_);
v___x_2136_ = l_Lean_Syntax_matchesNull(v___x_2134_, v___x_1859_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2137_; lean_object* v___x_2138_; 
lean_dec(v___x_2134_);
lean_dec(v_id_2129_);
lean_dec(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec(v_kw_1941_);
v___x_2137_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__39));
v___x_2138_ = l_Lean_Macro_throwErrorAt___redArg(v___x_2068_, v___x_2137_, v_a_1765_, v_a_1766_);
lean_dec(v___x_2068_);
return v___x_2138_;
}
else
{
lean_object* v_pkg_x3f_2139_; lean_object* v___x_2140_; 
v_pkg_x3f_2139_ = l_Lean_Syntax_getArg(v___x_2134_, v___x_1857_);
lean_dec(v___x_2134_);
v___x_2140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2140_, 0, v_pkg_x3f_2139_);
v___y_2070_ = v___y_2119_;
v___y_2071_ = v_id_2129_;
v___y_2072_ = v___y_2120_;
v_pkg_x3f_2073_ = v___x_2140_;
v___y_2074_ = v_a_1765_;
v___y_2075_ = v_a_1766_;
goto v___jp_2069_;
}
}
else
{
lean_object* v___x_2141_; 
lean_dec(v___x_2134_);
v___x_2141_ = lean_box(0);
v___y_2070_ = v___y_2119_;
v___y_2071_ = v_id_2129_;
v___y_2072_ = v___y_2120_;
v_pkg_x3f_2073_ = v___x_2141_;
v___y_2074_ = v_a_1765_;
v___y_2075_ = v_a_1766_;
goto v___jp_2069_;
}
}
}
}
}
v___jp_2142_:
{
lean_object* v___x_2144_; 
v___x_2144_ = l_Lean_Syntax_getOptional_x3f(v___x_1858_);
lean_dec(v___x_1858_);
if (!lean_is_scalar(v___x_2144_))
{
lean_object* v_val_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2153_; 
v_val_2146_ = lean_ctor_get(v___x_2144_, 0);
v_isSharedCheck_2153_ = !lean_is_exclusive(v___x_2144_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2148_ = v___x_2144_;
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_val_2146_);
lean_dec(v___x_2144_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2151_; 
if (v_isShared_2149_ == 0)
{
v___x_2151_ = v___x_2148_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_val_2146_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
v___y_2119_ = v___y_2143_;
v___y_2120_ = v___x_2151_;
goto v___jp_2118_;
}
}
}
else
{
lean_object* v___x_2145_; 
v___x_2145_ = lean_box(0);
v___y_2119_ = v___y_2143_;
v___y_2120_ = v___x_2145_;
goto v___jp_2118_;
}
}
}
v___jp_1767_:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; 
lean_inc_ref_n(v___y_1786_, 2);
v___x_1801_ = l_Array_append___redArg(v___y_1786_, v___y_1800_);
lean_dec_ref(v___y_1800_);
lean_inc_n(v___y_1779_, 4);
lean_inc_n(v___y_1797_, 23);
v___x_1802_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1802_, 0, v___y_1797_);
lean_ctor_set(v___x_1802_, 1, v___y_1779_);
lean_ctor_set(v___x_1802_, 2, v___x_1801_);
lean_inc(v___y_1769_);
lean_inc(v___y_1776_);
lean_inc_n(v___y_1792_, 2);
v___x_1803_ = l_Lean_Syntax_node4(v___y_1797_, v___y_1792_, v___y_1776_, v___y_1790_, v___y_1769_, v___x_1802_);
v___x_1804_ = l_Lean_Syntax_node4(v___y_1797_, v___y_1789_, v___y_1798_, v___y_1785_, v___y_1770_, v___x_1803_);
lean_inc(v___y_1775_);
v___x_1805_ = l_Lean_Syntax_node2(v___y_1797_, v___y_1775_, v___y_1796_, v___x_1804_);
v___x_1806_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
lean_inc_ref_n(v___y_1773_, 2);
lean_inc_ref_n(v___y_1784_, 3);
lean_inc_ref_n(v___y_1795_, 3);
v___x_1807_ = l_Lean_Name_mkStr4(v___y_1795_, v___y_1784_, v___y_1773_, v___x_1806_);
v___x_1808_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_1809_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1809_, 0, v___y_1797_);
lean_ctor_set(v___x_1809_, 1, v___x_1808_);
lean_inc_ref(v___y_1774_);
v___x_1810_ = l_Lean_Syntax_SepArray_ofElems(v___y_1774_, v___y_1791_);
lean_dec_ref(v___y_1791_);
v___x_1811_ = l_Array_append___redArg(v___y_1786_, v___x_1810_);
lean_dec_ref(v___x_1810_);
v___x_1812_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1812_, 0, v___y_1797_);
lean_ctor_set(v___x_1812_, 1, v___y_1779_);
lean_ctor_set(v___x_1812_, 2, v___x_1811_);
v___x_1813_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_1814_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1814_, 0, v___y_1797_);
lean_ctor_set(v___x_1814_, 1, v___x_1813_);
v___x_1815_ = l_Lean_Syntax_node3(v___y_1797_, v___x_1807_, v___x_1809_, v___x_1812_, v___x_1814_);
v___x_1816_ = l_Lean_Syntax_node1(v___y_1797_, v___y_1779_, v___x_1815_);
lean_inc_n(v___y_1788_, 9);
v___x_1817_ = l_Lean_Syntax_node7(v___y_1797_, v___y_1799_, v___y_1788_, v___x_1816_, v___y_1788_, v___y_1788_, v___y_1788_, v___y_1788_, v___y_1788_);
v___x_1818_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
lean_inc_ref(v___y_1782_);
v___x_1819_ = l_Lean_Name_mkStr4(v___y_1795_, v___y_1784_, v___y_1782_, v___x_1818_);
v___x_1820_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_1821_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1821_, 0, v___y_1797_);
lean_ctor_set(v___x_1821_, 1, v___x_1820_);
v___x_1822_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_1823_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
lean_inc_n(v___y_1793_, 2);
lean_inc_n(v___y_1783_, 2);
v___x_1824_ = l_Lean_addMacroScope(v___y_1783_, v___x_1823_, v___y_1793_);
lean_inc_n(v___y_1772_, 3);
v___x_1825_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1825_, 0, v___y_1797_);
lean_ctor_set(v___x_1825_, 1, v___x_1822_);
lean_ctor_set(v___x_1825_, 2, v___x_1824_);
lean_ctor_set(v___x_1825_, 3, v___y_1772_);
v___x_1826_ = l_Lean_Syntax_node2(v___y_1797_, v___y_1780_, v___x_1825_, v___y_1788_);
v___x_1827_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_1828_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_1829_ = l_Lean_addMacroScope(v___y_1783_, v___x_1828_, v___y_1793_);
v___x_1830_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8));
lean_inc(v___y_1794_);
v___x_1831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
lean_ctor_set(v___x_1831_, 1, v___y_1794_);
v___x_1832_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__9));
v___x_1833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1833_, 0, v___x_1832_);
lean_ctor_set(v___x_1833_, 1, v___y_1772_);
v___x_1834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1831_);
lean_ctor_set(v___x_1834_, 1, v___x_1833_);
v___x_1835_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1835_, 0, v___y_1797_);
lean_ctor_set(v___x_1835_, 1, v___x_1827_);
lean_ctor_set(v___x_1835_, 2, v___x_1829_);
lean_ctor_set(v___x_1835_, 3, v___x_1834_);
lean_inc(v___y_1781_);
v___x_1836_ = l_Lean_Syntax_node2(v___y_1797_, v___y_1781_, v___y_1771_, v___x_1835_);
v___x_1837_ = l_Lean_Syntax_node1(v___y_1797_, v___y_1779_, v___x_1836_);
v___x_1838_ = l_Lean_Syntax_node2(v___y_1797_, v___y_1778_, v___y_1788_, v___x_1837_);
v___x_1839_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_1840_ = l_Lean_Name_mkStr4(v___y_1795_, v___y_1784_, v___y_1773_, v___x_1839_);
v___x_1841_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_1842_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___y_1797_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
v___x_1843_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_1844_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_1845_ = l_Lean_addMacroScope(v___y_1783_, v___x_1844_, v___y_1793_);
v___x_1846_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1846_, 0, v___y_1797_);
lean_ctor_set(v___x_1846_, 1, v___x_1843_);
lean_ctor_set(v___x_1846_, 2, v___x_1845_);
lean_ctor_set(v___x_1846_, 3, v___y_1772_);
v___x_1847_ = l_Lean_Syntax_node3(v___y_1797_, v___x_1840_, v___y_1787_, v___x_1842_, v___x_1846_);
v___x_1848_ = l_Lean_Syntax_node4(v___y_1797_, v___y_1792_, v___y_1776_, v___x_1847_, v___y_1769_, v___y_1788_);
v___x_1849_ = l_Lean_Syntax_node5(v___y_1797_, v___x_1819_, v___x_1821_, v___x_1826_, v___x_1838_, v___x_1848_, v___y_1788_);
v___x_1850_ = l_Lean_Syntax_node2(v___y_1797_, v___y_1775_, v___x_1817_, v___x_1849_);
v___x_1851_ = l_Lean_Syntax_node3(v___y_1797_, v___y_1779_, v___y_1777_, v___x_1805_, v___x_1850_);
v___x_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1851_);
lean_ctor_set(v___x_1852_, 1, v___y_1768_);
return v___x_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___boxed(lean_object* v_stx_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_){
_start:
{
lean_object* v_res_2167_; 
v_res_2167_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand(v_stx_2164_, v_a_2165_, v_a_2166_);
lean_dec_ref(v_a_2165_);
return v_res_2167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1(){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2173_ = l_Lean_Elab_macroAttribute;
v___x_2174_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16));
v___x_2175_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___closed__1));
v___x_2176_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2173_, v___x_2174_, v___x_2175_, v___x_2176_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___boxed(lean_object* v_a_2179_){
_start:
{
lean_object* v_res_2180_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1();
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
return v_res_2180_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDecl___redArg(lean_object* v_pkg_2181_, lean_object* v_name_2182_, lean_object* v_kind_2183_, lean_object* v_config_2184_){
_start:
{
lean_object* v___x_2185_; 
v___x_2185_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2185_, 0, v_pkg_2181_);
lean_ctor_set(v___x_2185_, 1, v_name_2182_);
lean_ctor_set(v___x_2185_, 2, v_kind_2183_);
lean_ctor_set(v___x_2185_, 3, v_config_2184_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDecl(lean_object* v_pkg_2186_, lean_object* v_name_2187_, lean_object* v_kind_2188_, lean_object* v_config_2189_, lean_object* v_inst_2190_, lean_object* v_inst_2191_){
_start:
{
lean_object* v___x_2192_; 
v___x_2192_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2192_, 0, v_pkg_2186_);
lean_ctor_set(v___x_2192_, 1, v_name_2187_);
lean_ctor_set(v___x_2192_, 2, v_kind_2188_);
lean_ctor_set(v___x_2192_, 3, v_config_2189_);
return v___x_2192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
lean_object* v___y_2196_; uint8_t v___y_2197_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2193_);
v___y_2196_ = _res.v0;
v___y_2197_ = _res.v1;
}
if (v___y_2197_ == 0)
{
uint8_t v___x_2198_; lean_object* v___x_2199_; uint8_t v_tag_2200_; 
v___x_2198_ = 0;
v___x_2199_ = l_Lean_SourceInfo_fromRef(v___y_2196_, v___x_2198_);
lean_dec(v___y_2196_);
v_tag_2200_ = 0;
struct lean_results_1 _res = {v___x_2199_, v_tag_2200_};
return _res;
}
else
{
uint8_t v_tag_2201_; 
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2196_, v_tag_2201_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0___boxed(lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
lean_object* v_res_2205_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v___y_2202_, v___y_2203_);
v_res_2205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2205_, 0, _res.v0);
}
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
return v_res_2205_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1(void){
_start:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2207_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__0));
v___x_2208_ = l_String_toRawSubstring_x27(v___x_2207_);
return v___x_2208_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5(void){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__4));
v___x_2215_ = l_String_toRawSubstring_x27(v___x_2214_);
return v___x_2215_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__10(void){
_start:
{
lean_object* v___x_2226_; 
v___x_2226_ = l_instMonadEIO___redArg();
return v___x_2226_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__11(void){
_start:
{
lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___x_2227_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__10, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__10_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__10);
v___x_2228_ = l_StateRefT_x27_instMonad___redArg(v___x_2227_);
return v___x_2228_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18(void){
_start:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; 
v___x_2247_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__17));
v___x_2248_ = l_String_toRawSubstring_x27(v___x_2247_);
return v___x_2248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef(lean_object* v_tyName_2251_, lean_object* v_attr_2252_, lean_object* v_kind_2253_, lean_object* v_inst_2254_, lean_object* v_delTyName_2255_, lean_object* v_doc_x3f_2256_, lean_object* v_attrs_x3f_2257_, lean_object* v_nameStx_x3f_2258_, lean_object* v_cfg_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
lean_object* v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2383_; lean_object* v___y_2384_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v_a_2398_; lean_object* v___x_2479_; lean_object* v_toApplicative_2480_; lean_object* v_toFunctor_2481_; lean_object* v_toSeq_2482_; lean_object* v_toSeqLeft_2483_; lean_object* v_toSeqRight_2484_; lean_object* v___f_2485_; lean_object* v___f_2486_; lean_object* v___f_2487_; lean_object* v___f_2488_; lean_object* v___x_2489_; lean_object* v___f_2490_; lean_object* v___f_2491_; lean_object* v___f_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___y_2496_; uint8_t v___y_2497_; 
v___x_2479_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__11, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__11_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__11);
v_toApplicative_2480_ = lean_ctor_get(v___x_2479_, 0);
v_toFunctor_2481_ = lean_ctor_get(v_toApplicative_2480_, 0);
v_toSeq_2482_ = lean_ctor_get(v_toApplicative_2480_, 2);
v_toSeqLeft_2483_ = lean_ctor_get(v_toApplicative_2480_, 3);
v_toSeqRight_2484_ = lean_ctor_get(v_toApplicative_2480_, 4);
v___f_2485_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__12));
v___f_2486_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__13));
lean_inc_ref_n(v_toFunctor_2481_, 2);
v___f_2487_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2487_, 0, v_toFunctor_2481_);
v___f_2488_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2488_, 0, v_toFunctor_2481_);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___f_2487_);
lean_ctor_set(v___x_2489_, 1, v___f_2488_);
lean_inc(v_toSeqRight_2484_);
v___f_2490_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2490_, 0, v_toSeqRight_2484_);
lean_inc(v_toSeqLeft_2483_);
v___f_2491_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2491_, 0, v_toSeqLeft_2483_);
lean_inc(v_toSeq_2482_);
v___f_2492_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2492_, 0, v_toSeq_2482_);
v___x_2493_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2489_);
lean_ctor_set(v___x_2493_, 1, v___f_2485_);
lean_ctor_set(v___x_2493_, 2, v___f_2492_);
lean_ctor_set(v___x_2493_, 3, v___f_2491_);
lean_ctor_set(v___x_2493_, 4, v___f_2490_);
v___x_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2494_, 0, v___x_2493_);
lean_ctor_set(v___x_2494_, 1, v___f_2486_);
v___x_2495_ = l_Lean_Elab_Command_instMonadRefCommandElabM;
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_2260_);
v___y_2496_ = _res.v0;
v___y_2497_ = _res.v1;
}
if (v___y_2497_ == 0)
{
uint8_t v___x_2498_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v___y_2505_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2508_; lean_object* v___y_2509_; lean_object* v___y_2510_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v_a_2554_; lean_object* v___x_2583_; lean_object* v___y_2584_; uint8_t v___y_2585_; 
v___x_2498_ = 0;
v___x_2583_ = l_Lean_SourceInfo_fromRef(v___y_2496_, v___x_2498_);
lean_dec(v___y_2496_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_2260_);
v___y_2584_ = _res.v0;
v___y_2585_ = _res.v1;
}
if (v___y_2585_ == 0)
{
lean_object* v___x_2586_; lean_object* v_quotContext_x3f_2587_; lean_object* v_a_2589_; 
v___x_2586_ = l_Lean_Elab_Command_instMonadEnvCommandElabM;
v_quotContext_x3f_2587_ = lean_ctor_get(v_a_2260_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2587_))
{
lean_object* v_val_2629_; 
v_val_2629_ = lean_ctor_get(v_quotContext_x3f_2587_, 0);
lean_inc(v_val_2629_);
v_a_2589_ = v_val_2629_;
goto v___jp_2588_;
}
else
{
lean_object* v___x_10771__overap_2624_; lean_object* v___x_2625_; 
lean_inc_ref(v___x_2494_);
v___x_10771__overap_2624_ = l_Lean_getMainModule___redArg(v___x_2494_, v___x_2586_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
v___x_2625_ = lean_apply_3(v___x_10771__overap_2624_, v_a_2260_, v_a_2261_, lean_box(0));
if (lean_obj_tag(v___x_2625_) == 0)
{
lean_object* v_a_2626_; 
v_a_2626_ = lean_ctor_get(v___x_2625_, 0);
lean_inc(v_a_2626_);
lean_dec_ref_known(v___x_2625_, 1);
v_a_2589_ = v_a_2626_;
goto v___jp_2588_;
}
else
{
lean_object* v_a_2627_; uint8_t v_tag_2628_; 
lean_dec(v___y_2584_);
lean_dec(v___x_2583_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_cfg_2259_);
lean_dec(v_nameStx_x3f_2258_);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
lean_dec(v_attr_2252_);
lean_dec(v_tyName_2251_);
v_a_2627_ = lean_ctor_get(v___x_2625_, 0);
lean_inc(v_a_2627_);
lean_dec_ref_known(v___x_2625_, 1);
v_tag_2628_ = 1;
struct lean_results_1 _res = {v_a_2627_, v_tag_2628_};
return _res;
}
}
v___jp_2588_:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___y_2595_; uint8_t v___y_2596_; 
v___x_2590_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18);
v___x_2591_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19));
v___x_2592_ = l_Lean_addMacroScope(v_a_2589_, v___x_2591_, v___y_2584_);
v___x_2593_ = lean_box(0);
v___x_2594_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2594_, 0, v___x_2583_);
lean_ctor_set(v___x_2594_, 1, v___x_2590_);
lean_ctor_set(v___x_2594_, 2, v___x_2592_);
lean_ctor_set(v___x_2594_, 3, v___x_2593_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v_nameStx_x3f_2258_, v_a_2260_, v_a_2261_);
v___y_2595_ = _res.v0;
v___y_2596_ = _res.v1;
}
if (v___y_2596_ == 0)
{
lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___y_2603_; uint8_t v___y_2604_; 
v___x_2597_ = l_Lean_TSyntax_getId(v___y_2595_);
lean_inc(v___y_2595_);
v___x_2598_ = l_Lake_Name_quoteFrom(v___y_2595_, v___x_2597_, v___x_2498_);
v___x_2599_ = lean_unsigned_to_nat(1u);
v___x_2600_ = lean_mk_empty_array_with_capacity(v___x_2599_);
lean_inc(v___x_2598_);
v___x_2601_ = lean_array_push(v___x_2600_, v___x_2598_);
lean_inc(v_tyName_2251_);
v___x_2602_ = l_Lean_Syntax_mkCApp(v_tyName_2251_, v___x_2601_);
lean_inc(v_cfg_2259_);
lean_inc_ref(v___x_2594_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef(v_tyName_2251_, v_inst_2254_, v___x_2594_, v___x_2602_, v_cfg_2259_, v_a_2260_, v_a_2261_);
v___y_2603_ = _res.v0;
v___y_2604_ = _res.v1;
}
if (v___y_2604_ == 0)
{
lean_object* v___x_2605_; lean_object* v___y_2606_; uint8_t v___y_2607_; 
lean_inc(v___y_2603_);
v___x_2605_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_2605_, 0, v___y_2603_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_cfg_2259_, v___y_2603_, v___x_2605_, v_a_2260_, v_a_2261_);
v___y_2606_ = _res.v0;
v___y_2607_ = _res.v1;
}
if (v___y_2607_ == 0)
{
lean_object* v___x_10750__overap_2608_; lean_object* v___x_2609_; 
lean_dec(v___y_2606_);
lean_inc_ref(v___x_2494_);
v___x_10750__overap_2608_ = l_Lean_mkIdentFromRef___redArg(v___x_2494_, v___x_2495_, v_attr_2252_, v___x_2498_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
v___x_2609_ = lean_apply_3(v___x_10750__overap_2608_, v_a_2260_, v_a_2261_, lean_box(0));
if (lean_obj_tag(v___x_2609_) == 0)
{
lean_object* v_a_2610_; lean_object* v___y_2611_; uint8_t v___y_2612_; 
v_a_2610_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_a_2610_);
lean_dec_ref_known(v___x_2609_, 1);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_2260_, v_a_2261_);
v___y_2611_ = _res.v0;
v___y_2612_ = _res.v1;
}
if (v___y_2612_ == 0)
{
lean_object* v___y_2613_; uint8_t v___y_2614_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_2260_);
v___y_2613_ = _res.v0;
v___y_2614_ = _res.v1;
}
if (v___y_2614_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_2587_))
{
lean_object* v_val_2620_; 
v_val_2620_ = lean_ctor_get(v_quotContext_x3f_2587_, 0);
lean_inc(v_val_2620_);
v___y_2547_ = v___y_2613_;
v___y_2548_ = v___x_2593_;
v___y_2549_ = v___x_2598_;
v___y_2550_ = v___x_2594_;
v___y_2551_ = v_a_2610_;
v___y_2552_ = v___y_2595_;
v___y_2553_ = v___y_2611_;
v_a_2554_ = v_val_2620_;
goto v___jp_2546_;
}
else
{
lean_object* v___x_10769__overap_2615_; lean_object* v___x_2616_; 
lean_inc_ref(v___x_2494_);
v___x_10769__overap_2615_ = l_Lean_getMainModule___redArg(v___x_2494_, v___x_2586_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
v___x_2616_ = lean_apply_3(v___x_10769__overap_2615_, v_a_2260_, v_a_2261_, lean_box(0));
if (lean_obj_tag(v___x_2616_) == 0)
{
lean_object* v_a_2617_; 
v_a_2617_ = lean_ctor_get(v___x_2616_, 0);
lean_inc(v_a_2617_);
lean_dec_ref_known(v___x_2616_, 1);
v___y_2547_ = v___y_2613_;
v___y_2548_ = v___x_2593_;
v___y_2549_ = v___x_2598_;
v___y_2550_ = v___x_2594_;
v___y_2551_ = v_a_2610_;
v___y_2552_ = v___y_2595_;
v___y_2553_ = v___y_2611_;
v_a_2554_ = v_a_2617_;
goto v___jp_2546_;
}
else
{
lean_object* v_a_2618_; uint8_t v_tag_2619_; 
lean_dec(v___y_2613_);
lean_dec(v___y_2611_);
lean_dec(v_a_2610_);
lean_dec(v___x_2598_);
lean_dec(v___y_2595_);
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
v_a_2618_ = lean_ctor_get(v___x_2616_, 0);
lean_inc(v_a_2618_);
lean_dec_ref_known(v___x_2616_, 1);
v_tag_2619_ = 1;
struct lean_results_1 _res = {v_a_2618_, v_tag_2619_};
return _res;
}
}
}
else
{
uint8_t v_tag_2621_; 
lean_dec(v___y_2611_);
lean_dec(v_a_2610_);
lean_dec(v___x_2598_);
lean_dec(v___y_2595_);
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
v_tag_2621_ = 1;
struct lean_results_1 _res = {v___y_2613_, v_tag_2621_};
return _res;
}
}
else
{
uint8_t v_tag_2622_; 
lean_dec(v_a_2610_);
lean_dec(v___x_2598_);
lean_dec(v___y_2595_);
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
v_tag_2622_ = 1;
struct lean_results_1 _res = {v___y_2611_, v_tag_2622_};
return _res;
}
}
else
{
lean_dec(v___x_2598_);
lean_dec(v___y_2595_);
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2609_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2609_);
lean_dec_ref(v___x_2609_);
return _res;
}
}
else
{
uint8_t v_tag_2623_; 
lean_dec(v___x_2598_);
lean_dec(v___y_2595_);
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
lean_dec(v_attr_2252_);
v_tag_2623_ = 1;
struct lean_results_1 _res = {v___y_2606_, v_tag_2623_};
return _res;
}
}
else
{
lean_dec(v___x_2598_);
lean_dec(v___y_2595_);
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_cfg_2259_);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
lean_dec(v_attr_2252_);
struct lean_results_1 _res = {v___y_2603_, v___y_2604_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_2594_, 4);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_cfg_2259_);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
lean_dec(v_attr_2252_);
lean_dec(v_tyName_2251_);
struct lean_results_1 _res = {v___y_2595_, v___y_2596_};
return _res;
}
}
}
else
{
uint8_t v_tag_2630_; 
lean_dec(v___x_2583_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_cfg_2259_);
lean_dec(v_nameStx_x3f_2258_);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
lean_dec(v_attr_2252_);
lean_dec(v_tyName_2251_);
v_tag_2630_ = 1;
struct lean_results_1 _res = {v___y_2584_, v_tag_2630_};
return _res;
}
v___jp_2499_:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_10755__overap_2525_; lean_object* v___x_2526_; 
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2505_);
lean_inc_n(v___y_2508_, 3);
v___x_2515_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2515_, 0, v___y_2508_);
lean_ctor_set(v___x_2515_, 1, v___y_2505_);
lean_ctor_set(v___x_2515_, 2, v___y_2511_);
lean_inc_ref(v___x_2515_);
v___x_2516_ = l_Lean_Syntax_node1(v___y_2508_, v___y_2512_, v___x_2515_);
v___x_2517_ = l_Lean_Syntax_node2(v___y_2508_, v___y_2502_, v___y_2513_, v___x_2515_);
v___x_2518_ = l_Lean_Syntax_node2(v___y_2508_, v___y_2514_, v___x_2516_, v___x_2517_);
v___x_2519_ = lean_unsigned_to_nat(2u);
v___x_2520_ = lean_mk_empty_array_with_capacity(v___x_2519_);
v___x_2521_ = lean_array_push(v___x_2520_, v___y_2500_);
v___x_2522_ = lean_array_push(v___x_2521_, v___x_2518_);
v___x_2523_ = l_Lake_DSL_expandAttrs(v_attrs_x3f_2257_);
v___x_2524_ = l_Array_append___redArg(v___x_2522_, v___x_2523_);
lean_dec_ref(v___x_2523_);
lean_inc_ref(v___x_2494_);
v___x_10755__overap_2525_ = l_Lean_mkIdentFromRef___redArg(v___x_2494_, v___x_2495_, v_delTyName_2255_, v___x_2498_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
v___x_2526_ = lean_apply_3(v___x_10755__overap_2525_, v_a_2260_, v_a_2261_, lean_box(0));
if (lean_obj_tag(v___x_2526_) == 0)
{
lean_object* v_a_2527_; lean_object* v___y_2528_; uint8_t v___y_2529_; 
v_a_2527_ = lean_ctor_get(v___x_2526_, 0);
lean_inc(v_a_2527_);
lean_dec_ref_known(v___x_2526_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_2260_);
v___y_2528_ = _res.v0;
v___y_2529_ = _res.v1;
}
if (v___y_2529_ == 0)
{
lean_object* v___x_2530_; lean_object* v___y_2531_; uint8_t v___y_2532_; 
v___x_2530_ = l_Lake_Name_quoteFrom(v___y_2528_, v_kind_2253_, v___x_2498_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_2260_, v_a_2261_);
v___y_2531_ = _res.v0;
v___y_2532_ = _res.v1;
}
if (v___y_2532_ == 0)
{
lean_object* v___y_2533_; uint8_t v___y_2534_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_2260_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
if (v___y_2534_ == 0)
{
lean_object* v___x_2535_; lean_object* v_quotContext_x3f_2536_; 
v___x_2535_ = l_Lean_Elab_Command_instMonadEnvCommandElabM;
v_quotContext_x3f_2536_ = lean_ctor_get(v_a_2260_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2536_))
{
lean_object* v_val_2542_; 
lean_dec_ref_known(v___x_2494_, 2);
v_val_2542_ = lean_ctor_get(v_quotContext_x3f_2536_, 0);
lean_inc(v_val_2542_);
v___y_2383_ = v___y_2501_;
v___y_2384_ = v___x_2530_;
v___y_2385_ = v___x_2524_;
v___y_2386_ = v___y_2503_;
v___y_2387_ = v___y_2504_;
v___y_2388_ = v___y_2505_;
v___y_2389_ = v_a_2527_;
v___y_2390_ = v___y_2506_;
v___y_2391_ = v___x_2519_;
v___y_2392_ = v___y_2507_;
v___y_2393_ = v___y_2509_;
v___y_2394_ = v___y_2510_;
v___y_2395_ = v___y_2531_;
v___y_2396_ = v___y_2533_;
v___y_2397_ = v___y_2511_;
v_a_2398_ = v_val_2542_;
goto v___jp_2382_;
}
else
{
lean_object* v___x_10764__overap_2537_; lean_object* v___x_2538_; 
v___x_10764__overap_2537_ = l_Lean_getMainModule___redArg(v___x_2494_, v___x_2535_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
v___x_2538_ = lean_apply_3(v___x_10764__overap_2537_, v_a_2260_, v_a_2261_, lean_box(0));
if (lean_obj_tag(v___x_2538_) == 0)
{
lean_object* v_a_2539_; 
v_a_2539_ = lean_ctor_get(v___x_2538_, 0);
lean_inc(v_a_2539_);
lean_dec_ref_known(v___x_2538_, 1);
v___y_2383_ = v___y_2501_;
v___y_2384_ = v___x_2530_;
v___y_2385_ = v___x_2524_;
v___y_2386_ = v___y_2503_;
v___y_2387_ = v___y_2504_;
v___y_2388_ = v___y_2505_;
v___y_2389_ = v_a_2527_;
v___y_2390_ = v___y_2506_;
v___y_2391_ = v___x_2519_;
v___y_2392_ = v___y_2507_;
v___y_2393_ = v___y_2509_;
v___y_2394_ = v___y_2510_;
v___y_2395_ = v___y_2531_;
v___y_2396_ = v___y_2533_;
v___y_2397_ = v___y_2511_;
v_a_2398_ = v_a_2539_;
goto v___jp_2382_;
}
else
{
lean_object* v_a_2540_; uint8_t v_tag_2541_; 
lean_dec(v___y_2533_);
lean_dec(v___y_2531_);
lean_dec(v___x_2530_);
lean_dec(v_a_2527_);
lean_dec_ref(v___x_2524_);
lean_dec(v___y_2507_);
lean_dec(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec(v_doc_x3f_2256_);
v_a_2540_ = lean_ctor_get(v___x_2538_, 0);
lean_inc(v_a_2540_);
lean_dec_ref_known(v___x_2538_, 1);
v_tag_2541_ = 1;
struct lean_results_1 _res = {v_a_2540_, v_tag_2541_};
return _res;
}
}
}
else
{
uint8_t v_tag_2543_; 
lean_dec(v___y_2531_);
lean_dec(v___x_2530_);
lean_dec(v_a_2527_);
lean_dec_ref(v___x_2524_);
lean_dec(v___y_2507_);
lean_dec(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_doc_x3f_2256_);
v_tag_2543_ = 1;
struct lean_results_1 _res = {v___y_2533_, v_tag_2543_};
return _res;
}
}
else
{
uint8_t v_tag_2544_; 
lean_dec(v___x_2530_);
lean_dec(v_a_2527_);
lean_dec_ref(v___x_2524_);
lean_dec(v___y_2507_);
lean_dec(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_doc_x3f_2256_);
v_tag_2544_ = 1;
struct lean_results_1 _res = {v___y_2531_, v_tag_2544_};
return _res;
}
}
else
{
uint8_t v_tag_2545_; 
lean_dec(v_a_2527_);
lean_dec_ref(v___x_2524_);
lean_dec(v___y_2507_);
lean_dec(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_kind_2253_);
v_tag_2545_ = 1;
struct lean_results_1 _res = {v___y_2528_, v_tag_2545_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2524_);
lean_dec(v___y_2507_);
lean_dec(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_kind_2253_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2526_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2526_);
lean_dec_ref(v___x_2526_);
return _res;
}
}
v___jp_2546_:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___y_2571_; uint8_t v___y_2572_; 
v___x_2555_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_2556_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_2557_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_2558_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14));
v___x_2559_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15));
v___x_2560_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_2561_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_2553_, 4);
v___x_2562_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2562_, 0, v___y_2553_);
lean_ctor_set(v___x_2562_, 1, v___x_2560_);
lean_ctor_set(v___x_2562_, 2, v___x_2561_);
lean_inc_ref(v___x_2562_);
v___x_2563_ = l_Lean_Syntax_node1(v___y_2553_, v___x_2559_, v___x_2562_);
v___x_2564_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16));
v___x_2565_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_2566_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
v___x_2567_ = l_Lean_addMacroScope(v_a_2554_, v___x_2566_, v___y_2547_);
lean_inc(v___y_2548_);
v___x_2568_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2568_, 0, v___y_2553_);
lean_ctor_set(v___x_2568_, 1, v___x_2565_);
lean_ctor_set(v___x_2568_, 2, v___x_2567_);
lean_ctor_set(v___x_2568_, 3, v___y_2548_);
v___x_2569_ = l_Lean_Syntax_node2(v___y_2553_, v___x_2564_, v___x_2568_, v___x_2562_);
v___x_2570_ = l_Lean_Syntax_node2(v___y_2553_, v___x_2558_, v___x_2563_, v___x_2569_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_2260_, v_a_2261_);
v___y_2571_ = _res.v0;
v___y_2572_ = _res.v1;
}
if (v___y_2572_ == 0)
{
lean_object* v___y_2573_; uint8_t v___y_2574_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_2260_);
v___y_2573_ = _res.v0;
v___y_2574_ = _res.v1;
}
if (v___y_2574_ == 0)
{
lean_object* v___x_2575_; lean_object* v_quotContext_x3f_2576_; 
lean_dec(v___y_2573_);
v___x_2575_ = l_Lean_Elab_Command_instMonadEnvCommandElabM;
v_quotContext_x3f_2576_ = lean_ctor_get(v_a_2260_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2576_))
{
v___y_2500_ = v___x_2570_;
v___y_2501_ = v___y_2548_;
v___y_2502_ = v___x_2564_;
v___y_2503_ = v___y_2550_;
v___y_2504_ = v___y_2552_;
v___y_2505_ = v___x_2560_;
v___y_2506_ = v___x_2556_;
v___y_2507_ = v___y_2549_;
v___y_2508_ = v___y_2571_;
v___y_2509_ = v___x_2557_;
v___y_2510_ = v___x_2555_;
v___y_2511_ = v___x_2561_;
v___y_2512_ = v___x_2559_;
v___y_2513_ = v___y_2551_;
v___y_2514_ = v___x_2558_;
goto v___jp_2499_;
}
else
{
lean_object* v___x_10767__overap_2577_; lean_object* v___x_2578_; 
lean_inc_ref(v___x_2494_);
v___x_10767__overap_2577_ = l_Lean_getMainModule___redArg(v___x_2494_, v___x_2575_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
v___x_2578_ = lean_apply_3(v___x_10767__overap_2577_, v_a_2260_, v_a_2261_, lean_box(0));
if (lean_obj_tag(v___x_2578_) == 0)
{
lean_dec_ref_known(v___x_2578_, 1);
v___y_2500_ = v___x_2570_;
v___y_2501_ = v___y_2548_;
v___y_2502_ = v___x_2564_;
v___y_2503_ = v___y_2550_;
v___y_2504_ = v___y_2552_;
v___y_2505_ = v___x_2560_;
v___y_2506_ = v___x_2556_;
v___y_2507_ = v___y_2549_;
v___y_2508_ = v___y_2571_;
v___y_2509_ = v___x_2557_;
v___y_2510_ = v___x_2555_;
v___y_2511_ = v___x_2561_;
v___y_2512_ = v___x_2559_;
v___y_2513_ = v___y_2551_;
v___y_2514_ = v___x_2558_;
goto v___jp_2499_;
}
else
{
lean_object* v_a_2579_; uint8_t v_tag_2580_; 
lean_dec(v___y_2571_);
lean_dec(v___x_2570_);
lean_dec(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
v_a_2579_ = lean_ctor_get(v___x_2578_, 0);
lean_inc(v_a_2579_);
lean_dec_ref_known(v___x_2578_, 1);
v_tag_2580_ = 1;
struct lean_results_1 _res = {v_a_2579_, v_tag_2580_};
return _res;
}
}
}
else
{
uint8_t v_tag_2581_; 
lean_dec(v___y_2571_);
lean_dec(v___x_2570_);
lean_dec(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
v_tag_2581_ = 1;
struct lean_results_1 _res = {v___y_2573_, v_tag_2581_};
return _res;
}
}
else
{
uint8_t v_tag_2582_; 
lean_dec(v___x_2570_);
lean_dec(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
v_tag_2582_ = 1;
struct lean_results_1 _res = {v___y_2571_, v_tag_2582_};
return _res;
}
}
}
else
{
uint8_t v_tag_2631_; 
lean_dec_ref_known(v___x_2494_, 2);
lean_dec(v_cfg_2259_);
lean_dec(v_nameStx_x3f_2258_);
lean_dec(v_attrs_x3f_2257_);
lean_dec(v_doc_x3f_2256_);
lean_dec(v_delTyName_2255_);
lean_dec(v_kind_2253_);
lean_dec(v_attr_2252_);
lean_dec(v_tyName_2251_);
v_tag_2631_ = 1;
struct lean_results_1 _res = {v___y_2496_, v_tag_2631_};
return _res;
}
v___jp_2263_:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; uint8_t v_tag_2381_; 
lean_inc_ref_n(v___y_2292_, 2);
v___x_2294_ = l_Array_append___redArg(v___y_2292_, v___y_2293_);
lean_dec_ref(v___y_2293_);
lean_inc_n(v___y_2269_, 8);
lean_inc_n(v___y_2278_, 32);
v___x_2295_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2295_, 0, v___y_2278_);
lean_ctor_set(v___x_2295_, 1, v___y_2269_);
lean_ctor_set(v___x_2295_, 2, v___x_2294_);
lean_inc_n(v___y_2281_, 19);
lean_inc(v___y_2289_);
v___x_2296_ = l_Lean_Syntax_node7(v___y_2278_, v___y_2289_, v___x_2295_, v___y_2281_, v___y_2281_, v___y_2281_, v___y_2281_, v___y_2281_, v___y_2281_);
v___x_2297_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_2290_, 4);
lean_inc_ref_n(v___y_2287_, 9);
lean_inc_ref_n(v___y_2276_, 9);
v___x_2298_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2290_, v___x_2297_);
v___x_2299_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2299_, 0, v___y_2278_);
lean_ctor_set(v___x_2299_, 1, v___x_2297_);
v___x_2300_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_2301_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2290_, v___x_2300_);
v___x_2302_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_2303_ = lean_box(2);
v___x_2304_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2304_, 0, v___x_2303_);
lean_ctor_set(v___x_2304_, 1, v___y_2269_);
lean_ctor_set(v___x_2304_, 2, v___x_2302_);
v___x_2305_ = lean_mk_empty_array_with_capacity(v___y_2288_);
lean_inc(v___y_2286_);
v___x_2306_ = lean_array_push(v___x_2305_, v___y_2286_);
v___x_2307_ = lean_array_push(v___x_2306_, v___x_2304_);
lean_inc(v___x_2301_);
v___x_2308_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2303_);
lean_ctor_set(v___x_2308_, 1, v___x_2301_);
lean_ctor_set(v___x_2308_, 2, v___x_2307_);
v___x_2309_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_2310_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2290_, v___x_2309_);
v___x_2311_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
lean_inc_ref_n(v___y_2275_, 3);
v___x_2312_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2275_, v___x_2311_);
lean_inc(v___y_2274_);
lean_inc(v___x_2312_);
v___x_2313_ = l_Lean_Syntax_node2(v___y_2278_, v___x_2312_, v___y_2274_, v___y_2268_);
v___x_2314_ = l_Lean_Syntax_node1(v___y_2278_, v___y_2269_, v___x_2313_);
lean_inc(v___x_2310_);
v___x_2315_ = l_Lean_Syntax_node2(v___y_2278_, v___x_2310_, v___y_2281_, v___x_2314_);
v___x_2316_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58));
v___x_2317_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2290_, v___x_2316_);
v___x_2318_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1);
v___x_2319_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2));
lean_inc_ref(v___y_2270_);
lean_inc_ref_n(v___y_2265_, 2);
v___x_2320_ = l_Lean_Name_mkStr3(v___y_2265_, v___y_2270_, v___x_2319_);
lean_inc_n(v___y_2279_, 3);
lean_inc(v___x_2320_);
lean_inc_n(v___y_2277_, 3);
v___x_2321_ = l_Lean_addMacroScope(v___y_2277_, v___x_2320_, v___y_2279_);
lean_inc_n(v___y_2280_, 2);
v___x_2322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2320_);
lean_ctor_set(v___x_2322_, 1, v___y_2280_);
lean_inc_n(v___y_2264_, 4);
v___x_2323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
lean_ctor_set(v___x_2323_, 1, v___y_2264_);
v___x_2324_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2324_, 0, v___y_2278_);
lean_ctor_set(v___x_2324_, 1, v___x_2318_);
lean_ctor_set(v___x_2324_, 2, v___x_2321_);
lean_ctor_set(v___x_2324_, 3, v___x_2323_);
v___x_2325_ = l_Lean_Syntax_node4(v___y_2278_, v___y_2269_, v___y_2291_, v___y_2272_, v___y_2284_, v___y_2285_);
v___x_2326_ = l_Lean_Syntax_node2(v___y_2278_, v___y_2282_, v___x_2324_, v___x_2325_);
v___x_2327_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60));
v___x_2328_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61));
v___x_2329_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___x_2327_, v___x_2328_);
v___x_2330_ = l_Lean_Syntax_node2(v___y_2278_, v___x_2329_, v___y_2281_, v___y_2281_);
lean_inc(v___x_2330_);
lean_inc(v___y_2271_);
lean_inc(v___x_2317_);
v___x_2331_ = l_Lean_Syntax_node4(v___y_2278_, v___x_2317_, v___y_2271_, v___x_2326_, v___x_2330_, v___y_2281_);
v___x_2332_ = l_Lean_Syntax_node4(v___y_2278_, v___x_2298_, v___x_2299_, v___x_2308_, v___x_2315_, v___x_2331_);
lean_inc(v___y_2267_);
v___x_2333_ = l_Lean_Syntax_node2(v___y_2278_, v___y_2267_, v___x_2296_, v___x_2332_);
v___x_2334_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
v___x_2335_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2275_, v___x_2334_);
v___x_2336_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_2337_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___y_2278_);
lean_ctor_set(v___x_2337_, 1, v___x_2336_);
lean_inc_ref(v___y_2283_);
v___x_2338_ = l_Lean_Syntax_SepArray_ofElems(v___y_2283_, v___y_2266_);
lean_dec_ref(v___y_2266_);
v___x_2339_ = l_Array_append___redArg(v___y_2292_, v___x_2338_);
lean_dec_ref(v___x_2338_);
v___x_2340_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2340_, 0, v___y_2278_);
lean_ctor_set(v___x_2340_, 1, v___y_2269_);
lean_ctor_set(v___x_2340_, 2, v___x_2339_);
v___x_2341_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_2342_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___y_2278_);
lean_ctor_set(v___x_2342_, 1, v___x_2341_);
v___x_2343_ = l_Lean_Syntax_node3(v___y_2278_, v___x_2335_, v___x_2337_, v___x_2340_, v___x_2342_);
v___x_2344_ = l_Lean_Syntax_node1(v___y_2278_, v___y_2269_, v___x_2343_);
v___x_2345_ = l_Lean_Syntax_node7(v___y_2278_, v___y_2289_, v___y_2281_, v___x_2344_, v___y_2281_, v___y_2281_, v___y_2281_, v___y_2281_, v___y_2281_);
v___x_2346_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_2347_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2290_, v___x_2346_);
v___x_2348_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_2349_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2349_, 0, v___y_2278_);
lean_ctor_set(v___x_2349_, 1, v___x_2348_);
v___x_2350_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_2351_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
v___x_2352_ = l_Lean_addMacroScope(v___y_2277_, v___x_2351_, v___y_2279_);
v___x_2353_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2353_, 0, v___y_2278_);
lean_ctor_set(v___x_2353_, 1, v___x_2350_);
lean_ctor_set(v___x_2353_, 2, v___x_2352_);
lean_ctor_set(v___x_2353_, 3, v___y_2264_);
v___x_2354_ = l_Lean_Syntax_node2(v___y_2278_, v___x_2301_, v___x_2353_, v___y_2281_);
v___x_2355_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5));
v___x_2356_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_2357_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_2358_ = l_Lean_addMacroScope(v___y_2277_, v___x_2357_, v___y_2279_);
v___x_2359_ = l_Lean_Name_mkStr2(v___y_2265_, v___x_2355_);
lean_inc(v___x_2359_);
v___x_2360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2359_);
lean_ctor_set(v___x_2360_, 1, v___y_2280_);
v___x_2361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2359_);
v___x_2362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2362_, 0, v___x_2361_);
lean_ctor_set(v___x_2362_, 1, v___y_2264_);
v___x_2363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2360_);
lean_ctor_set(v___x_2363_, 1, v___x_2362_);
v___x_2364_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2364_, 0, v___y_2278_);
lean_ctor_set(v___x_2364_, 1, v___x_2356_);
lean_ctor_set(v___x_2364_, 2, v___x_2358_);
lean_ctor_set(v___x_2364_, 3, v___x_2363_);
v___x_2365_ = l_Lean_Syntax_node2(v___y_2278_, v___x_2312_, v___y_2274_, v___x_2364_);
v___x_2366_ = l_Lean_Syntax_node1(v___y_2278_, v___y_2269_, v___x_2365_);
v___x_2367_ = l_Lean_Syntax_node2(v___y_2278_, v___x_2310_, v___y_2281_, v___x_2366_);
v___x_2368_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_2369_ = l_Lean_Name_mkStr4(v___y_2276_, v___y_2287_, v___y_2275_, v___x_2368_);
v___x_2370_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_2371_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2371_, 0, v___y_2278_);
lean_ctor_set(v___x_2371_, 1, v___x_2370_);
v___x_2372_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_2373_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_2374_ = l_Lean_addMacroScope(v___y_2277_, v___x_2373_, v___y_2279_);
v___x_2375_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2375_, 0, v___y_2278_);
lean_ctor_set(v___x_2375_, 1, v___x_2372_);
lean_ctor_set(v___x_2375_, 2, v___x_2374_);
lean_ctor_set(v___x_2375_, 3, v___y_2264_);
v___x_2376_ = l_Lean_Syntax_node3(v___y_2278_, v___x_2369_, v___y_2286_, v___x_2371_, v___x_2375_);
v___x_2377_ = l_Lean_Syntax_node4(v___y_2278_, v___x_2317_, v___y_2271_, v___x_2376_, v___x_2330_, v___y_2281_);
v___x_2378_ = l_Lean_Syntax_node5(v___y_2278_, v___x_2347_, v___x_2349_, v___x_2354_, v___x_2367_, v___x_2377_, v___y_2281_);
v___x_2379_ = l_Lean_Syntax_node2(v___y_2278_, v___y_2267_, v___x_2345_, v___x_2378_);
v___x_2380_ = l_Lean_Syntax_node3(v___y_2278_, v___y_2269_, v___y_2273_, v___x_2333_, v___x_2379_);
v_tag_2381_ = 0;
struct lean_results_1 _res = {v___x_2380_, v_tag_2381_};
return _res;
}
v___jp_2382_:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2399_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0));
v___x_2400_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
lean_inc_ref(v___y_2397_);
lean_inc_n(v___y_2388_, 4);
lean_inc_n(v___y_2395_, 20);
v___x_2401_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2401_, 0, v___y_2395_);
lean_ctor_set(v___x_2401_, 1, v___y_2388_);
lean_ctor_set(v___x_2401_, 2, v___y_2397_);
v___x_2402_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_2403_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2403_, 0, v___y_2395_);
lean_ctor_set(v___x_2403_, 1, v___x_2402_);
v___x_2404_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_2405_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2405_, 0, v___y_2395_);
lean_ctor_set(v___x_2405_, 1, v___x_2404_);
v___x_2406_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_2407_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
lean_inc_n(v___y_2396_, 3);
lean_inc_n(v_a_2398_, 3);
v___x_2408_ = l_Lean_addMacroScope(v_a_2398_, v___x_2407_, v___y_2396_);
v___x_2409_ = lean_box(0);
v___x_2410_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3));
lean_inc_n(v___y_2383_, 3);
v___x_2411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2410_);
lean_ctor_set(v___x_2411_, 1, v___y_2383_);
v___x_2412_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2412_, 0, v___y_2395_);
lean_ctor_set(v___x_2412_, 1, v___x_2406_);
lean_ctor_set(v___x_2412_, 2, v___x_2408_);
lean_ctor_set(v___x_2412_, 3, v___x_2411_);
v___x_2413_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_2393_, 3);
lean_inc_ref_n(v___y_2390_, 7);
lean_inc_ref_n(v___y_2394_, 10);
v___x_2414_ = l_Lean_Name_mkStr4(v___y_2394_, v___y_2390_, v___y_2393_, v___x_2413_);
v___x_2415_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_2416_ = l_Lean_Name_mkStr4(v___y_2394_, v___y_2390_, v___y_2393_, v___x_2415_);
v___x_2417_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_2418_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2418_, 0, v___y_2395_);
lean_ctor_set(v___x_2418_, 1, v___x_2417_);
v___x_2419_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_2420_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_2421_ = lean_box(0);
v___x_2422_ = l_Lean_addMacroScope(v_a_2398_, v___x_2421_, v___y_2396_);
v___x_2423_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1));
v___x_2424_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_2425_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_2426_ = l_Lean_Name_mkStr3(v___y_2394_, v___y_2390_, v___x_2425_);
v___x_2427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2426_);
v___x_2428_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_2429_ = l_Lean_Name_mkStr3(v___y_2394_, v___x_2428_, v___x_2425_);
v___x_2430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
v___x_2431_ = l_Lean_Name_mkStr2(v___y_2394_, v___x_2428_);
v___x_2432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
v___x_2433_ = l_Lean_Name_mkStr2(v___y_2394_, v___y_2390_);
v___x_2434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
v___x_2435_ = l_Lean_Name_mkStr1(v___y_2394_);
v___x_2436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2436_, 0, v___x_2435_);
v___x_2437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2436_);
lean_ctor_set(v___x_2437_, 1, v___y_2383_);
v___x_2438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2438_, 0, v___x_2434_);
lean_ctor_set(v___x_2438_, 1, v___x_2437_);
v___x_2439_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2432_);
lean_ctor_set(v___x_2439_, 1, v___x_2438_);
v___x_2440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2430_);
lean_ctor_set(v___x_2440_, 1, v___x_2439_);
v___x_2441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2441_, 0, v___x_2427_);
lean_ctor_set(v___x_2441_, 1, v___x_2440_);
v___x_2442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2424_);
lean_ctor_set(v___x_2442_, 1, v___x_2441_);
v___x_2443_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2443_, 0, v___y_2395_);
lean_ctor_set(v___x_2443_, 1, v___x_2420_);
lean_ctor_set(v___x_2443_, 2, v___x_2422_);
lean_ctor_set(v___x_2443_, 3, v___x_2442_);
v___x_2444_ = l_Lean_Syntax_node1(v___y_2395_, v___x_2419_, v___x_2443_);
v___x_2445_ = l_Lean_Syntax_node2(v___y_2395_, v___x_2416_, v___x_2418_, v___x_2444_);
v___x_2446_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_2447_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_2448_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2448_, 0, v___y_2395_);
lean_ctor_set(v___x_2448_, 1, v___x_2447_);
v___x_2449_ = l_Lean_Syntax_node1(v___y_2395_, v___x_2446_, v___x_2448_);
v___x_2450_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_2451_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2451_, 0, v___y_2395_);
lean_ctor_set(v___x_2451_, 1, v___x_2450_);
lean_inc(v___y_2392_);
v___x_2452_ = l_Lean_Syntax_node1(v___y_2395_, v___y_2388_, v___y_2392_);
lean_inc(v___x_2449_);
v___x_2453_ = l_Lean_Syntax_node3(v___y_2395_, v___y_2388_, v___x_2449_, v___x_2451_, v___x_2452_);
v___x_2454_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_2455_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2455_, 0, v___y_2395_);
lean_ctor_set(v___x_2455_, 1, v___x_2454_);
v___x_2456_ = l_Lean_Syntax_node3(v___y_2395_, v___x_2414_, v___x_2445_, v___x_2453_, v___x_2455_);
v___x_2457_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_2458_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___y_2395_);
lean_ctor_set(v___x_2458_, 1, v___x_2457_);
v___x_2459_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_2460_ = l_Lean_Name_mkStr4(v___y_2394_, v___y_2390_, v___y_2393_, v___x_2459_);
v___x_2461_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5);
v___x_2462_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6));
v___x_2463_ = l_Lean_addMacroScope(v_a_2398_, v___x_2462_, v___y_2396_);
v___x_2464_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8));
v___x_2465_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9));
v___x_2466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2465_);
lean_ctor_set(v___x_2466_, 1, v___y_2383_);
v___x_2467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2464_);
lean_ctor_set(v___x_2467_, 1, v___x_2466_);
v___x_2468_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2468_, 0, v___y_2395_);
lean_ctor_set(v___x_2468_, 1, v___x_2461_);
lean_ctor_set(v___x_2468_, 2, v___x_2463_);
lean_ctor_set(v___x_2468_, 3, v___x_2467_);
lean_inc(v___y_2384_);
v___x_2469_ = l_Lean_Syntax_node1(v___y_2395_, v___y_2388_, v___y_2384_);
lean_inc(v___x_2460_);
v___x_2470_ = l_Lean_Syntax_node2(v___y_2395_, v___x_2460_, v___x_2468_, v___x_2469_);
lean_inc_ref(v___x_2458_);
lean_inc_ref(v___x_2405_);
lean_inc(v___y_2387_);
lean_inc_ref(v___x_2401_);
v___x_2471_ = l_Lean_Syntax_node8(v___y_2395_, v___x_2400_, v___x_2401_, v___x_2403_, v___y_2387_, v___x_2405_, v___x_2412_, v___x_2456_, v___x_2458_, v___x_2470_);
v___x_2472_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_2473_ = l_Lean_Name_mkStr4(v___y_2394_, v___y_2390_, v___x_2425_, v___x_2472_);
v___x_2474_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_2475_ = l_Lean_Name_mkStr4(v___y_2394_, v___y_2390_, v___x_2425_, v___x_2474_);
if (lean_obj_tag(v_doc_x3f_2256_) == 1)
{
lean_object* v_val_2476_; lean_object* v___x_2477_; 
v_val_2476_ = lean_ctor_get(v_doc_x3f_2256_, 0);
lean_inc(v_val_2476_);
lean_dec_ref_known(v_doc_x3f_2256_, 1);
v___x_2477_ = l_Array_mkArray1___redArg(v_val_2476_);
v___y_2264_ = v___y_2383_;
v___y_2265_ = v___x_2399_;
v___y_2266_ = v___y_2385_;
v___y_2267_ = v___x_2473_;
v___y_2268_ = v___y_2389_;
v___y_2269_ = v___y_2388_;
v___y_2270_ = v___x_2423_;
v___y_2271_ = v___x_2458_;
v___y_2272_ = v___y_2392_;
v___y_2273_ = v___x_2471_;
v___y_2274_ = v___x_2405_;
v___y_2275_ = v___y_2393_;
v___y_2276_ = v___y_2394_;
v___y_2277_ = v_a_2398_;
v___y_2278_ = v___y_2395_;
v___y_2279_ = v___y_2396_;
v___y_2280_ = v___x_2409_;
v___y_2281_ = v___x_2401_;
v___y_2282_ = v___x_2460_;
v___y_2283_ = v___x_2450_;
v___y_2284_ = v___y_2384_;
v___y_2285_ = v___y_2386_;
v___y_2286_ = v___y_2387_;
v___y_2287_ = v___y_2390_;
v___y_2288_ = v___y_2391_;
v___y_2289_ = v___x_2475_;
v___y_2290_ = v___x_2425_;
v___y_2291_ = v___x_2449_;
v___y_2292_ = v___y_2397_;
v___y_2293_ = v___x_2477_;
goto v___jp_2263_;
}
else
{
lean_object* v___x_2478_; 
lean_dec(v_doc_x3f_2256_);
v___x_2478_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_2264_ = v___y_2383_;
v___y_2265_ = v___x_2399_;
v___y_2266_ = v___y_2385_;
v___y_2267_ = v___x_2473_;
v___y_2268_ = v___y_2389_;
v___y_2269_ = v___y_2388_;
v___y_2270_ = v___x_2423_;
v___y_2271_ = v___x_2458_;
v___y_2272_ = v___y_2392_;
v___y_2273_ = v___x_2471_;
v___y_2274_ = v___x_2405_;
v___y_2275_ = v___y_2393_;
v___y_2276_ = v___y_2394_;
v___y_2277_ = v_a_2398_;
v___y_2278_ = v___y_2395_;
v___y_2279_ = v___y_2396_;
v___y_2280_ = v___x_2409_;
v___y_2281_ = v___x_2401_;
v___y_2282_ = v___x_2460_;
v___y_2283_ = v___x_2450_;
v___y_2284_ = v___y_2384_;
v___y_2285_ = v___y_2386_;
v___y_2286_ = v___y_2387_;
v___y_2287_ = v___y_2390_;
v___y_2288_ = v___y_2391_;
v___y_2289_ = v___x_2475_;
v___y_2290_ = v___x_2425_;
v___y_2291_ = v___x_2449_;
v___y_2292_ = v___y_2397_;
v___y_2293_ = v___x_2478_;
goto v___jp_2263_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___boxed(lean_object* v_tyName_2632_, lean_object* v_attr_2633_, lean_object* v_kind_2634_, lean_object* v_inst_2635_, lean_object* v_delTyName_2636_, lean_object* v_doc_x3f_2637_, lean_object* v_attrs_x3f_2638_, lean_object* v_nameStx_x3f_2639_, lean_object* v_cfg_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_res_2644_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef(v_tyName_2632_, v_attr_2633_, v_kind_2634_, v_inst_2635_, v_delTyName_2636_, v_doc_x3f_2637_, v_attrs_x3f_2638_, v_nameStx_x3f_2639_, v_cfg_2640_, v_a_2641_, v_a_2642_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec_ref(v_inst_2635_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7(lean_object* v_x_2652_, lean_object* v_x_2653_){
_start:
{
if (!lean_is_scalar(v_x_2653_))
{
lean_object* v_head_2654_; lean_object* v_tail_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2677_; 
v_head_2654_ = lean_ctor_get(v_x_2653_, 0);
v_tail_2655_ = lean_ctor_get(v_x_2653_, 1);
v_isSharedCheck_2677_ = !lean_is_exclusive(v_x_2653_);
if (v_isSharedCheck_2677_ == 0)
{
v___x_2657_ = v_x_2653_;
v_isShared_2658_ = v_isSharedCheck_2677_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_tail_2655_);
lean_inc(v_head_2654_);
lean_dec(v_x_2653_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2677_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v_before_2659_; lean_object* v___x_2661_; uint8_t v_isShared_2662_; uint8_t v_isSharedCheck_2675_; 
v_before_2659_ = lean_ctor_get(v_head_2654_, 0);
v_isSharedCheck_2675_ = !lean_is_exclusive(v_head_2654_);
if (v_isSharedCheck_2675_ == 0)
{
lean_object* v_unused_2676_; 
v_unused_2676_ = lean_ctor_get(v_head_2654_, 1);
lean_dec(v_unused_2676_);
v___x_2661_ = v_head_2654_;
v_isShared_2662_ = v_isSharedCheck_2675_;
goto v_resetjp_2660_;
}
else
{
lean_inc(v_before_2659_);
lean_dec(v_head_2654_);
v___x_2661_ = lean_box(0);
v_isShared_2662_ = v_isSharedCheck_2675_;
goto v_resetjp_2660_;
}
v_resetjp_2660_:
{
lean_object* v___x_2663_; lean_object* v___x_2665_; 
v___x_2663_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__0));
if (v_isShared_2662_ == 0)
{
lean_ctor_set_tag(v___x_2661_, 8);
lean_ctor_set(v___x_2661_, 1, v___x_2663_);
lean_ctor_set(v___x_2661_, 0, v_x_2652_);
v___x_2665_ = v___x_2661_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v_x_2652_);
lean_ctor_set(v_reuseFailAlloc_2674_, 1, v___x_2663_);
v___x_2665_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
lean_object* v___x_2666_; lean_object* v___x_2668_; 
v___x_2666_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__3));
if (v_isShared_2658_ == 0)
{
lean_ctor_set_tag(v___x_2657_, 8);
lean_ctor_set(v___x_2657_, 1, v___x_2666_);
lean_ctor_set(v___x_2657_, 0, v___x_2665_);
v___x_2668_ = v___x_2657_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2665_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v___x_2666_);
v___x_2668_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2669_ = l_Lean_MessageData_ofSyntax(v_before_2659_);
v___x_2670_ = l_Lean_indentD(v___x_2669_);
v___x_2671_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2671_, 0, v___x_2668_);
lean_ctor_set(v___x_2671_, 1, v___x_2670_);
v_x_2652_ = v___x_2671_;
v_x_2653_ = v_tail_2655_;
goto _start;
}
}
}
}
}
else
{
return v_x_2652_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__6(lean_object* v_opts_2678_, lean_object* v_opt_2679_){
_start:
{
lean_object* v_name_2680_; lean_object* v_defValue_2681_; lean_object* v_map_2682_; lean_object* v___x_2683_; 
v_name_2680_ = lean_ctor_get(v_opt_2679_, 0);
v_defValue_2681_ = lean_ctor_get(v_opt_2679_, 1);
v_map_2682_ = lean_ctor_get(v_opts_2678_, 0);
v___x_2683_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2682_, v_name_2680_);
if (!lean_is_scalar(v___x_2683_))
{
lean_object* v_val_2685_; 
v_val_2685_ = lean_ctor_get(v___x_2683_, 0);
lean_inc(v_val_2685_);
lean_dec_ref_known(v___x_2683_, 1);
if (lean_obj_tag(v_val_2685_) == 1)
{
uint8_t v_v_2686_; 
v_v_2686_ = lean_ctor_get_uint8(v_val_2685_, 0);
lean_dec_ref_known(v_val_2685_, 0);
return v_v_2686_;
}
else
{
uint8_t v___x_2687_; 
lean_dec(v_val_2685_);
v___x_2687_ = lean_unbox(v_defValue_2681_);
return v___x_2687_;
}
}
else
{
uint8_t v___x_2684_; 
v___x_2684_ = lean_unbox(v_defValue_2681_);
return v___x_2684_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_opts_2688_, lean_object* v_opt_2689_){
_start:
{
uint8_t v_res_2690_; lean_object* v_r_2691_; 
v_res_2690_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__6(v_opts_2688_, v_opt_2689_);
lean_dec_ref(v_opt_2689_);
lean_dec_ref(v_opts_2688_);
v_r_2691_ = lean_box(v_res_2690_);
return v_r_2691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg(lean_object* v_msgData_2697_, lean_object* v_macroStack_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v_scopes_2703_; lean_object* v___x_2704_; lean_object* v_opts_2705_; lean_object* v___x_2706_; uint8_t v___x_2707_; 
v___x_2701_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2702_ = lean_st_ref_get(v___y_2699_);
v_scopes_2703_ = lean_ctor_get(v___x_2702_, 2);
lean_inc(v_scopes_2703_);
lean_dec(v___x_2702_);
v___x_2704_ = l_List_head_x21___redArg(v___x_2701_, v_scopes_2703_);
lean_dec(v_scopes_2703_);
v_opts_2705_ = lean_ctor_get(v___x_2704_, 1);
lean_inc_ref(v_opts_2705_);
lean_dec(v___x_2704_);
v___x_2706_ = l_Lean_Elab_pp_macroStack;
v___x_2707_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__6(v_opts_2705_, v___x_2706_);
lean_dec_ref(v_opts_2705_);
if (v___x_2707_ == 0)
{
uint8_t v_tag_2708_; 
lean_dec(v_macroStack_2698_);
v_tag_2708_ = 0;
struct lean_results_1 _res = {v_msgData_2697_, v_tag_2708_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_2698_))
{
lean_object* v_head_2710_; lean_object* v_after_2711_; lean_object* v___x_2713_; uint8_t v_isShared_2714_; uint8_t v_isSharedCheck_2726_; 
v_head_2710_ = lean_ctor_get(v_macroStack_2698_, 0);
lean_inc(v_head_2710_);
v_after_2711_ = lean_ctor_get(v_head_2710_, 1);
v_isSharedCheck_2726_ = !lean_is_exclusive(v_head_2710_);
if (v_isSharedCheck_2726_ == 0)
{
lean_object* v_unused_2727_; 
v_unused_2727_ = lean_ctor_get(v_head_2710_, 0);
lean_dec(v_unused_2727_);
v___x_2713_ = v_head_2710_;
v_isShared_2714_ = v_isSharedCheck_2726_;
goto v_resetjp_2712_;
}
else
{
lean_inc(v_after_2711_);
lean_dec(v_head_2710_);
v___x_2713_ = lean_box(0);
v_isShared_2714_ = v_isSharedCheck_2726_;
goto v_resetjp_2712_;
}
v_resetjp_2712_:
{
lean_object* v___x_2715_; lean_object* v___x_2717_; 
v___x_2715_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7___closed__0));
if (v_isShared_2714_ == 0)
{
lean_ctor_set_tag(v___x_2713_, 8);
lean_ctor_set(v___x_2713_, 1, v___x_2715_);
lean_ctor_set(v___x_2713_, 0, v_msgData_2697_);
v___x_2717_ = v___x_2713_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_msgData_2697_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v___x_2715_);
v___x_2717_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v_msgData_2722_; lean_object* v___x_2723_; uint8_t v_tag_2724_; 
v___x_2718_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_2719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2717_);
lean_ctor_set(v___x_2719_, 1, v___x_2718_);
v___x_2720_ = l_Lean_MessageData_ofSyntax(v_after_2711_);
v___x_2721_ = l_Lean_indentD(v___x_2720_);
v_msgData_2722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_2722_, 0, v___x_2719_);
lean_ctor_set(v_msgData_2722_, 1, v___x_2721_);
v___x_2723_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2_spec__7(v_msgData_2722_, v_macroStack_2698_);
v_tag_2724_ = 0;
struct lean_results_1 _res = {v___x_2723_, v_tag_2724_};
return _res;
}
}
}
else
{
uint8_t v_tag_2709_; 
v_tag_2709_ = 0;
struct lean_results_1 _res = {v_msgData_2697_, v_tag_2709_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msgData_2728_, lean_object* v_macroStack_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_){
_start:
{
lean_object* v_res_2732_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg(v_msgData_2728_, v_macroStack_2729_, v___y_2730_);
v_res_2732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2732_, 0, _res.v0);
}
lean_dec(v___y_2730_);
return v_res_2732_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2733_; 
v___x_2733_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2733_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2734_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_2735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
return v___x_2735_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2736_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_2737_ = lean_unsigned_to_nat(0u);
v___x_2738_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2738_, 0, v___x_2737_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
lean_ctor_set(v___x_2738_, 2, v___x_2737_);
lean_ctor_set(v___x_2738_, 3, v___x_2737_);
lean_ctor_set(v___x_2738_, 4, v___x_2736_);
lean_ctor_set(v___x_2738_, 5, v___x_2736_);
lean_ctor_set(v___x_2738_, 6, v___x_2736_);
lean_ctor_set(v___x_2738_, 7, v___x_2736_);
lean_ctor_set(v___x_2738_, 8, v___x_2736_);
lean_ctor_set(v___x_2738_, 9, v___x_2736_);
lean_ctor_set(v___x_2738_, 10, v___x_2736_);
return v___x_2738_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2739_ = lean_unsigned_to_nat(32u);
v___x_2740_ = lean_mk_empty_array_with_capacity(v___x_2739_);
v___x_2741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
return v___x_2741_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__4(void){
_start:
{
size_t v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2742_ = ((size_t)5ULL);
v___x_2743_ = lean_unsigned_to_nat(0u);
v___x_2744_ = lean_unsigned_to_nat(32u);
v___x_2745_ = lean_mk_empty_array_with_capacity(v___x_2744_);
v___x_2746_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_2747_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
lean_ctor_set(v___x_2747_, 1, v___x_2745_);
lean_ctor_set(v___x_2747_, 2, v___x_2743_);
lean_ctor_set(v___x_2747_, 3, v___x_2743_);
lean_ctor_set_usize(v___x_2747_, 4, v___x_2742_);
return v___x_2747_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2748_ = lean_box(1);
v___x_2749_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__4);
v___x_2750_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_2751_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2750_);
lean_ctor_set(v___x_2751_, 1, v___x_2749_);
lean_ctor_set(v___x_2751_, 2, v___x_2748_);
return v___x_2751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg(lean_object* v_msgData_2752_, lean_object* v___y_2753_){
_start:
{
lean_object* v___x_2755_; lean_object* v_env_2756_; uint8_t v___x_2757_; lean_object* v_env_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v_scopes_2761_; lean_object* v___x_2762_; lean_object* v_opts_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; uint8_t v_tag_2768_; 
v___x_2755_ = lean_st_ref_get(v___y_2753_);
v_env_2756_ = lean_ctor_get(v___x_2755_, 0);
lean_inc_ref(v_env_2756_);
lean_dec(v___x_2755_);
v___x_2757_ = 0;
v_env_2758_ = l_Lean_Environment_setRecordingDeps(v_env_2756_, v___x_2757_);
v___x_2759_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2760_ = lean_st_ref_get(v___y_2753_);
v_scopes_2761_ = lean_ctor_get(v___x_2760_, 2);
lean_inc(v_scopes_2761_);
lean_dec(v___x_2760_);
v___x_2762_ = l_List_head_x21___redArg(v___x_2759_, v_scopes_2761_);
lean_dec(v_scopes_2761_);
v_opts_2763_ = lean_ctor_get(v___x_2762_, 1);
lean_inc_ref(v_opts_2763_);
lean_dec(v___x_2762_);
v___x_2764_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__2);
v___x_2765_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___closed__5);
v___x_2766_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2766_, 0, v_env_2758_);
lean_ctor_set(v___x_2766_, 1, v___x_2764_);
lean_ctor_set(v___x_2766_, 2, v___x_2765_);
lean_ctor_set(v___x_2766_, 3, v_opts_2763_);
v___x_2767_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
lean_ctor_set(v___x_2767_, 1, v_msgData_2752_);
v_tag_2768_ = 0;
struct lean_results_1 _res = {v___x_2767_, v_tag_2768_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_){
_start:
{
lean_object* v_res_2772_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg(v_msgData_2769_, v___y_2770_);
v_res_2772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2772_, 0, _res.v0);
}
lean_dec(v___y_2770_);
return v_res_2772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg(lean_object* v_msg_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_){
_start:
{
lean_object* v___y_2777_; uint8_t v___y_2778_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2774_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
if (v___y_2778_ == 0)
{
lean_object* v_macroStack_2779_; lean_object* v___x_2780_; lean_object* v___y_2781_; uint8_t v___y_2782_; lean_object* v___y_2783_; uint8_t v___y_2784_; lean_object* v___x_2785_; uint8_t v_tag_2786_; 
v_macroStack_2779_ = lean_ctor_get(v___y_2774_, 4);
v___x_2780_ = l_Lean_Elab_getBetterRef(v___y_2777_, v_macroStack_2779_);
lean_dec(v___y_2777_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg(v_msg_2773_, v___y_2775_);
v___y_2781_ = _res.v0;
v___y_2782_ = _res.v1;
}
lean_inc(v_macroStack_2779_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg(v___y_2781_, v_macroStack_2779_, v___y_2775_);
v___y_2783_ = _res.v0;
v___y_2784_ = _res.v1;
}
v___x_2785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2780_);
lean_ctor_set(v___x_2785_, 1, v___y_2783_);
v_tag_2786_ = 1;
struct lean_results_1 _res = {v___x_2785_, v_tag_2786_};
return _res;
}
else
{
uint8_t v_tag_2787_; 
lean_dec_ref(v_msg_2773_);
v_tag_2787_ = 1;
struct lean_results_1 _res = {v___y_2777_, v_tag_2787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg___boxed(lean_object* v_msg_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v_res_2792_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg(v_msg_2788_, v___y_2789_, v___y_2790_);
v_res_2792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2792_, 0, _res.v0);
}
lean_dec(v___y_2790_);
lean_dec_ref(v___y_2789_);
return v_res_2792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(lean_object* v_ref_2793_, lean_object* v_msg_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_){
_start:
{
lean_object* v___y_2798_; uint8_t v___y_2799_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2795_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
lean_object* v_fileName_2800_; lean_object* v_fileMap_2801_; lean_object* v_currRecDepth_2802_; lean_object* v_cmdPos_2803_; lean_object* v_macroStack_2804_; lean_object* v_quotContext_x3f_2805_; lean_object* v_currMacroScope_2806_; lean_object* v_snap_x3f_2807_; lean_object* v_cancelTk_x3f_2808_; uint8_t v_suppressElabErrors_2809_; uint8_t v_checkDeprecated_2810_; lean_object* v_ref_2811_; lean_object* v___x_2812_; lean_object* v___y_2813_; uint8_t v___y_2814_; 
v_fileName_2800_ = lean_ctor_get(v___y_2795_, 0);
v_fileMap_2801_ = lean_ctor_get(v___y_2795_, 1);
v_currRecDepth_2802_ = lean_ctor_get(v___y_2795_, 2);
v_cmdPos_2803_ = lean_ctor_get(v___y_2795_, 3);
v_macroStack_2804_ = lean_ctor_get(v___y_2795_, 4);
v_quotContext_x3f_2805_ = lean_ctor_get(v___y_2795_, 5);
v_currMacroScope_2806_ = lean_ctor_get(v___y_2795_, 6);
v_snap_x3f_2807_ = lean_ctor_get(v___y_2795_, 8);
v_cancelTk_x3f_2808_ = lean_ctor_get(v___y_2795_, 9);
v_suppressElabErrors_2809_ = lean_ctor_get_uint8(v___y_2795_, sizeof(void*)*10);
v_checkDeprecated_2810_ = lean_ctor_get_uint8(v___y_2795_, sizeof(void*)*10 + 1);
v_ref_2811_ = l_Lean_replaceRef(v_ref_2793_, v___y_2798_);
lean_dec(v___y_2798_);
lean_inc(v_cancelTk_x3f_2808_);
lean_inc(v_snap_x3f_2807_);
lean_inc(v_currMacroScope_2806_);
lean_inc(v_quotContext_x3f_2805_);
lean_inc(v_macroStack_2804_);
lean_inc(v_cmdPos_2803_);
lean_inc(v_currRecDepth_2802_);
lean_inc_ref(v_fileMap_2801_);
lean_inc_ref(v_fileName_2800_);
v___x_2812_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_2812_, 0, v_fileName_2800_);
lean_ctor_set(v___x_2812_, 1, v_fileMap_2801_);
lean_ctor_set(v___x_2812_, 2, v_currRecDepth_2802_);
lean_ctor_set(v___x_2812_, 3, v_cmdPos_2803_);
lean_ctor_set(v___x_2812_, 4, v_macroStack_2804_);
lean_ctor_set(v___x_2812_, 5, v_quotContext_x3f_2805_);
lean_ctor_set(v___x_2812_, 6, v_currMacroScope_2806_);
lean_ctor_set(v___x_2812_, 7, v_ref_2811_);
lean_ctor_set(v___x_2812_, 8, v_snap_x3f_2807_);
lean_ctor_set(v___x_2812_, 9, v_cancelTk_x3f_2808_);
lean_ctor_set_uint8(v___x_2812_, sizeof(void*)*10, v_suppressElabErrors_2809_);
lean_ctor_set_uint8(v___x_2812_, sizeof(void*)*10 + 1, v_checkDeprecated_2810_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg(v_msg_2794_, v___x_2812_, v___y_2796_);
v___y_2813_ = _res.v0;
v___y_2814_ = _res.v1;
}
lean_dec_ref_known(v___x_2812_, 10);
struct lean_results_1 _res = {v___y_2813_, v___y_2814_};
return _res;
}
else
{
uint8_t v_tag_2815_; 
lean_dec_ref(v_msg_2794_);
v_tag_2815_ = 1;
struct lean_results_1 _res = {v___y_2798_, v_tag_2815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg___boxed(lean_object* v_ref_2816_, lean_object* v_msg_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_){
_start:
{
lean_object* v_res_2821_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_ref_2816_, v_msg_2817_, v___y_2818_, v___y_2819_);
v_res_2821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2821_, 0, _res.v0);
}
lean_dec(v___y_2819_);
lean_dec_ref(v___y_2818_);
lean_dec(v_ref_2816_);
return v_res_2821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(lean_object* v_val_2822_, uint8_t v_canonical_2823_, lean_object* v___y_2824_){
_start:
{
lean_object* v___y_2826_; uint8_t v___y_2827_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2824_);
v___y_2826_ = _res.v0;
v___y_2827_ = _res.v1;
}
if (v___y_2827_ == 0)
{
lean_object* v___x_2828_; uint8_t v_tag_2829_; 
v___x_2828_ = l_Lean_mkIdentFrom(v___y_2826_, v_val_2822_, v_canonical_2823_);
lean_dec(v___y_2826_);
v_tag_2829_ = 0;
struct lean_results_1 _res = {v___x_2828_, v_tag_2829_};
return _res;
}
else
{
uint8_t v_tag_2830_; 
lean_dec(v_val_2822_);
v_tag_2830_ = 1;
struct lean_results_1 _res = {v___y_2826_, v_tag_2830_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg___boxed(lean_object* v_val_2831_, lean_object* v_canonical_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_){
_start:
{
uint8_t v_canonical_boxed_2835_; lean_object* v_res_2836_; 
v_canonical_boxed_2835_ = lean_unbox(v_canonical_2832_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_val_2831_, v_canonical_boxed_2835_, v___y_2833_);
v_res_2836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2836_, 0, _res.v0);
}
lean_dec_ref(v___y_2833_);
return v_res_2836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(lean_object* v___y_2837_){
_start:
{
lean_object* v___x_2839_; lean_object* v_env_2840_; lean_object* v___x_2841_; lean_object* v_mainModule_2842_; uint8_t v_tag_2843_; 
v___x_2839_ = lean_st_ref_get(v___y_2837_);
v_env_2840_ = lean_ctor_get(v___x_2839_, 0);
lean_inc_ref(v_env_2840_);
lean_dec(v___x_2839_);
v___x_2841_ = l_Lean_Environment_header(v_env_2840_);
lean_dec_ref(v_env_2840_);
v_mainModule_2842_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_mainModule_2842_);
lean_dec_ref(v___x_2841_);
v_tag_2843_ = 0;
struct lean_results_1 _res = {v_mainModule_2842_, v_tag_2843_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg___boxed(lean_object* v___y_2844_, lean_object* v___y_2845_){
_start:
{
lean_object* v_res_2846_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v___y_2844_);
v_res_2846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2846_, 0, _res.v0);
}
lean_dec(v___y_2844_);
return v_res_2846_;
}
}
static lean_object* _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6(void){
_start:
{
lean_object* v___x_2860_; lean_object* v___x_2861_; 
v___x_2860_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__5));
v___x_2861_ = l_Lean_stringToMessageData(v___x_2860_);
return v___x_2861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2(lean_object* v_tyName_2883_, lean_object* v_id_2884_, lean_object* v_ty_2885_, lean_object* v_config_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_){
_start:
{
lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___x_2960_; lean_object* v_whereInfo_2962_; lean_object* v_fs_2963_; lean_object* v_wds_x3f_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___x_2985_; uint8_t v___x_2986_; 
v___x_2960_ = l_Lake_LeanLibConfig_instConfigInfo;
v___x_2985_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4));
lean_inc(v_config_2886_);
v___x_2986_ = l_Lean_Syntax_isOfKind(v_config_2886_, v___x_2985_);
if (v___x_2986_ == 0)
{
lean_object* v___x_2987_; lean_object* v___y_2988_; uint8_t v___y_2989_; 
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_2987_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_2987_, v_a_2887_, v_a_2888_);
v___y_2988_ = _res.v0;
v___y_2989_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_2988_, v___y_2989_};
return _res;
}
else
{
lean_object* v___x_2990_; lean_object* v___x_2991_; uint8_t v___x_2992_; 
v___x_2990_ = lean_unsigned_to_nat(0u);
v___x_2991_ = l_Lean_Syntax_getArg(v_config_2886_, v___x_2990_);
lean_inc(v___x_2991_);
v___x_2992_ = l_Lean_Syntax_matchesNull(v___x_2991_, v___x_2990_);
if (v___x_2992_ == 0)
{
lean_object* v___x_2993_; uint8_t v___x_2994_; 
v___x_2993_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2991_);
v___x_2994_ = l_Lean_Syntax_matchesNull(v___x_2991_, v___x_2993_);
if (v___x_2994_ == 0)
{
lean_object* v___x_2995_; lean_object* v___y_2996_; uint8_t v___y_2997_; 
lean_dec(v___x_2991_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_2995_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_2995_, v_a_2887_, v_a_2888_);
v___y_2996_ = _res.v0;
v___y_2997_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_2996_, v___y_2997_};
return _res;
}
else
{
lean_object* v___x_2998_; lean_object* v___x_2999_; uint8_t v___x_3000_; 
v___x_2998_ = l_Lean_Syntax_getArg(v___x_2991_, v___x_2990_);
lean_dec(v___x_2991_);
v___x_2999_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8));
lean_inc(v___x_2998_);
v___x_3000_ = l_Lean_Syntax_isOfKind(v___x_2998_, v___x_2999_);
if (v___x_3000_ == 0)
{
lean_object* v___x_3001_; uint8_t v___x_3002_; 
v___x_3001_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10));
lean_inc(v___x_2998_);
v___x_3002_ = l_Lean_Syntax_isOfKind(v___x_2998_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; lean_object* v___y_3004_; uint8_t v___y_3005_; 
lean_dec(v___x_2998_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3003_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3003_, v_a_2887_, v_a_2888_);
v___y_3004_ = _res.v0;
v___y_3005_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3004_, v___y_3005_};
return _res;
}
else
{
lean_object* v___x_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v___x_3006_ = l_Lean_Syntax_getArg(v___x_2998_, v___x_2990_);
v___x_3007_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12));
lean_inc(v___x_3006_);
v___x_3008_ = l_Lean_Syntax_isOfKind(v___x_3006_, v___x_3007_);
if (v___x_3008_ == 0)
{
lean_object* v___x_3009_; lean_object* v___y_3010_; uint8_t v___y_3011_; 
lean_dec(v___x_3006_);
lean_dec(v___x_2998_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3009_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3009_, v_a_2887_, v_a_2888_);
v___y_3010_ = _res.v0;
v___y_3011_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3010_, v___y_3011_};
return _res;
}
else
{
lean_object* v___x_3012_; lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3012_ = l_Lean_Syntax_getArg(v___x_3006_, v___x_2993_);
v___x_3013_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_3012_);
v___x_3014_ = l_Lean_Syntax_isOfKind(v___x_3012_, v___x_3013_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; lean_object* v___y_3016_; uint8_t v___y_3017_; 
lean_dec(v___x_3012_);
lean_dec(v___x_3006_);
lean_dec(v___x_2998_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3015_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3015_, v_a_2887_, v_a_2888_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3016_, v___y_3017_};
return _res;
}
else
{
lean_object* v_tk_3018_; lean_object* v___x_3019_; lean_object* v_wds_x3f_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___x_3027_; uint8_t v___x_3028_; 
v_tk_3018_ = l_Lean_Syntax_getArg(v___x_3006_, v___x_2990_);
lean_dec(v___x_3006_);
v___x_3019_ = l_Lean_Syntax_getArg(v___x_3012_, v___x_2990_);
lean_dec(v___x_3012_);
v___x_3027_ = l_Lean_Syntax_getArg(v___x_2998_, v___x_2993_);
lean_dec(v___x_2998_);
v___x_3028_ = l_Lean_Syntax_isNone(v___x_3027_);
if (v___x_3028_ == 0)
{
uint8_t v___x_3029_; 
lean_inc(v___x_3027_);
v___x_3029_ = l_Lean_Syntax_matchesNull(v___x_3027_, v___x_2993_);
if (v___x_3029_ == 0)
{
lean_object* v___x_3030_; lean_object* v___y_3031_; uint8_t v___y_3032_; 
lean_dec(v___x_3027_);
lean_dec(v___x_3019_);
lean_dec(v_tk_3018_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3030_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3030_, v_a_2887_, v_a_2888_);
v___y_3031_ = _res.v0;
v___y_3032_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3031_, v___y_3032_};
return _res;
}
else
{
lean_object* v_wds_x3f_3033_; lean_object* v___x_3034_; uint8_t v___x_3035_; 
v_wds_x3f_3033_ = l_Lean_Syntax_getArg(v___x_3027_, v___x_2990_);
lean_dec(v___x_3027_);
v___x_3034_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_3033_);
v___x_3035_ = l_Lean_Syntax_isOfKind(v_wds_x3f_3033_, v___x_3034_);
if (v___x_3035_ == 0)
{
lean_object* v___x_3036_; lean_object* v___y_3037_; uint8_t v___y_3038_; 
lean_dec(v_wds_x3f_3033_);
lean_dec(v___x_3019_);
lean_dec(v_tk_3018_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3036_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3036_, v_a_2887_, v_a_2888_);
v___y_3037_ = _res.v0;
v___y_3038_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3037_, v___y_3038_};
return _res;
}
else
{
lean_object* v___x_3039_; 
lean_dec(v_config_2886_);
v___x_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_wds_x3f_3033_);
v_wds_x3f_3021_ = v___x_3039_;
v___y_3022_ = v_a_2887_;
v___y_3023_ = v_a_2888_;
goto v___jp_3020_;
}
}
}
else
{
lean_object* v___x_3040_; 
lean_dec(v___x_3027_);
lean_dec(v_config_2886_);
v___x_3040_ = lean_box(0);
v_wds_x3f_3021_ = v___x_3040_;
v___y_3022_ = v_a_2887_;
v___y_3023_ = v_a_2888_;
goto v___jp_3020_;
}
v___jp_3020_:
{
lean_object* v_fs_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
v_fs_3024_ = l_Lean_Syntax_getArgs(v___x_3019_);
lean_dec(v___x_3019_);
v___x_3025_ = l_Lean_Syntax_getHeadInfo(v_tk_3018_);
lean_dec(v_tk_3018_);
v___x_3026_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_3024_);
lean_dec_ref(v_fs_3024_);
v_whereInfo_2962_ = v___x_3025_;
v_fs_2963_ = v___x_3026_;
v_wds_x3f_2964_ = v_wds_x3f_3021_;
v___y_2965_ = v___y_3022_;
v___y_2966_ = v___y_3023_;
goto v___jp_2961_;
}
}
}
}
}
else
{
lean_object* v___x_3041_; lean_object* v___x_3042_; uint8_t v___x_3043_; 
v___x_3041_ = l_Lean_Syntax_getArg(v___x_2998_, v___x_2993_);
v___x_3042_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_3041_);
v___x_3043_ = l_Lean_Syntax_isOfKind(v___x_3041_, v___x_3042_);
if (v___x_3043_ == 0)
{
lean_object* v___x_3044_; lean_object* v___y_3045_; uint8_t v___y_3046_; 
lean_dec(v___x_3041_);
lean_dec(v___x_2998_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3044_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3044_, v_a_2887_, v_a_2888_);
v___y_3045_ = _res.v0;
v___y_3046_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3045_, v___y_3046_};
return _res;
}
else
{
lean_object* v_tk_3047_; lean_object* v___x_3048_; lean_object* v_wds_x3f_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v___x_3058_; 
v_tk_3047_ = l_Lean_Syntax_getArg(v___x_2998_, v___x_2990_);
v___x_3048_ = l_Lean_Syntax_getArg(v___x_3041_, v___x_2990_);
lean_dec(v___x_3041_);
v___x_3056_ = lean_unsigned_to_nat(2u);
v___x_3057_ = l_Lean_Syntax_getArg(v___x_2998_, v___x_3056_);
lean_dec(v___x_2998_);
v___x_3058_ = l_Lean_Syntax_isNone(v___x_3057_);
if (v___x_3058_ == 0)
{
uint8_t v___x_3059_; 
lean_inc(v___x_3057_);
v___x_3059_ = l_Lean_Syntax_matchesNull(v___x_3057_, v___x_2993_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3060_; lean_object* v___y_3061_; uint8_t v___y_3062_; 
lean_dec(v___x_3057_);
lean_dec(v___x_3048_);
lean_dec(v_tk_3047_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3060_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3060_, v_a_2887_, v_a_2888_);
v___y_3061_ = _res.v0;
v___y_3062_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3061_, v___y_3062_};
return _res;
}
else
{
lean_object* v_wds_x3f_3063_; lean_object* v___x_3064_; uint8_t v___x_3065_; 
v_wds_x3f_3063_ = l_Lean_Syntax_getArg(v___x_3057_, v___x_2990_);
lean_dec(v___x_3057_);
v___x_3064_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_3063_);
v___x_3065_ = l_Lean_Syntax_isOfKind(v_wds_x3f_3063_, v___x_3064_);
if (v___x_3065_ == 0)
{
lean_object* v___x_3066_; lean_object* v___y_3067_; uint8_t v___y_3068_; 
lean_dec(v_wds_x3f_3063_);
lean_dec(v___x_3048_);
lean_dec(v_tk_3047_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
lean_dec(v_tyName_2883_);
v___x_3066_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_2886_, v___x_3066_, v_a_2887_, v_a_2888_);
v___y_3067_ = _res.v0;
v___y_3068_ = _res.v1;
}
lean_dec(v_config_2886_);
struct lean_results_1 _res = {v___y_3067_, v___y_3068_};
return _res;
}
else
{
lean_object* v___x_3069_; 
lean_dec(v_config_2886_);
v___x_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3069_, 0, v_wds_x3f_3063_);
v_wds_x3f_3050_ = v___x_3069_;
v___y_3051_ = v_a_2887_;
v___y_3052_ = v_a_2888_;
goto v___jp_3049_;
}
}
}
else
{
lean_object* v___x_3070_; 
lean_dec(v___x_3057_);
lean_dec(v_config_2886_);
v___x_3070_ = lean_box(0);
v_wds_x3f_3050_ = v___x_3070_;
v___y_3051_ = v_a_2887_;
v___y_3052_ = v_a_2888_;
goto v___jp_3049_;
}
v___jp_3049_:
{
lean_object* v_fs_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; 
v_fs_3053_ = l_Lean_Syntax_getArgs(v___x_3048_);
lean_dec(v___x_3048_);
v___x_3054_ = l_Lean_Syntax_getHeadInfo(v_tk_3047_);
lean_dec(v_tk_3047_);
v___x_3055_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_3053_);
lean_dec_ref(v_fs_3053_);
v_whereInfo_2962_ = v___x_3054_;
v_fs_2963_ = v___x_3055_;
v_wds_x3f_2964_ = v_wds_x3f_3050_;
v___y_2965_ = v___y_3051_;
v___y_2966_ = v___y_3052_;
goto v___jp_2961_;
}
}
}
}
}
else
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
lean_dec(v___x_2991_);
lean_dec(v_config_2886_);
v___x_3071_ = lean_box(2);
v___x_3072_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_3073_ = lean_box(0);
v_whereInfo_2962_ = v___x_3071_;
v_fs_2963_ = v___x_3072_;
v_wds_x3f_2964_ = v___x_3073_;
v___y_2965_ = v_a_2887_;
v___y_2966_ = v_a_2888_;
goto v___jp_2961_;
}
}
v___jp_2890_:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; uint8_t v_tag_2930_; 
v___x_2897_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_2895_, 5);
lean_inc_ref_n(v___y_2896_, 6);
lean_inc_ref_n(v___y_2893_, 6);
v___x_2898_ = l_Lean_Name_mkStr4(v___y_2893_, v___y_2896_, v___y_2895_, v___x_2897_);
v___x_2899_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_2900_ = l_Lean_Name_mkStr4(v___y_2893_, v___y_2896_, v___y_2895_, v___x_2899_);
v___x_2901_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_2902_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_2891_, 8);
v___x_2903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2903_, 0, v___y_2891_);
lean_ctor_set(v___x_2903_, 1, v___x_2901_);
lean_ctor_set(v___x_2903_, 2, v___x_2902_);
lean_inc_ref_n(v___x_2903_, 8);
v___x_2904_ = l_Lean_Syntax_node7(v___y_2891_, v___x_2900_, v___x_2903_, v___x_2903_, v___x_2903_, v___x_2903_, v___x_2903_, v___x_2903_, v___x_2903_);
v___x_2905_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_2906_ = l_Lean_Name_mkStr4(v___y_2893_, v___y_2896_, v___y_2895_, v___x_2905_);
v___x_2907_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_2908_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2908_, 0, v___y_2891_);
lean_ctor_set(v___x_2908_, 1, v___x_2907_);
v___x_2909_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_2910_ = l_Lean_Name_mkStr4(v___y_2893_, v___y_2896_, v___y_2895_, v___x_2909_);
v___x_2911_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
lean_inc_n(v___y_2892_, 2);
v___x_2912_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2912_, 0, v___y_2892_);
lean_ctor_set(v___x_2912_, 1, v___x_2901_);
lean_ctor_set(v___x_2912_, 2, v___x_2911_);
v___x_2913_ = lean_unsigned_to_nat(2u);
v___x_2914_ = lean_mk_empty_array_with_capacity(v___x_2913_);
v___x_2915_ = lean_array_push(v___x_2914_, v_id_2884_);
v___x_2916_ = lean_array_push(v___x_2915_, v___x_2912_);
v___x_2917_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2917_, 0, v___y_2892_);
lean_ctor_set(v___x_2917_, 1, v___x_2910_);
lean_ctor_set(v___x_2917_, 2, v___x_2916_);
v___x_2918_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_2919_ = l_Lean_Name_mkStr4(v___y_2893_, v___y_2896_, v___y_2895_, v___x_2918_);
v___x_2920_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_2921_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
v___x_2922_ = l_Lean_Name_mkStr4(v___y_2893_, v___y_2896_, v___x_2920_, v___x_2921_);
v___x_2923_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_2924_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2924_, 0, v___y_2891_);
lean_ctor_set(v___x_2924_, 1, v___x_2923_);
v___x_2925_ = l_Lean_Syntax_node2(v___y_2891_, v___x_2922_, v___x_2924_, v_ty_2885_);
v___x_2926_ = l_Lean_Syntax_node1(v___y_2891_, v___x_2901_, v___x_2925_);
v___x_2927_ = l_Lean_Syntax_node2(v___y_2891_, v___x_2919_, v___x_2903_, v___x_2926_);
v___x_2928_ = l_Lean_Syntax_node5(v___y_2891_, v___x_2906_, v___x_2908_, v___x_2917_, v___x_2927_, v___y_2894_, v___x_2903_);
v___x_2929_ = l_Lean_Syntax_node2(v___y_2891_, v___x_2898_, v___x_2904_, v___x_2928_);
v_tag_2930_ = 0;
struct lean_results_1 _res = {v___x_2929_, v_tag_2930_};
return _res;
}
v___jp_2931_:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___y_2949_; uint8_t v___y_2950_; 
v___x_2941_ = l_Lean_mkOptionalNode(v___y_2940_);
v___x_2942_ = lean_unsigned_to_nat(3u);
v___x_2943_ = lean_mk_empty_array_with_capacity(v___x_2942_);
v___x_2944_ = lean_array_push(v___x_2943_, v___y_2936_);
v___x_2945_ = lean_array_push(v___x_2944_, v___y_2935_);
v___x_2946_ = lean_array_push(v___x_2945_, v___x_2941_);
v___x_2947_ = lean_box(2);
lean_inc(v___y_2932_);
v___x_2948_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2947_);
lean_ctor_set(v___x_2948_, 1, v___y_2932_);
lean_ctor_set(v___x_2948_, 2, v___x_2946_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2934_);
v___y_2949_ = _res.v0;
v___y_2950_ = _res.v1;
}
if (v___y_2950_ == 0)
{
uint8_t v___x_2951_; lean_object* v___x_2952_; lean_object* v___y_2953_; uint8_t v___y_2954_; 
v___x_2951_ = 0;
v___x_2952_ = l_Lean_SourceInfo_fromRef(v___y_2949_, v___x_2951_);
lean_dec(v___y_2949_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_2934_);
v___y_2953_ = _res.v0;
v___y_2954_ = _res.v1;
}
if (v___y_2954_ == 0)
{
lean_object* v_quotContext_x3f_2955_; 
lean_dec(v___y_2953_);
v_quotContext_x3f_2955_ = lean_ctor_get(v___y_2934_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2955_))
{
v___y_2891_ = v___x_2952_;
v___y_2892_ = v___x_2947_;
v___y_2893_ = v___y_2937_;
v___y_2894_ = v___x_2948_;
v___y_2895_ = v___y_2939_;
v___y_2896_ = v___y_2938_;
goto v___jp_2890_;
}
else
{
lean_object* v___y_2956_; uint8_t v___y_2957_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v___y_2933_);
v___y_2956_ = _res.v0;
v___y_2957_ = _res.v1;
}
lean_dec(v___y_2956_);
v___y_2891_ = v___x_2952_;
v___y_2892_ = v___x_2947_;
v___y_2893_ = v___y_2937_;
v___y_2894_ = v___x_2948_;
v___y_2895_ = v___y_2939_;
v___y_2896_ = v___y_2938_;
goto v___jp_2890_;
}
}
else
{
uint8_t v_tag_2958_; 
lean_dec(v___x_2952_);
lean_dec_ref_known(v___x_2948_, 3);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
v_tag_2958_ = 1;
struct lean_results_1 _res = {v___y_2953_, v_tag_2958_};
return _res;
}
}
else
{
uint8_t v_tag_2959_; 
lean_dec_ref_known(v___x_2948_, 3);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
v_tag_2959_ = 1;
struct lean_results_1 _res = {v___y_2949_, v_tag_2959_};
return _res;
}
}
v___jp_2961_:
{
lean_object* v_fieldMap_2967_; lean_object* v___x_2968_; lean_object* v_whereTk_2969_; lean_object* v___y_2970_; uint8_t v___y_2971_; 
v_fieldMap_2967_ = lean_ctor_get(v___x_2960_, 1);
v___x_2968_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0));
v_whereTk_2969_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_whereTk_2969_, 0, v_whereInfo_2962_);
lean_ctor_set(v_whereTk_2969_, 1, v___x_2968_);
{
struct lean_results_1 _res = l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(v_tyName_2883_, v_fieldMap_2967_, v_fs_2963_, v___y_2965_, v___y_2966_);
v___y_2970_ = _res.v0;
v___y_2971_ = _res.v1;
}
lean_dec_ref(v_fs_2963_);
if (v___y_2971_ == 0)
{
lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; 
v___x_2972_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_2973_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_2974_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_2975_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2));
if (!lean_is_scalar(v_wds_x3f_2964_))
{
lean_object* v_val_2977_; lean_object* v___x_2979_; uint8_t v_isShared_2980_; uint8_t v_isSharedCheck_2984_; 
v_val_2977_ = lean_ctor_get(v_wds_x3f_2964_, 0);
v_isSharedCheck_2984_ = !lean_is_exclusive(v_wds_x3f_2964_);
if (v_isSharedCheck_2984_ == 0)
{
v___x_2979_ = v_wds_x3f_2964_;
v_isShared_2980_ = v_isSharedCheck_2984_;
goto v_resetjp_2978_;
}
else
{
lean_inc(v_val_2977_);
lean_dec(v_wds_x3f_2964_);
v___x_2979_ = lean_box(0);
v_isShared_2980_ = v_isSharedCheck_2984_;
goto v_resetjp_2978_;
}
v_resetjp_2978_:
{
lean_object* v___x_2982_; 
if (v_isShared_2980_ == 0)
{
v___x_2982_ = v___x_2979_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v_val_2977_);
v___x_2982_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
v___y_2932_ = v___x_2975_;
v___y_2933_ = v___y_2966_;
v___y_2934_ = v___y_2965_;
v___y_2935_ = v___y_2970_;
v___y_2936_ = v_whereTk_2969_;
v___y_2937_ = v___x_2972_;
v___y_2938_ = v___x_2973_;
v___y_2939_ = v___x_2974_;
v___y_2940_ = v___x_2982_;
goto v___jp_2931_;
}
}
}
else
{
lean_object* v___x_2976_; 
v___x_2976_ = lean_box(0);
v___y_2932_ = v___x_2975_;
v___y_2933_ = v___y_2966_;
v___y_2934_ = v___y_2965_;
v___y_2935_ = v___y_2970_;
v___y_2936_ = v_whereTk_2969_;
v___y_2937_ = v___x_2972_;
v___y_2938_ = v___x_2973_;
v___y_2939_ = v___x_2974_;
v___y_2940_ = v___x_2976_;
goto v___jp_2931_;
}
}
else
{
lean_dec_ref_known(v_whereTk_2969_, 2);
lean_dec(v_wds_x3f_2964_);
lean_dec(v_ty_2885_);
lean_dec(v_id_2884_);
struct lean_results_1 _res = {v___y_2970_, v___y_2971_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___boxed(lean_object* v_tyName_3074_, lean_object* v_id_3075_, lean_object* v_ty_3076_, lean_object* v_config_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_){
_start:
{
lean_object* v_res_3081_; 
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2(v_tyName_3074_, v_id_3075_, v_ty_3076_, v_config_3077_, v_a_3078_, v_a_3079_);
v_res_3081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3081_, 0, _res.v0);
}
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
return v_res_3081_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1(lean_object* v_tyName_3082_, lean_object* v_attr_3083_, lean_object* v_kind_3084_, lean_object* v_delTyName_3085_, lean_object* v_doc_x3f_3086_, lean_object* v_attrs_x3f_3087_, lean_object* v_nameStx_x3f_3088_, lean_object* v_cfg_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_){
_start:
{
lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v___y_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v___y_3100_; lean_object* v___y_3101_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v___y_3105_; lean_object* v___y_3106_; lean_object* v___y_3107_; lean_object* v___y_3108_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3217_; lean_object* v___y_3218_; lean_object* v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v_a_3228_; lean_object* v___y_3309_; uint8_t v___y_3310_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_3090_);
v___y_3309_ = _res.v0;
v___y_3310_ = _res.v1;
}
if (v___y_3310_ == 0)
{
uint8_t v___x_3311_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3323_; lean_object* v___y_3324_; lean_object* v___y_3325_; lean_object* v___y_3326_; lean_object* v___y_3327_; lean_object* v___y_3355_; lean_object* v___y_3356_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v_a_3362_; lean_object* v___x_3388_; lean_object* v___y_3389_; uint8_t v___y_3390_; 
v___x_3311_ = 0;
v___x_3388_ = l_Lean_SourceInfo_fromRef(v___y_3309_, v___x_3311_);
lean_dec(v___y_3309_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3090_);
v___y_3389_ = _res.v0;
v___y_3390_ = _res.v1;
}
if (v___y_3390_ == 0)
{
lean_object* v_quotContext_x3f_3391_; lean_object* v_a_3393_; 
v_quotContext_x3f_3391_ = lean_ctor_get(v_a_3090_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3391_))
{
lean_object* v_val_3426_; 
v_val_3426_ = lean_ctor_get(v_quotContext_x3f_3391_, 0);
lean_inc(v_val_3426_);
v_a_3393_ = v_val_3426_;
goto v___jp_3392_;
}
else
{
lean_object* v___y_3424_; uint8_t v___y_3425_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3091_);
v___y_3424_ = _res.v0;
v___y_3425_ = _res.v1;
}
v_a_3393_ = v___y_3424_;
goto v___jp_3392_;
}
v___jp_3392_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___y_3399_; uint8_t v___y_3400_; 
v___x_3394_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18);
v___x_3395_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19));
v___x_3396_ = l_Lean_addMacroScope(v_a_3393_, v___x_3395_, v___y_3389_);
v___x_3397_ = lean_box(0);
v___x_3398_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3388_);
lean_ctor_set(v___x_3398_, 1, v___x_3394_);
lean_ctor_set(v___x_3398_, 2, v___x_3396_);
lean_ctor_set(v___x_3398_, 3, v___x_3397_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v_nameStx_x3f_3088_, v_a_3090_, v_a_3091_);
v___y_3399_ = _res.v0;
v___y_3400_ = _res.v1;
}
if (v___y_3400_ == 0)
{
lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___y_3407_; uint8_t v___y_3408_; 
v___x_3401_ = l_Lean_TSyntax_getId(v___y_3399_);
lean_inc(v___y_3399_);
v___x_3402_ = l_Lake_Name_quoteFrom(v___y_3399_, v___x_3401_, v___x_3311_);
v___x_3403_ = lean_unsigned_to_nat(1u);
v___x_3404_ = lean_mk_empty_array_with_capacity(v___x_3403_);
lean_inc(v___x_3402_);
v___x_3405_ = lean_array_push(v___x_3404_, v___x_3402_);
lean_inc(v_tyName_3082_);
v___x_3406_ = l_Lean_Syntax_mkCApp(v_tyName_3082_, v___x_3405_);
lean_inc(v_cfg_3089_);
lean_inc_ref(v___x_3398_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2(v_tyName_3082_, v___x_3398_, v___x_3406_, v_cfg_3089_, v_a_3090_, v_a_3091_);
v___y_3407_ = _res.v0;
v___y_3408_ = _res.v1;
}
if (v___y_3408_ == 0)
{
lean_object* v___x_3409_; lean_object* v___y_3410_; uint8_t v___y_3411_; 
lean_inc(v___y_3407_);
v___x_3409_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_3409_, 0, v___y_3407_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_cfg_3089_, v___y_3407_, v___x_3409_, v_a_3090_, v_a_3091_);
v___y_3410_ = _res.v0;
v___y_3411_ = _res.v1;
}
if (v___y_3411_ == 0)
{
lean_object* v___y_3412_; uint8_t v___y_3413_; 
lean_dec(v___y_3410_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_attr_3083_, v___x_3311_, v_a_3090_);
v___y_3412_ = _res.v0;
v___y_3413_ = _res.v1;
}
if (v___y_3413_ == 0)
{
lean_object* v___y_3414_; uint8_t v___y_3415_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_3090_, v_a_3091_);
v___y_3414_ = _res.v0;
v___y_3415_ = _res.v1;
}
if (v___y_3415_ == 0)
{
lean_object* v___y_3416_; uint8_t v___y_3417_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3090_);
v___y_3416_ = _res.v0;
v___y_3417_ = _res.v1;
}
if (v___y_3417_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_3391_))
{
lean_object* v_val_3420_; 
v_val_3420_ = lean_ctor_get(v_quotContext_x3f_3391_, 0);
lean_inc(v_val_3420_);
v___y_3355_ = v___y_3399_;
v___y_3356_ = v___y_3412_;
v___y_3357_ = v___y_3414_;
v___y_3358_ = v___x_3398_;
v___y_3359_ = v___x_3397_;
v___y_3360_ = v___y_3416_;
v___y_3361_ = v___x_3402_;
v_a_3362_ = v_val_3420_;
goto v___jp_3354_;
}
else
{
lean_object* v___y_3418_; uint8_t v___y_3419_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3091_);
v___y_3418_ = _res.v0;
v___y_3419_ = _res.v1;
}
v___y_3355_ = v___y_3399_;
v___y_3356_ = v___y_3412_;
v___y_3357_ = v___y_3414_;
v___y_3358_ = v___x_3398_;
v___y_3359_ = v___x_3397_;
v___y_3360_ = v___y_3416_;
v___y_3361_ = v___x_3402_;
v_a_3362_ = v___y_3418_;
goto v___jp_3354_;
}
}
else
{
uint8_t v_tag_3421_; 
lean_dec(v___y_3414_);
lean_dec(v___y_3412_);
lean_dec(v___x_3402_);
lean_dec(v___y_3399_);
lean_dec_ref_known(v___x_3398_, 4);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
v_tag_3421_ = 1;
struct lean_results_1 _res = {v___y_3416_, v_tag_3421_};
return _res;
}
}
else
{
uint8_t v_tag_3422_; 
lean_dec(v___y_3412_);
lean_dec(v___x_3402_);
lean_dec(v___y_3399_);
lean_dec_ref_known(v___x_3398_, 4);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
v_tag_3422_ = 1;
struct lean_results_1 _res = {v___y_3414_, v_tag_3422_};
return _res;
}
}
else
{
lean_dec(v___x_3402_);
lean_dec(v___y_3399_);
lean_dec_ref_known(v___x_3398_, 4);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
struct lean_results_1 _res = {v___y_3412_, v___y_3413_};
return _res;
}
}
else
{
uint8_t v_tag_3423_; 
lean_dec(v___x_3402_);
lean_dec(v___y_3399_);
lean_dec_ref_known(v___x_3398_, 4);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
lean_dec(v_attr_3083_);
v_tag_3423_ = 1;
struct lean_results_1 _res = {v___y_3410_, v_tag_3423_};
return _res;
}
}
else
{
lean_dec(v___x_3402_);
lean_dec(v___y_3399_);
lean_dec_ref_known(v___x_3398_, 4);
lean_dec(v_cfg_3089_);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
lean_dec(v_attr_3083_);
struct lean_results_1 _res = {v___y_3407_, v___y_3408_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3398_, 4);
lean_dec(v_cfg_3089_);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
lean_dec(v_attr_3083_);
lean_dec(v_tyName_3082_);
struct lean_results_1 _res = {v___y_3399_, v___y_3400_};
return _res;
}
}
}
else
{
uint8_t v_tag_3427_; 
lean_dec(v___x_3388_);
lean_dec(v_cfg_3089_);
lean_dec(v_nameStx_x3f_3088_);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
lean_dec(v_attr_3083_);
lean_dec(v_tyName_3082_);
v_tag_3427_ = 1;
struct lean_results_1 _res = {v___y_3389_, v_tag_3427_};
return _res;
}
v___jp_3312_:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___y_3338_; uint8_t v___y_3339_; 
lean_inc_ref(v___y_3319_);
lean_inc(v___y_3321_);
lean_inc_n(v___y_3317_, 3);
v___x_3328_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3328_, 0, v___y_3317_);
lean_ctor_set(v___x_3328_, 1, v___y_3321_);
lean_ctor_set(v___x_3328_, 2, v___y_3319_);
lean_inc_ref(v___x_3328_);
v___x_3329_ = l_Lean_Syntax_node1(v___y_3317_, v___y_3323_, v___x_3328_);
v___x_3330_ = l_Lean_Syntax_node2(v___y_3317_, v___y_3315_, v___y_3313_, v___x_3328_);
v___x_3331_ = l_Lean_Syntax_node2(v___y_3317_, v___y_3322_, v___x_3329_, v___x_3330_);
v___x_3332_ = lean_unsigned_to_nat(2u);
v___x_3333_ = lean_mk_empty_array_with_capacity(v___x_3332_);
v___x_3334_ = lean_array_push(v___x_3333_, v___y_3324_);
v___x_3335_ = lean_array_push(v___x_3334_, v___x_3331_);
v___x_3336_ = l_Lake_DSL_expandAttrs(v_attrs_x3f_3087_);
v___x_3337_ = l_Array_append___redArg(v___x_3335_, v___x_3336_);
lean_dec_ref(v___x_3336_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_delTyName_3085_, v___x_3311_, v_a_3090_);
v___y_3338_ = _res.v0;
v___y_3339_ = _res.v1;
}
if (v___y_3339_ == 0)
{
lean_object* v___y_3340_; uint8_t v___y_3341_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_3090_);
v___y_3340_ = _res.v0;
v___y_3341_ = _res.v1;
}
if (v___y_3341_ == 0)
{
lean_object* v___x_3342_; lean_object* v___y_3343_; uint8_t v___y_3344_; 
v___x_3342_ = l_Lake_Name_quoteFrom(v___y_3340_, v_kind_3084_, v___x_3311_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_3090_, v_a_3091_);
v___y_3343_ = _res.v0;
v___y_3344_ = _res.v1;
}
if (v___y_3344_ == 0)
{
lean_object* v___y_3345_; uint8_t v___y_3346_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3090_);
v___y_3345_ = _res.v0;
v___y_3346_ = _res.v1;
}
if (v___y_3346_ == 0)
{
lean_object* v_quotContext_x3f_3347_; 
v_quotContext_x3f_3347_ = lean_ctor_get(v_a_3090_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3347_))
{
lean_object* v_val_3350_; 
v_val_3350_ = lean_ctor_get(v_quotContext_x3f_3347_, 0);
lean_inc(v_val_3350_);
v___y_3213_ = v___y_3314_;
v___y_3214_ = v___y_3316_;
v___y_3215_ = v___y_3343_;
v___y_3216_ = v___y_3318_;
v___y_3217_ = v___x_3332_;
v___y_3218_ = v___y_3319_;
v___y_3219_ = v___y_3320_;
v___y_3220_ = v___y_3338_;
v___y_3221_ = v___y_3321_;
v___y_3222_ = v___x_3337_;
v___y_3223_ = v___y_3325_;
v___y_3224_ = v___x_3342_;
v___y_3225_ = v___y_3326_;
v___y_3226_ = v___y_3345_;
v___y_3227_ = v___y_3327_;
v_a_3228_ = v_val_3350_;
goto v___jp_3212_;
}
else
{
lean_object* v___y_3348_; uint8_t v___y_3349_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3091_);
v___y_3348_ = _res.v0;
v___y_3349_ = _res.v1;
}
v___y_3213_ = v___y_3314_;
v___y_3214_ = v___y_3316_;
v___y_3215_ = v___y_3343_;
v___y_3216_ = v___y_3318_;
v___y_3217_ = v___x_3332_;
v___y_3218_ = v___y_3319_;
v___y_3219_ = v___y_3320_;
v___y_3220_ = v___y_3338_;
v___y_3221_ = v___y_3321_;
v___y_3222_ = v___x_3337_;
v___y_3223_ = v___y_3325_;
v___y_3224_ = v___x_3342_;
v___y_3225_ = v___y_3326_;
v___y_3226_ = v___y_3345_;
v___y_3227_ = v___y_3327_;
v_a_3228_ = v___y_3348_;
goto v___jp_3212_;
}
}
else
{
uint8_t v_tag_3351_; 
lean_dec(v___y_3343_);
lean_dec(v___x_3342_);
lean_dec(v___y_3338_);
lean_dec_ref(v___x_3337_);
lean_dec(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec(v___y_3320_);
lean_dec(v_doc_x3f_3086_);
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3345_, v_tag_3351_};
return _res;
}
}
else
{
uint8_t v_tag_3352_; 
lean_dec(v___x_3342_);
lean_dec(v___y_3338_);
lean_dec_ref(v___x_3337_);
lean_dec(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec(v___y_3320_);
lean_dec(v_doc_x3f_3086_);
v_tag_3352_ = 1;
struct lean_results_1 _res = {v___y_3343_, v_tag_3352_};
return _res;
}
}
else
{
uint8_t v_tag_3353_; 
lean_dec(v___y_3338_);
lean_dec_ref(v___x_3337_);
lean_dec(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec(v___y_3320_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_kind_3084_);
v_tag_3353_ = 1;
struct lean_results_1 _res = {v___y_3340_, v_tag_3353_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3337_);
lean_dec(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec(v___y_3320_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_kind_3084_);
struct lean_results_1 _res = {v___y_3338_, v___y_3339_};
return _res;
}
}
v___jp_3354_:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___y_3379_; uint8_t v___y_3380_; 
v___x_3363_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_3364_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_3365_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_3366_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14));
v___x_3367_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15));
v___x_3368_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_3369_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_3357_, 4);
v___x_3370_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3370_, 0, v___y_3357_);
lean_ctor_set(v___x_3370_, 1, v___x_3368_);
lean_ctor_set(v___x_3370_, 2, v___x_3369_);
lean_inc_ref(v___x_3370_);
v___x_3371_ = l_Lean_Syntax_node1(v___y_3357_, v___x_3367_, v___x_3370_);
v___x_3372_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16));
v___x_3373_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_3374_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
v___x_3375_ = l_Lean_addMacroScope(v_a_3362_, v___x_3374_, v___y_3360_);
lean_inc(v___y_3359_);
v___x_3376_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3376_, 0, v___y_3357_);
lean_ctor_set(v___x_3376_, 1, v___x_3373_);
lean_ctor_set(v___x_3376_, 2, v___x_3375_);
lean_ctor_set(v___x_3376_, 3, v___y_3359_);
v___x_3377_ = l_Lean_Syntax_node2(v___y_3357_, v___x_3372_, v___x_3376_, v___x_3370_);
v___x_3378_ = l_Lean_Syntax_node2(v___y_3357_, v___x_3366_, v___x_3371_, v___x_3377_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_3090_, v_a_3091_);
v___y_3379_ = _res.v0;
v___y_3380_ = _res.v1;
}
if (v___y_3380_ == 0)
{
lean_object* v___y_3381_; uint8_t v___y_3382_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3090_);
v___y_3381_ = _res.v0;
v___y_3382_ = _res.v1;
}
if (v___y_3382_ == 0)
{
lean_object* v_quotContext_x3f_3383_; 
lean_dec(v___y_3381_);
v_quotContext_x3f_3383_ = lean_ctor_get(v_a_3090_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3383_))
{
v___y_3313_ = v___y_3356_;
v___y_3314_ = v___x_3364_;
v___y_3315_ = v___x_3372_;
v___y_3316_ = v___x_3365_;
v___y_3317_ = v___y_3379_;
v___y_3318_ = v___y_3359_;
v___y_3319_ = v___x_3369_;
v___y_3320_ = v___y_3355_;
v___y_3321_ = v___x_3368_;
v___y_3322_ = v___x_3366_;
v___y_3323_ = v___x_3367_;
v___y_3324_ = v___x_3378_;
v___y_3325_ = v___y_3358_;
v___y_3326_ = v___y_3361_;
v___y_3327_ = v___x_3363_;
goto v___jp_3312_;
}
else
{
lean_object* v___y_3384_; uint8_t v___y_3385_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3091_);
v___y_3384_ = _res.v0;
v___y_3385_ = _res.v1;
}
lean_dec(v___y_3384_);
v___y_3313_ = v___y_3356_;
v___y_3314_ = v___x_3364_;
v___y_3315_ = v___x_3372_;
v___y_3316_ = v___x_3365_;
v___y_3317_ = v___y_3379_;
v___y_3318_ = v___y_3359_;
v___y_3319_ = v___x_3369_;
v___y_3320_ = v___y_3355_;
v___y_3321_ = v___x_3368_;
v___y_3322_ = v___x_3366_;
v___y_3323_ = v___x_3367_;
v___y_3324_ = v___x_3378_;
v___y_3325_ = v___y_3358_;
v___y_3326_ = v___y_3361_;
v___y_3327_ = v___x_3363_;
goto v___jp_3312_;
}
}
else
{
uint8_t v_tag_3386_; 
lean_dec(v___y_3379_);
lean_dec(v___x_3378_);
lean_dec(v___y_3361_);
lean_dec(v___y_3358_);
lean_dec(v___y_3356_);
lean_dec(v___y_3355_);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
v_tag_3386_ = 1;
struct lean_results_1 _res = {v___y_3381_, v_tag_3386_};
return _res;
}
}
else
{
uint8_t v_tag_3387_; 
lean_dec(v___x_3378_);
lean_dec(v___y_3361_);
lean_dec(v___y_3358_);
lean_dec(v___y_3356_);
lean_dec(v___y_3355_);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
v_tag_3387_ = 1;
struct lean_results_1 _res = {v___y_3379_, v_tag_3387_};
return _res;
}
}
}
else
{
uint8_t v_tag_3428_; 
lean_dec(v_cfg_3089_);
lean_dec(v_nameStx_x3f_3088_);
lean_dec(v_attrs_x3f_3087_);
lean_dec(v_doc_x3f_3086_);
lean_dec(v_delTyName_3085_);
lean_dec(v_kind_3084_);
lean_dec(v_attr_3083_);
lean_dec(v_tyName_3082_);
v_tag_3428_ = 1;
struct lean_results_1 _res = {v___y_3309_, v_tag_3428_};
return _res;
}
v___jp_3093_:
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; uint8_t v_tag_3211_; 
lean_inc_ref_n(v___y_3110_, 2);
v___x_3124_ = l_Array_append___redArg(v___y_3110_, v___y_3123_);
lean_dec_ref(v___y_3123_);
lean_inc_n(v___y_3100_, 8);
lean_inc_n(v___y_3108_, 32);
v___x_3125_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3125_, 0, v___y_3108_);
lean_ctor_set(v___x_3125_, 1, v___y_3100_);
lean_ctor_set(v___x_3125_, 2, v___x_3124_);
lean_inc_n(v___y_3107_, 19);
lean_inc(v___y_3105_);
v___x_3126_ = l_Lean_Syntax_node7(v___y_3108_, v___y_3105_, v___x_3125_, v___y_3107_, v___y_3107_, v___y_3107_, v___y_3107_, v___y_3107_, v___y_3107_);
v___x_3127_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_3106_, 4);
lean_inc_ref_n(v___y_3094_, 9);
lean_inc_ref_n(v___y_3121_, 9);
v___x_3128_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3106_, v___x_3127_);
v___x_3129_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3129_, 0, v___y_3108_);
lean_ctor_set(v___x_3129_, 1, v___x_3127_);
v___x_3130_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_3131_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3106_, v___x_3130_);
v___x_3132_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_3133_ = lean_box(2);
v___x_3134_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3134_, 0, v___x_3133_);
lean_ctor_set(v___x_3134_, 1, v___y_3100_);
lean_ctor_set(v___x_3134_, 2, v___x_3132_);
v___x_3135_ = lean_mk_empty_array_with_capacity(v___y_3095_);
lean_inc(v___y_3099_);
v___x_3136_ = lean_array_push(v___x_3135_, v___y_3099_);
v___x_3137_ = lean_array_push(v___x_3136_, v___x_3134_);
lean_inc(v___x_3131_);
v___x_3138_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3138_, 0, v___x_3133_);
lean_ctor_set(v___x_3138_, 1, v___x_3131_);
lean_ctor_set(v___x_3138_, 2, v___x_3137_);
v___x_3139_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_3140_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3106_, v___x_3139_);
v___x_3141_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
lean_inc_ref_n(v___y_3104_, 3);
v___x_3142_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3104_, v___x_3141_);
lean_inc(v___y_3112_);
lean_inc(v___x_3142_);
v___x_3143_ = l_Lean_Syntax_node2(v___y_3108_, v___x_3142_, v___y_3112_, v___y_3111_);
v___x_3144_ = l_Lean_Syntax_node1(v___y_3108_, v___y_3100_, v___x_3143_);
lean_inc(v___x_3140_);
v___x_3145_ = l_Lean_Syntax_node2(v___y_3108_, v___x_3140_, v___y_3107_, v___x_3144_);
v___x_3146_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58));
v___x_3147_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3106_, v___x_3146_);
v___x_3148_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1);
v___x_3149_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2));
lean_inc_ref(v___y_3113_);
lean_inc_ref_n(v___y_3098_, 2);
v___x_3150_ = l_Lean_Name_mkStr3(v___y_3098_, v___y_3113_, v___x_3149_);
lean_inc_n(v___y_3122_, 3);
lean_inc(v___x_3150_);
lean_inc_n(v___y_3116_, 3);
v___x_3151_ = l_Lean_addMacroScope(v___y_3116_, v___x_3150_, v___y_3122_);
lean_inc_n(v___y_3114_, 2);
v___x_3152_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3152_, 0, v___x_3150_);
lean_ctor_set(v___x_3152_, 1, v___y_3114_);
lean_inc_n(v___y_3109_, 4);
v___x_3153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3153_, 0, v___x_3152_);
lean_ctor_set(v___x_3153_, 1, v___y_3109_);
v___x_3154_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3154_, 0, v___y_3108_);
lean_ctor_set(v___x_3154_, 1, v___x_3148_);
lean_ctor_set(v___x_3154_, 2, v___x_3151_);
lean_ctor_set(v___x_3154_, 3, v___x_3153_);
v___x_3155_ = l_Lean_Syntax_node4(v___y_3108_, v___y_3100_, v___y_3117_, v___y_3119_, v___y_3118_, v___y_3115_);
v___x_3156_ = l_Lean_Syntax_node2(v___y_3108_, v___y_3120_, v___x_3154_, v___x_3155_);
v___x_3157_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60));
v___x_3158_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61));
v___x_3159_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___x_3157_, v___x_3158_);
v___x_3160_ = l_Lean_Syntax_node2(v___y_3108_, v___x_3159_, v___y_3107_, v___y_3107_);
lean_inc(v___x_3160_);
lean_inc(v___y_3097_);
lean_inc(v___x_3147_);
v___x_3161_ = l_Lean_Syntax_node4(v___y_3108_, v___x_3147_, v___y_3097_, v___x_3156_, v___x_3160_, v___y_3107_);
v___x_3162_ = l_Lean_Syntax_node4(v___y_3108_, v___x_3128_, v___x_3129_, v___x_3138_, v___x_3145_, v___x_3161_);
lean_inc(v___y_3103_);
v___x_3163_ = l_Lean_Syntax_node2(v___y_3108_, v___y_3103_, v___x_3126_, v___x_3162_);
v___x_3164_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
v___x_3165_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3104_, v___x_3164_);
v___x_3166_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_3167_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3167_, 0, v___y_3108_);
lean_ctor_set(v___x_3167_, 1, v___x_3166_);
lean_inc_ref(v___y_3096_);
v___x_3168_ = l_Lean_Syntax_SepArray_ofElems(v___y_3096_, v___y_3101_);
lean_dec_ref(v___y_3101_);
v___x_3169_ = l_Array_append___redArg(v___y_3110_, v___x_3168_);
lean_dec_ref(v___x_3168_);
v___x_3170_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3170_, 0, v___y_3108_);
lean_ctor_set(v___x_3170_, 1, v___y_3100_);
lean_ctor_set(v___x_3170_, 2, v___x_3169_);
v___x_3171_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_3172_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3172_, 0, v___y_3108_);
lean_ctor_set(v___x_3172_, 1, v___x_3171_);
v___x_3173_ = l_Lean_Syntax_node3(v___y_3108_, v___x_3165_, v___x_3167_, v___x_3170_, v___x_3172_);
v___x_3174_ = l_Lean_Syntax_node1(v___y_3108_, v___y_3100_, v___x_3173_);
v___x_3175_ = l_Lean_Syntax_node7(v___y_3108_, v___y_3105_, v___y_3107_, v___x_3174_, v___y_3107_, v___y_3107_, v___y_3107_, v___y_3107_, v___y_3107_);
v___x_3176_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_3177_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3106_, v___x_3176_);
v___x_3178_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_3179_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3179_, 0, v___y_3108_);
lean_ctor_set(v___x_3179_, 1, v___x_3178_);
v___x_3180_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_3181_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
v___x_3182_ = l_Lean_addMacroScope(v___y_3116_, v___x_3181_, v___y_3122_);
v___x_3183_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3183_, 0, v___y_3108_);
lean_ctor_set(v___x_3183_, 1, v___x_3180_);
lean_ctor_set(v___x_3183_, 2, v___x_3182_);
lean_ctor_set(v___x_3183_, 3, v___y_3109_);
v___x_3184_ = l_Lean_Syntax_node2(v___y_3108_, v___x_3131_, v___x_3183_, v___y_3107_);
v___x_3185_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5));
v___x_3186_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_3187_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_3188_ = l_Lean_addMacroScope(v___y_3116_, v___x_3187_, v___y_3122_);
v___x_3189_ = l_Lean_Name_mkStr2(v___y_3098_, v___x_3185_);
lean_inc(v___x_3189_);
v___x_3190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3190_, 0, v___x_3189_);
lean_ctor_set(v___x_3190_, 1, v___y_3114_);
v___x_3191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3191_, 0, v___x_3189_);
v___x_3192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3191_);
lean_ctor_set(v___x_3192_, 1, v___y_3109_);
v___x_3193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3190_);
lean_ctor_set(v___x_3193_, 1, v___x_3192_);
v___x_3194_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3194_, 0, v___y_3108_);
lean_ctor_set(v___x_3194_, 1, v___x_3186_);
lean_ctor_set(v___x_3194_, 2, v___x_3188_);
lean_ctor_set(v___x_3194_, 3, v___x_3193_);
v___x_3195_ = l_Lean_Syntax_node2(v___y_3108_, v___x_3142_, v___y_3112_, v___x_3194_);
v___x_3196_ = l_Lean_Syntax_node1(v___y_3108_, v___y_3100_, v___x_3195_);
v___x_3197_ = l_Lean_Syntax_node2(v___y_3108_, v___x_3140_, v___y_3107_, v___x_3196_);
v___x_3198_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_3199_ = l_Lean_Name_mkStr4(v___y_3121_, v___y_3094_, v___y_3104_, v___x_3198_);
v___x_3200_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_3201_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3201_, 0, v___y_3108_);
lean_ctor_set(v___x_3201_, 1, v___x_3200_);
v___x_3202_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_3203_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_3204_ = l_Lean_addMacroScope(v___y_3116_, v___x_3203_, v___y_3122_);
v___x_3205_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3205_, 0, v___y_3108_);
lean_ctor_set(v___x_3205_, 1, v___x_3202_);
lean_ctor_set(v___x_3205_, 2, v___x_3204_);
lean_ctor_set(v___x_3205_, 3, v___y_3109_);
v___x_3206_ = l_Lean_Syntax_node3(v___y_3108_, v___x_3199_, v___y_3099_, v___x_3201_, v___x_3205_);
v___x_3207_ = l_Lean_Syntax_node4(v___y_3108_, v___x_3147_, v___y_3097_, v___x_3206_, v___x_3160_, v___y_3107_);
v___x_3208_ = l_Lean_Syntax_node5(v___y_3108_, v___x_3177_, v___x_3179_, v___x_3184_, v___x_3197_, v___x_3207_, v___y_3107_);
v___x_3209_ = l_Lean_Syntax_node2(v___y_3108_, v___y_3103_, v___x_3175_, v___x_3208_);
v___x_3210_ = l_Lean_Syntax_node3(v___y_3108_, v___y_3100_, v___y_3102_, v___x_3163_, v___x_3209_);
v_tag_3211_ = 0;
struct lean_results_1 _res = {v___x_3210_, v_tag_3211_};
return _res;
}
v___jp_3212_:
{
lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3229_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0));
v___x_3230_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
lean_inc_ref(v___y_3218_);
lean_inc_n(v___y_3221_, 4);
lean_inc_n(v___y_3215_, 20);
v___x_3231_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3231_, 0, v___y_3215_);
lean_ctor_set(v___x_3231_, 1, v___y_3221_);
lean_ctor_set(v___x_3231_, 2, v___y_3218_);
v___x_3232_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_3233_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3233_, 0, v___y_3215_);
lean_ctor_set(v___x_3233_, 1, v___x_3232_);
v___x_3234_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_3235_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3235_, 0, v___y_3215_);
lean_ctor_set(v___x_3235_, 1, v___x_3234_);
v___x_3236_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_3237_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
lean_inc_n(v___y_3226_, 3);
lean_inc_n(v_a_3228_, 3);
v___x_3238_ = l_Lean_addMacroScope(v_a_3228_, v___x_3237_, v___y_3226_);
v___x_3239_ = lean_box(0);
v___x_3240_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3));
lean_inc_n(v___y_3216_, 3);
v___x_3241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3241_, 0, v___x_3240_);
lean_ctor_set(v___x_3241_, 1, v___y_3216_);
v___x_3242_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3242_, 0, v___y_3215_);
lean_ctor_set(v___x_3242_, 1, v___x_3236_);
lean_ctor_set(v___x_3242_, 2, v___x_3238_);
lean_ctor_set(v___x_3242_, 3, v___x_3241_);
v___x_3243_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_3214_, 3);
lean_inc_ref_n(v___y_3213_, 7);
lean_inc_ref_n(v___y_3227_, 10);
v___x_3244_ = l_Lean_Name_mkStr4(v___y_3227_, v___y_3213_, v___y_3214_, v___x_3243_);
v___x_3245_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_3246_ = l_Lean_Name_mkStr4(v___y_3227_, v___y_3213_, v___y_3214_, v___x_3245_);
v___x_3247_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_3248_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3248_, 0, v___y_3215_);
lean_ctor_set(v___x_3248_, 1, v___x_3247_);
v___x_3249_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_3250_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_3251_ = lean_box(0);
v___x_3252_ = l_Lean_addMacroScope(v_a_3228_, v___x_3251_, v___y_3226_);
v___x_3253_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1));
v___x_3254_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_3255_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_3256_ = l_Lean_Name_mkStr3(v___y_3227_, v___y_3213_, v___x_3255_);
v___x_3257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3256_);
v___x_3258_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_3259_ = l_Lean_Name_mkStr3(v___y_3227_, v___x_3258_, v___x_3255_);
v___x_3260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3260_, 0, v___x_3259_);
v___x_3261_ = l_Lean_Name_mkStr2(v___y_3227_, v___x_3258_);
v___x_3262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3262_, 0, v___x_3261_);
v___x_3263_ = l_Lean_Name_mkStr2(v___y_3227_, v___y_3213_);
v___x_3264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3264_, 0, v___x_3263_);
v___x_3265_ = l_Lean_Name_mkStr1(v___y_3227_);
v___x_3266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3265_);
v___x_3267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3267_, 0, v___x_3266_);
lean_ctor_set(v___x_3267_, 1, v___y_3216_);
v___x_3268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3268_, 0, v___x_3264_);
lean_ctor_set(v___x_3268_, 1, v___x_3267_);
v___x_3269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3269_, 0, v___x_3262_);
lean_ctor_set(v___x_3269_, 1, v___x_3268_);
v___x_3270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3270_, 0, v___x_3260_);
lean_ctor_set(v___x_3270_, 1, v___x_3269_);
v___x_3271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3271_, 0, v___x_3257_);
lean_ctor_set(v___x_3271_, 1, v___x_3270_);
v___x_3272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3272_, 0, v___x_3254_);
lean_ctor_set(v___x_3272_, 1, v___x_3271_);
v___x_3273_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3273_, 0, v___y_3215_);
lean_ctor_set(v___x_3273_, 1, v___x_3250_);
lean_ctor_set(v___x_3273_, 2, v___x_3252_);
lean_ctor_set(v___x_3273_, 3, v___x_3272_);
v___x_3274_ = l_Lean_Syntax_node1(v___y_3215_, v___x_3249_, v___x_3273_);
v___x_3275_ = l_Lean_Syntax_node2(v___y_3215_, v___x_3246_, v___x_3248_, v___x_3274_);
v___x_3276_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_3277_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_3278_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3278_, 0, v___y_3215_);
lean_ctor_set(v___x_3278_, 1, v___x_3277_);
v___x_3279_ = l_Lean_Syntax_node1(v___y_3215_, v___x_3276_, v___x_3278_);
v___x_3280_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_3281_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3281_, 0, v___y_3215_);
lean_ctor_set(v___x_3281_, 1, v___x_3280_);
lean_inc(v___y_3225_);
v___x_3282_ = l_Lean_Syntax_node1(v___y_3215_, v___y_3221_, v___y_3225_);
lean_inc(v___x_3279_);
v___x_3283_ = l_Lean_Syntax_node3(v___y_3215_, v___y_3221_, v___x_3279_, v___x_3281_, v___x_3282_);
v___x_3284_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_3285_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3285_, 0, v___y_3215_);
lean_ctor_set(v___x_3285_, 1, v___x_3284_);
v___x_3286_ = l_Lean_Syntax_node3(v___y_3215_, v___x_3244_, v___x_3275_, v___x_3283_, v___x_3285_);
v___x_3287_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_3288_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3288_, 0, v___y_3215_);
lean_ctor_set(v___x_3288_, 1, v___x_3287_);
v___x_3289_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_3290_ = l_Lean_Name_mkStr4(v___y_3227_, v___y_3213_, v___y_3214_, v___x_3289_);
v___x_3291_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5);
v___x_3292_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6));
v___x_3293_ = l_Lean_addMacroScope(v_a_3228_, v___x_3292_, v___y_3226_);
v___x_3294_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8));
v___x_3295_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9));
v___x_3296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3296_, 0, v___x_3295_);
lean_ctor_set(v___x_3296_, 1, v___y_3216_);
v___x_3297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3297_, 0, v___x_3294_);
lean_ctor_set(v___x_3297_, 1, v___x_3296_);
v___x_3298_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3298_, 0, v___y_3215_);
lean_ctor_set(v___x_3298_, 1, v___x_3291_);
lean_ctor_set(v___x_3298_, 2, v___x_3293_);
lean_ctor_set(v___x_3298_, 3, v___x_3297_);
lean_inc(v___y_3224_);
v___x_3299_ = l_Lean_Syntax_node1(v___y_3215_, v___y_3221_, v___y_3224_);
lean_inc(v___x_3290_);
v___x_3300_ = l_Lean_Syntax_node2(v___y_3215_, v___x_3290_, v___x_3298_, v___x_3299_);
lean_inc_ref(v___x_3288_);
lean_inc_ref(v___x_3235_);
lean_inc(v___y_3219_);
lean_inc_ref(v___x_3231_);
v___x_3301_ = l_Lean_Syntax_node8(v___y_3215_, v___x_3230_, v___x_3231_, v___x_3233_, v___y_3219_, v___x_3235_, v___x_3242_, v___x_3286_, v___x_3288_, v___x_3300_);
v___x_3302_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_3303_ = l_Lean_Name_mkStr4(v___y_3227_, v___y_3213_, v___x_3255_, v___x_3302_);
v___x_3304_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_3305_ = l_Lean_Name_mkStr4(v___y_3227_, v___y_3213_, v___x_3255_, v___x_3304_);
if (lean_obj_tag(v_doc_x3f_3086_) == 1)
{
lean_object* v_val_3306_; lean_object* v___x_3307_; 
v_val_3306_ = lean_ctor_get(v_doc_x3f_3086_, 0);
lean_inc(v_val_3306_);
lean_dec_ref_known(v_doc_x3f_3086_, 1);
v___x_3307_ = l_Array_mkArray1___redArg(v_val_3306_);
v___y_3094_ = v___y_3213_;
v___y_3095_ = v___y_3217_;
v___y_3096_ = v___x_3280_;
v___y_3097_ = v___x_3288_;
v___y_3098_ = v___x_3229_;
v___y_3099_ = v___y_3219_;
v___y_3100_ = v___y_3221_;
v___y_3101_ = v___y_3222_;
v___y_3102_ = v___x_3301_;
v___y_3103_ = v___x_3303_;
v___y_3104_ = v___y_3214_;
v___y_3105_ = v___x_3305_;
v___y_3106_ = v___x_3255_;
v___y_3107_ = v___x_3231_;
v___y_3108_ = v___y_3215_;
v___y_3109_ = v___y_3216_;
v___y_3110_ = v___y_3218_;
v___y_3111_ = v___y_3220_;
v___y_3112_ = v___x_3235_;
v___y_3113_ = v___x_3253_;
v___y_3114_ = v___x_3239_;
v___y_3115_ = v___y_3223_;
v___y_3116_ = v_a_3228_;
v___y_3117_ = v___x_3279_;
v___y_3118_ = v___y_3224_;
v___y_3119_ = v___y_3225_;
v___y_3120_ = v___x_3290_;
v___y_3121_ = v___y_3227_;
v___y_3122_ = v___y_3226_;
v___y_3123_ = v___x_3307_;
goto v___jp_3093_;
}
else
{
lean_object* v___x_3308_; 
lean_dec(v_doc_x3f_3086_);
v___x_3308_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_3094_ = v___y_3213_;
v___y_3095_ = v___y_3217_;
v___y_3096_ = v___x_3280_;
v___y_3097_ = v___x_3288_;
v___y_3098_ = v___x_3229_;
v___y_3099_ = v___y_3219_;
v___y_3100_ = v___y_3221_;
v___y_3101_ = v___y_3222_;
v___y_3102_ = v___x_3301_;
v___y_3103_ = v___x_3303_;
v___y_3104_ = v___y_3214_;
v___y_3105_ = v___x_3305_;
v___y_3106_ = v___x_3255_;
v___y_3107_ = v___x_3231_;
v___y_3108_ = v___y_3215_;
v___y_3109_ = v___y_3216_;
v___y_3110_ = v___y_3218_;
v___y_3111_ = v___y_3220_;
v___y_3112_ = v___x_3235_;
v___y_3113_ = v___x_3253_;
v___y_3114_ = v___x_3239_;
v___y_3115_ = v___y_3223_;
v___y_3116_ = v_a_3228_;
v___y_3117_ = v___x_3279_;
v___y_3118_ = v___y_3224_;
v___y_3119_ = v___y_3225_;
v___y_3120_ = v___x_3290_;
v___y_3121_ = v___y_3227_;
v___y_3122_ = v___y_3226_;
v___y_3123_ = v___x_3308_;
goto v___jp_3093_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1___boxed(lean_object* v_tyName_3429_, lean_object* v_attr_3430_, lean_object* v_kind_3431_, lean_object* v_delTyName_3432_, lean_object* v_doc_x3f_3433_, lean_object* v_attrs_x3f_3434_, lean_object* v_nameStx_x3f_3435_, lean_object* v_cfg_3436_, lean_object* v_a_3437_, lean_object* v_a_3438_, lean_object* v_a_3439_){
_start:
{
lean_object* v_res_3440_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1(v_tyName_3429_, v_attr_3430_, v_kind_3431_, v_delTyName_3432_, v_doc_x3f_3433_, v_attrs_x3f_3434_, v_nameStx_x3f_3435_, v_cfg_3436_, v_a_3437_, v_a_3438_);
v_res_3440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3440_, 0, _res.v0);
}
lean_dec(v_a_3438_);
lean_dec_ref(v_a_3437_);
return v_res_3440_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__3(void){
_start:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3447_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__2));
v___x_3448_ = l_Lean_stringToMessageData(v___x_3447_);
return v___x_3448_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand(lean_object* v_stx_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_){
_start:
{
lean_object* v___x_3457_; uint8_t v___x_3458_; 
v___x_3457_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1));
lean_inc(v_stx_3453_);
v___x_3458_ = l_Lean_Syntax_isOfKind(v_stx_3453_, v___x_3457_);
if (v___x_3458_ == 0)
{
lean_object* v___x_3459_; lean_object* v___y_3460_; uint8_t v___y_3461_; 
v___x_3459_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_stx_3453_, v___x_3459_, v_a_3454_, v_a_3455_);
v___y_3460_ = _res.v0;
v___y_3461_ = _res.v1;
}
lean_dec(v_stx_3453_);
struct lean_results_1 _res = {v___y_3460_, v___y_3461_};
return _res;
}
else
{
lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v_kw_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v_cfg_3472_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3516_; lean_object* v___x_3527_; 
v___x_3462_ = l_Lake_instTypeNameLeanLibDecl;
v___x_3463_ = lean_unsigned_to_nat(0u);
v___x_3464_ = l_Lean_Syntax_getArg(v_stx_3453_, v___x_3463_);
v___x_3465_ = lean_unsigned_to_nat(1u);
v___x_3466_ = l_Lean_Syntax_getArg(v_stx_3453_, v___x_3465_);
v___x_3467_ = lean_unsigned_to_nat(2u);
v_kw_3468_ = l_Lean_Syntax_getArg(v_stx_3453_, v___x_3467_);
v___x_3469_ = lean_unsigned_to_nat(3u);
v___x_3470_ = l_Lean_Syntax_getArg(v_stx_3453_, v___x_3469_);
v___x_3471_ = lean_unsigned_to_nat(4u);
v_cfg_3472_ = l_Lean_Syntax_getArg(v_stx_3453_, v___x_3471_);
v___x_3527_ = l_Lean_Syntax_getOptional_x3f(v___x_3470_);
lean_dec(v___x_3470_);
if (!lean_is_scalar(v___x_3527_))
{
lean_object* v_val_3529_; lean_object* v___x_3531_; uint8_t v_isShared_3532_; uint8_t v_isSharedCheck_3536_; 
v_val_3529_ = lean_ctor_get(v___x_3527_, 0);
v_isSharedCheck_3536_ = !lean_is_exclusive(v___x_3527_);
if (v_isSharedCheck_3536_ == 0)
{
v___x_3531_ = v___x_3527_;
v_isShared_3532_ = v_isSharedCheck_3536_;
goto v_resetjp_3530_;
}
else
{
lean_inc(v_val_3529_);
lean_dec(v___x_3527_);
v___x_3531_ = lean_box(0);
v_isShared_3532_ = v_isSharedCheck_3536_;
goto v_resetjp_3530_;
}
v_resetjp_3530_:
{
lean_object* v___x_3534_; 
if (v_isShared_3532_ == 0)
{
v___x_3534_ = v___x_3531_;
goto v_reusejp_3533_;
}
else
{
lean_object* v_reuseFailAlloc_3535_; 
v_reuseFailAlloc_3535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3535_, 0, v_val_3529_);
v___x_3534_ = v_reuseFailAlloc_3535_;
goto v_reusejp_3533_;
}
v_reusejp_3533_:
{
v___y_3516_ = v___x_3534_;
goto v___jp_3515_;
}
}
}
else
{
lean_object* v___x_3528_; 
v___x_3528_ = lean_box(0);
v___y_3516_ = v___x_3528_;
goto v___jp_3515_;
}
v___jp_3473_:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___y_3480_; uint8_t v___y_3481_; 
v___x_3477_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__5));
v___x_3478_ = l_Lake_LeanLib_keyword;
v___x_3479_ = ((lean_object*)(l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_3454_);
v___y_3480_ = _res.v0;
v___y_3481_ = _res.v1;
}
if (v___y_3481_ == 0)
{
lean_object* v_fileName_3482_; lean_object* v_fileMap_3483_; lean_object* v_currRecDepth_3484_; lean_object* v_cmdPos_3485_; lean_object* v_macroStack_3486_; lean_object* v_quotContext_x3f_3487_; lean_object* v_currMacroScope_3488_; lean_object* v_snap_x3f_3489_; lean_object* v_cancelTk_x3f_3490_; uint8_t v_suppressElabErrors_3491_; uint8_t v_checkDeprecated_3492_; lean_object* v_ref_3493_; lean_object* v___x_3494_; lean_object* v___y_3495_; uint8_t v___y_3496_; 
v_fileName_3482_ = lean_ctor_get(v_a_3454_, 0);
v_fileMap_3483_ = lean_ctor_get(v_a_3454_, 1);
v_currRecDepth_3484_ = lean_ctor_get(v_a_3454_, 2);
v_cmdPos_3485_ = lean_ctor_get(v_a_3454_, 3);
v_macroStack_3486_ = lean_ctor_get(v_a_3454_, 4);
v_quotContext_x3f_3487_ = lean_ctor_get(v_a_3454_, 5);
v_currMacroScope_3488_ = lean_ctor_get(v_a_3454_, 6);
v_snap_x3f_3489_ = lean_ctor_get(v_a_3454_, 8);
v_cancelTk_x3f_3490_ = lean_ctor_get(v_a_3454_, 9);
v_suppressElabErrors_3491_ = lean_ctor_get_uint8(v_a_3454_, sizeof(void*)*10);
v_checkDeprecated_3492_ = lean_ctor_get_uint8(v_a_3454_, sizeof(void*)*10 + 1);
v_ref_3493_ = l_Lean_replaceRef(v_kw_3468_, v___y_3480_);
lean_dec(v___y_3480_);
lean_dec(v_kw_3468_);
lean_inc(v_cancelTk_x3f_3490_);
lean_inc(v_snap_x3f_3489_);
lean_inc(v_currMacroScope_3488_);
lean_inc(v_quotContext_x3f_3487_);
lean_inc(v_macroStack_3486_);
lean_inc(v_cmdPos_3485_);
lean_inc(v_currRecDepth_3484_);
lean_inc_ref(v_fileMap_3483_);
lean_inc_ref(v_fileName_3482_);
v___x_3494_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_3494_, 0, v_fileName_3482_);
lean_ctor_set(v___x_3494_, 1, v_fileMap_3483_);
lean_ctor_set(v___x_3494_, 2, v_currRecDepth_3484_);
lean_ctor_set(v___x_3494_, 3, v_cmdPos_3485_);
lean_ctor_set(v___x_3494_, 4, v_macroStack_3486_);
lean_ctor_set(v___x_3494_, 5, v_quotContext_x3f_3487_);
lean_ctor_set(v___x_3494_, 6, v_currMacroScope_3488_);
lean_ctor_set(v___x_3494_, 7, v_ref_3493_);
lean_ctor_set(v___x_3494_, 8, v_snap_x3f_3489_);
lean_ctor_set(v___x_3494_, 9, v_cancelTk_x3f_3490_);
lean_ctor_set_uint8(v___x_3494_, sizeof(void*)*10, v_suppressElabErrors_3491_);
lean_ctor_set_uint8(v___x_3494_, sizeof(void*)*10 + 1, v_checkDeprecated_3492_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1(v___x_3477_, v___x_3478_, v___x_3479_, v___x_3462_, v___y_3476_, v___y_3474_, v___y_3475_, v_cfg_3472_, v___x_3494_, v_a_3455_);
v___y_3495_ = _res.v0;
v___y_3496_ = _res.v1;
}
if (v___y_3496_ == 0)
{
lean_object* v___x_3497_; lean_object* v___y_3498_; uint8_t v___y_3499_; 
lean_inc(v___y_3495_);
v___x_3497_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_3497_, 0, v___y_3495_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_stx_3453_, v___y_3495_, v___x_3497_, v___x_3494_, v_a_3455_);
v___y_3498_ = _res.v0;
v___y_3499_ = _res.v1;
}
lean_dec_ref_known(v___x_3494_, 10);
struct lean_results_1 _res = {v___y_3498_, v___y_3499_};
return _res;
}
else
{
uint8_t v_tag_3500_; 
lean_dec_ref_known(v___x_3494_, 10);
lean_dec(v_stx_3453_);
v_tag_3500_ = 1;
struct lean_results_1 _res = {v___y_3495_, v_tag_3500_};
return _res;
}
}
else
{
uint8_t v_tag_3501_; 
lean_dec(v___y_3476_);
lean_dec(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec(v_cfg_3472_);
lean_dec(v_kw_3468_);
lean_dec(v_stx_3453_);
v_tag_3501_ = 1;
struct lean_results_1 _res = {v___y_3480_, v_tag_3501_};
return _res;
}
}
v___jp_3502_:
{
lean_object* v___x_3505_; 
v___x_3505_ = l_Lean_Syntax_getOptional_x3f(v___x_3464_);
lean_dec(v___x_3464_);
if (!lean_is_scalar(v___x_3505_))
{
lean_object* v_val_3507_; lean_object* v___x_3509_; uint8_t v_isShared_3510_; uint8_t v_isSharedCheck_3514_; 
v_val_3507_ = lean_ctor_get(v___x_3505_, 0);
v_isSharedCheck_3514_ = !lean_is_exclusive(v___x_3505_);
if (v_isSharedCheck_3514_ == 0)
{
v___x_3509_ = v___x_3505_;
v_isShared_3510_ = v_isSharedCheck_3514_;
goto v_resetjp_3508_;
}
else
{
lean_inc(v_val_3507_);
lean_dec(v___x_3505_);
v___x_3509_ = lean_box(0);
v_isShared_3510_ = v_isSharedCheck_3514_;
goto v_resetjp_3508_;
}
v_resetjp_3508_:
{
lean_object* v___x_3512_; 
if (v_isShared_3510_ == 0)
{
v___x_3512_ = v___x_3509_;
goto v_reusejp_3511_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v_val_3507_);
v___x_3512_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3511_;
}
v_reusejp_3511_:
{
v___y_3474_ = v___y_3504_;
v___y_3475_ = v___y_3503_;
v___y_3476_ = v___x_3512_;
goto v___jp_3473_;
}
}
}
else
{
lean_object* v___x_3506_; 
v___x_3506_ = lean_box(0);
v___y_3474_ = v___y_3504_;
v___y_3475_ = v___y_3503_;
v___y_3476_ = v___x_3506_;
goto v___jp_3473_;
}
}
v___jp_3515_:
{
lean_object* v___x_3517_; 
v___x_3517_ = l_Lean_Syntax_getOptional_x3f(v___x_3466_);
lean_dec(v___x_3466_);
if (!lean_is_scalar(v___x_3517_))
{
lean_object* v_val_3519_; lean_object* v___x_3521_; uint8_t v_isShared_3522_; uint8_t v_isSharedCheck_3526_; 
v_val_3519_ = lean_ctor_get(v___x_3517_, 0);
v_isSharedCheck_3526_ = !lean_is_exclusive(v___x_3517_);
if (v_isSharedCheck_3526_ == 0)
{
v___x_3521_ = v___x_3517_;
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
else
{
lean_inc(v_val_3519_);
lean_dec(v___x_3517_);
v___x_3521_ = lean_box(0);
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
v_resetjp_3520_:
{
lean_object* v___x_3524_; 
if (v_isShared_3522_ == 0)
{
v___x_3524_ = v___x_3521_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_val_3519_);
v___x_3524_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
v___y_3503_ = v___y_3516_;
v___y_3504_ = v___x_3524_;
goto v___jp_3502_;
}
}
}
else
{
lean_object* v___x_3518_; 
v___x_3518_ = lean_box(0);
v___y_3503_ = v___y_3516_;
v___y_3504_ = v___x_3518_;
goto v___jp_3502_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___boxed(lean_object* v_stx_3537_, lean_object* v_a_3538_, lean_object* v_a_3539_, lean_object* v_a_3540_){
_start:
{
lean_object* v_res_3541_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand(v_stx_3537_, v_a_3538_, v_a_3539_);
v_res_3541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3541_, 0, _res.v0);
}
lean_dec(v_a_3539_);
lean_dec_ref(v_a_3538_);
return v_res_3541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0(lean_object* v_00_u03b1_3542_, lean_object* v_ref_3543_, lean_object* v_msg_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_ref_3543_, v_msg_3544_, v___y_3545_, v___y_3546_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___boxed(lean_object* v_00_u03b1_3550_, lean_object* v_ref_3551_, lean_object* v_msg_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_){
_start:
{
lean_object* v_res_3556_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0(v_00_u03b1_3550_, v_ref_3551_, v_msg_3552_, v___y_3553_, v___y_3554_);
v_res_3556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3556_, 0, _res.v0);
}
lean_dec(v___y_3554_);
lean_dec_ref(v___y_3553_);
lean_dec(v_ref_3551_);
return v_res_3556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3(lean_object* v_val_3557_, uint8_t v_canonical_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_){
_start:
{
return l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_val_3557_, v_canonical_3558_, v___y_3559_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___boxed(lean_object* v_val_3564_, lean_object* v_canonical_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_){
_start:
{
uint8_t v_canonical_boxed_3569_; lean_object* v_res_3570_; 
v_canonical_boxed_3569_ = lean_unbox(v_canonical_3565_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3(v_val_3564_, v_canonical_boxed_3569_, v___y_3566_, v___y_3567_);
v_res_3570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3570_, 0, _res.v0);
}
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
return v_res_3570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4(lean_object* v___y_3571_, lean_object* v___y_3572_){
_start:
{
return l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v___y_3572_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___boxed(lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_){
_start:
{
lean_object* v_res_3579_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4(v___y_3576_, v___y_3577_);
v_res_3579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3579_, 0, _res.v0);
}
lean_dec(v___y_3577_);
lean_dec_ref(v___y_3576_);
return v_res_3579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1(lean_object* v_msgData_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___redArg(v_msgData_3580_, v___y_3582_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_){
_start:
{
lean_object* v_res_3590_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__1(v_msgData_3586_, v___y_3587_, v___y_3588_);
v_res_3590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3590_, 0, _res.v0);
}
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
return v_res_3590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0(lean_object* v_00_u03b1_3591_, lean_object* v_msg_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___redArg(v_msg_3592_, v___y_3593_, v___y_3594_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3598_, lean_object* v_msg_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_){
_start:
{
lean_object* v_res_3603_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0(v_00_u03b1_3598_, v_msg_3599_, v___y_3600_, v___y_3601_);
v_res_3603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3603_, 0, _res.v0);
}
lean_dec(v___y_3601_);
lean_dec_ref(v___y_3600_);
return v_res_3603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2(lean_object* v_msgData_3604_, lean_object* v_macroStack_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___redArg(v_msgData_3604_, v_macroStack_3605_, v___y_3607_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_3611_, lean_object* v_macroStack_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_){
_start:
{
lean_object* v_res_3616_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0_spec__0_spec__2(v_msgData_3611_, v_macroStack_3612_, v___y_3613_, v___y_3614_);
v_res_3616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3616_, 0, _res.v0);
}
lean_dec(v___y_3614_);
lean_dec_ref(v___y_3613_);
return v_res_3616_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1(){
_start:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3622_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_3623_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___closed__1));
v___x_3624_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___closed__1));
v___x_3625_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3622_, v___x_3623_, v___x_3624_, v___x_3625_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___boxed(lean_object* v_a_3628_){
_start:
{
lean_object* v_res_3629_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1();
v_res_3629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3629_, 0, _res.v0);
}
return v_res_3629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0_spec__0(lean_object* v_tyName_3630_, lean_object* v_id_3631_, lean_object* v_ty_3632_, lean_object* v_config_3633_, lean_object* v_a_3634_, lean_object* v_a_3635_){
_start:
{
lean_object* v___y_3638_; lean_object* v___y_3639_; lean_object* v___y_3640_; lean_object* v___y_3641_; lean_object* v___y_3642_; lean_object* v___y_3643_; lean_object* v___y_3679_; lean_object* v___y_3680_; lean_object* v___y_3681_; lean_object* v___y_3682_; lean_object* v___y_3683_; lean_object* v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v___x_3707_; lean_object* v_whereInfo_3709_; lean_object* v_fs_3710_; lean_object* v_wds_x3f_3711_; lean_object* v___y_3712_; lean_object* v___y_3713_; lean_object* v___x_3732_; uint8_t v___x_3733_; 
v___x_3707_ = l_Lake_LeanExeConfig_instConfigInfo;
v___x_3732_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4));
lean_inc(v_config_3633_);
v___x_3733_ = l_Lean_Syntax_isOfKind(v_config_3633_, v___x_3732_);
if (v___x_3733_ == 0)
{
lean_object* v___x_3734_; lean_object* v___y_3735_; uint8_t v___y_3736_; 
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3734_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3734_, v_a_3634_, v_a_3635_);
v___y_3735_ = _res.v0;
v___y_3736_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3735_, v___y_3736_};
return _res;
}
else
{
lean_object* v___x_3737_; lean_object* v___x_3738_; uint8_t v___x_3739_; 
v___x_3737_ = lean_unsigned_to_nat(0u);
v___x_3738_ = l_Lean_Syntax_getArg(v_config_3633_, v___x_3737_);
lean_inc(v___x_3738_);
v___x_3739_ = l_Lean_Syntax_matchesNull(v___x_3738_, v___x_3737_);
if (v___x_3739_ == 0)
{
lean_object* v___x_3740_; uint8_t v___x_3741_; 
v___x_3740_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3738_);
v___x_3741_ = l_Lean_Syntax_matchesNull(v___x_3738_, v___x_3740_);
if (v___x_3741_ == 0)
{
lean_object* v___x_3742_; lean_object* v___y_3743_; uint8_t v___y_3744_; 
lean_dec(v___x_3738_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3742_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3742_, v_a_3634_, v_a_3635_);
v___y_3743_ = _res.v0;
v___y_3744_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3743_, v___y_3744_};
return _res;
}
else
{
lean_object* v___x_3745_; lean_object* v___x_3746_; uint8_t v___x_3747_; 
v___x_3745_ = l_Lean_Syntax_getArg(v___x_3738_, v___x_3737_);
lean_dec(v___x_3738_);
v___x_3746_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8));
lean_inc(v___x_3745_);
v___x_3747_ = l_Lean_Syntax_isOfKind(v___x_3745_, v___x_3746_);
if (v___x_3747_ == 0)
{
lean_object* v___x_3748_; uint8_t v___x_3749_; 
v___x_3748_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10));
lean_inc(v___x_3745_);
v___x_3749_ = l_Lean_Syntax_isOfKind(v___x_3745_, v___x_3748_);
if (v___x_3749_ == 0)
{
lean_object* v___x_3750_; lean_object* v___y_3751_; uint8_t v___y_3752_; 
lean_dec(v___x_3745_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3750_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3750_, v_a_3634_, v_a_3635_);
v___y_3751_ = _res.v0;
v___y_3752_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3751_, v___y_3752_};
return _res;
}
else
{
lean_object* v___x_3753_; lean_object* v___x_3754_; uint8_t v___x_3755_; 
v___x_3753_ = l_Lean_Syntax_getArg(v___x_3745_, v___x_3737_);
v___x_3754_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12));
lean_inc(v___x_3753_);
v___x_3755_ = l_Lean_Syntax_isOfKind(v___x_3753_, v___x_3754_);
if (v___x_3755_ == 0)
{
lean_object* v___x_3756_; lean_object* v___y_3757_; uint8_t v___y_3758_; 
lean_dec(v___x_3753_);
lean_dec(v___x_3745_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3756_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3756_, v_a_3634_, v_a_3635_);
v___y_3757_ = _res.v0;
v___y_3758_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3757_, v___y_3758_};
return _res;
}
else
{
lean_object* v___x_3759_; lean_object* v___x_3760_; uint8_t v___x_3761_; 
v___x_3759_ = l_Lean_Syntax_getArg(v___x_3753_, v___x_3740_);
v___x_3760_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_3759_);
v___x_3761_ = l_Lean_Syntax_isOfKind(v___x_3759_, v___x_3760_);
if (v___x_3761_ == 0)
{
lean_object* v___x_3762_; lean_object* v___y_3763_; uint8_t v___y_3764_; 
lean_dec(v___x_3759_);
lean_dec(v___x_3753_);
lean_dec(v___x_3745_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3762_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3762_, v_a_3634_, v_a_3635_);
v___y_3763_ = _res.v0;
v___y_3764_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3763_, v___y_3764_};
return _res;
}
else
{
lean_object* v_tk_3765_; lean_object* v___x_3766_; lean_object* v_wds_x3f_3768_; lean_object* v___y_3769_; lean_object* v___y_3770_; lean_object* v___x_3774_; uint8_t v___x_3775_; 
v_tk_3765_ = l_Lean_Syntax_getArg(v___x_3753_, v___x_3737_);
lean_dec(v___x_3753_);
v___x_3766_ = l_Lean_Syntax_getArg(v___x_3759_, v___x_3737_);
lean_dec(v___x_3759_);
v___x_3774_ = l_Lean_Syntax_getArg(v___x_3745_, v___x_3740_);
lean_dec(v___x_3745_);
v___x_3775_ = l_Lean_Syntax_isNone(v___x_3774_);
if (v___x_3775_ == 0)
{
uint8_t v___x_3776_; 
lean_inc(v___x_3774_);
v___x_3776_ = l_Lean_Syntax_matchesNull(v___x_3774_, v___x_3740_);
if (v___x_3776_ == 0)
{
lean_object* v___x_3777_; lean_object* v___y_3778_; uint8_t v___y_3779_; 
lean_dec(v___x_3774_);
lean_dec(v___x_3766_);
lean_dec(v_tk_3765_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3777_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3777_, v_a_3634_, v_a_3635_);
v___y_3778_ = _res.v0;
v___y_3779_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3778_, v___y_3779_};
return _res;
}
else
{
lean_object* v_wds_x3f_3780_; lean_object* v___x_3781_; uint8_t v___x_3782_; 
v_wds_x3f_3780_ = l_Lean_Syntax_getArg(v___x_3774_, v___x_3737_);
lean_dec(v___x_3774_);
v___x_3781_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_3780_);
v___x_3782_ = l_Lean_Syntax_isOfKind(v_wds_x3f_3780_, v___x_3781_);
if (v___x_3782_ == 0)
{
lean_object* v___x_3783_; lean_object* v___y_3784_; uint8_t v___y_3785_; 
lean_dec(v_wds_x3f_3780_);
lean_dec(v___x_3766_);
lean_dec(v_tk_3765_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3783_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3783_, v_a_3634_, v_a_3635_);
v___y_3784_ = _res.v0;
v___y_3785_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3784_, v___y_3785_};
return _res;
}
else
{
lean_object* v___x_3786_; 
lean_dec(v_config_3633_);
v___x_3786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3786_, 0, v_wds_x3f_3780_);
v_wds_x3f_3768_ = v___x_3786_;
v___y_3769_ = v_a_3634_;
v___y_3770_ = v_a_3635_;
goto v___jp_3767_;
}
}
}
else
{
lean_object* v___x_3787_; 
lean_dec(v___x_3774_);
lean_dec(v_config_3633_);
v___x_3787_ = lean_box(0);
v_wds_x3f_3768_ = v___x_3787_;
v___y_3769_ = v_a_3634_;
v___y_3770_ = v_a_3635_;
goto v___jp_3767_;
}
v___jp_3767_:
{
lean_object* v_fs_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; 
v_fs_3771_ = l_Lean_Syntax_getArgs(v___x_3766_);
lean_dec(v___x_3766_);
v___x_3772_ = l_Lean_Syntax_getHeadInfo(v_tk_3765_);
lean_dec(v_tk_3765_);
v___x_3773_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_3771_);
lean_dec_ref(v_fs_3771_);
v_whereInfo_3709_ = v___x_3772_;
v_fs_3710_ = v___x_3773_;
v_wds_x3f_3711_ = v_wds_x3f_3768_;
v___y_3712_ = v___y_3769_;
v___y_3713_ = v___y_3770_;
goto v___jp_3708_;
}
}
}
}
}
else
{
lean_object* v___x_3788_; lean_object* v___x_3789_; uint8_t v___x_3790_; 
v___x_3788_ = l_Lean_Syntax_getArg(v___x_3745_, v___x_3740_);
v___x_3789_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_3788_);
v___x_3790_ = l_Lean_Syntax_isOfKind(v___x_3788_, v___x_3789_);
if (v___x_3790_ == 0)
{
lean_object* v___x_3791_; lean_object* v___y_3792_; uint8_t v___y_3793_; 
lean_dec(v___x_3788_);
lean_dec(v___x_3745_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3791_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3791_, v_a_3634_, v_a_3635_);
v___y_3792_ = _res.v0;
v___y_3793_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3792_, v___y_3793_};
return _res;
}
else
{
lean_object* v_tk_3794_; lean_object* v___x_3795_; lean_object* v_wds_x3f_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___x_3803_; lean_object* v___x_3804_; uint8_t v___x_3805_; 
v_tk_3794_ = l_Lean_Syntax_getArg(v___x_3745_, v___x_3737_);
v___x_3795_ = l_Lean_Syntax_getArg(v___x_3788_, v___x_3737_);
lean_dec(v___x_3788_);
v___x_3803_ = lean_unsigned_to_nat(2u);
v___x_3804_ = l_Lean_Syntax_getArg(v___x_3745_, v___x_3803_);
lean_dec(v___x_3745_);
v___x_3805_ = l_Lean_Syntax_isNone(v___x_3804_);
if (v___x_3805_ == 0)
{
uint8_t v___x_3806_; 
lean_inc(v___x_3804_);
v___x_3806_ = l_Lean_Syntax_matchesNull(v___x_3804_, v___x_3740_);
if (v___x_3806_ == 0)
{
lean_object* v___x_3807_; lean_object* v___y_3808_; uint8_t v___y_3809_; 
lean_dec(v___x_3804_);
lean_dec(v___x_3795_);
lean_dec(v_tk_3794_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3807_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3807_, v_a_3634_, v_a_3635_);
v___y_3808_ = _res.v0;
v___y_3809_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3808_, v___y_3809_};
return _res;
}
else
{
lean_object* v_wds_x3f_3810_; lean_object* v___x_3811_; uint8_t v___x_3812_; 
v_wds_x3f_3810_ = l_Lean_Syntax_getArg(v___x_3804_, v___x_3737_);
lean_dec(v___x_3804_);
v___x_3811_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_3810_);
v___x_3812_ = l_Lean_Syntax_isOfKind(v_wds_x3f_3810_, v___x_3811_);
if (v___x_3812_ == 0)
{
lean_object* v___x_3813_; lean_object* v___y_3814_; uint8_t v___y_3815_; 
lean_dec(v_wds_x3f_3810_);
lean_dec(v___x_3795_);
lean_dec(v_tk_3794_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
lean_dec(v_tyName_3630_);
v___x_3813_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_3633_, v___x_3813_, v_a_3634_, v_a_3635_);
v___y_3814_ = _res.v0;
v___y_3815_ = _res.v1;
}
lean_dec(v_config_3633_);
struct lean_results_1 _res = {v___y_3814_, v___y_3815_};
return _res;
}
else
{
lean_object* v___x_3816_; 
lean_dec(v_config_3633_);
v___x_3816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3816_, 0, v_wds_x3f_3810_);
v_wds_x3f_3797_ = v___x_3816_;
v___y_3798_ = v_a_3634_;
v___y_3799_ = v_a_3635_;
goto v___jp_3796_;
}
}
}
else
{
lean_object* v___x_3817_; 
lean_dec(v___x_3804_);
lean_dec(v_config_3633_);
v___x_3817_ = lean_box(0);
v_wds_x3f_3797_ = v___x_3817_;
v___y_3798_ = v_a_3634_;
v___y_3799_ = v_a_3635_;
goto v___jp_3796_;
}
v___jp_3796_:
{
lean_object* v_fs_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; 
v_fs_3800_ = l_Lean_Syntax_getArgs(v___x_3795_);
lean_dec(v___x_3795_);
v___x_3801_ = l_Lean_Syntax_getHeadInfo(v_tk_3794_);
lean_dec(v_tk_3794_);
v___x_3802_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_3800_);
lean_dec_ref(v_fs_3800_);
v_whereInfo_3709_ = v___x_3801_;
v_fs_3710_ = v___x_3802_;
v_wds_x3f_3711_ = v_wds_x3f_3797_;
v___y_3712_ = v___y_3798_;
v___y_3713_ = v___y_3799_;
goto v___jp_3708_;
}
}
}
}
}
else
{
lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; 
lean_dec(v___x_3738_);
lean_dec(v_config_3633_);
v___x_3818_ = lean_box(2);
v___x_3819_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_3820_ = lean_box(0);
v_whereInfo_3709_ = v___x_3818_;
v_fs_3710_ = v___x_3819_;
v_wds_x3f_3711_ = v___x_3820_;
v___y_3712_ = v_a_3634_;
v___y_3713_ = v_a_3635_;
goto v___jp_3708_;
}
}
v___jp_3637_:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; uint8_t v_tag_3677_; 
v___x_3644_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_3641_, 5);
lean_inc_ref_n(v___y_3643_, 6);
lean_inc_ref_n(v___y_3639_, 6);
v___x_3645_ = l_Lean_Name_mkStr4(v___y_3639_, v___y_3643_, v___y_3641_, v___x_3644_);
v___x_3646_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_3647_ = l_Lean_Name_mkStr4(v___y_3639_, v___y_3643_, v___y_3641_, v___x_3646_);
v___x_3648_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_3649_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_3642_, 8);
v___x_3650_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3650_, 0, v___y_3642_);
lean_ctor_set(v___x_3650_, 1, v___x_3648_);
lean_ctor_set(v___x_3650_, 2, v___x_3649_);
lean_inc_ref_n(v___x_3650_, 8);
v___x_3651_ = l_Lean_Syntax_node7(v___y_3642_, v___x_3647_, v___x_3650_, v___x_3650_, v___x_3650_, v___x_3650_, v___x_3650_, v___x_3650_, v___x_3650_);
v___x_3652_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_3653_ = l_Lean_Name_mkStr4(v___y_3639_, v___y_3643_, v___y_3641_, v___x_3652_);
v___x_3654_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_3655_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3655_, 0, v___y_3642_);
lean_ctor_set(v___x_3655_, 1, v___x_3654_);
v___x_3656_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_3657_ = l_Lean_Name_mkStr4(v___y_3639_, v___y_3643_, v___y_3641_, v___x_3656_);
v___x_3658_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
lean_inc_n(v___y_3640_, 2);
v___x_3659_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3659_, 0, v___y_3640_);
lean_ctor_set(v___x_3659_, 1, v___x_3648_);
lean_ctor_set(v___x_3659_, 2, v___x_3658_);
v___x_3660_ = lean_unsigned_to_nat(2u);
v___x_3661_ = lean_mk_empty_array_with_capacity(v___x_3660_);
v___x_3662_ = lean_array_push(v___x_3661_, v_id_3631_);
v___x_3663_ = lean_array_push(v___x_3662_, v___x_3659_);
v___x_3664_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3664_, 0, v___y_3640_);
lean_ctor_set(v___x_3664_, 1, v___x_3657_);
lean_ctor_set(v___x_3664_, 2, v___x_3663_);
v___x_3665_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_3666_ = l_Lean_Name_mkStr4(v___y_3639_, v___y_3643_, v___y_3641_, v___x_3665_);
v___x_3667_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_3668_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
v___x_3669_ = l_Lean_Name_mkStr4(v___y_3639_, v___y_3643_, v___x_3667_, v___x_3668_);
v___x_3670_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_3671_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3671_, 0, v___y_3642_);
lean_ctor_set(v___x_3671_, 1, v___x_3670_);
v___x_3672_ = l_Lean_Syntax_node2(v___y_3642_, v___x_3669_, v___x_3671_, v_ty_3632_);
v___x_3673_ = l_Lean_Syntax_node1(v___y_3642_, v___x_3648_, v___x_3672_);
v___x_3674_ = l_Lean_Syntax_node2(v___y_3642_, v___x_3666_, v___x_3650_, v___x_3673_);
v___x_3675_ = l_Lean_Syntax_node5(v___y_3642_, v___x_3653_, v___x_3655_, v___x_3664_, v___x_3674_, v___y_3638_, v___x_3650_);
v___x_3676_ = l_Lean_Syntax_node2(v___y_3642_, v___x_3645_, v___x_3651_, v___x_3675_);
v_tag_3677_ = 0;
struct lean_results_1 _res = {v___x_3676_, v_tag_3677_};
return _res;
}
v___jp_3678_:
{
lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___y_3696_; uint8_t v___y_3697_; 
v___x_3688_ = l_Lean_mkOptionalNode(v___y_3687_);
v___x_3689_ = lean_unsigned_to_nat(3u);
v___x_3690_ = lean_mk_empty_array_with_capacity(v___x_3689_);
v___x_3691_ = lean_array_push(v___x_3690_, v___y_3682_);
v___x_3692_ = lean_array_push(v___x_3691_, v___y_3680_);
v___x_3693_ = lean_array_push(v___x_3692_, v___x_3688_);
v___x_3694_ = lean_box(2);
lean_inc(v___y_3686_);
v___x_3695_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3695_, 0, v___x_3694_);
lean_ctor_set(v___x_3695_, 1, v___y_3686_);
lean_ctor_set(v___x_3695_, 2, v___x_3693_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_3684_);
v___y_3696_ = _res.v0;
v___y_3697_ = _res.v1;
}
if (v___y_3697_ == 0)
{
uint8_t v___x_3698_; lean_object* v___x_3699_; lean_object* v___y_3700_; uint8_t v___y_3701_; 
v___x_3698_ = 0;
v___x_3699_ = l_Lean_SourceInfo_fromRef(v___y_3696_, v___x_3698_);
lean_dec(v___y_3696_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_3684_);
v___y_3700_ = _res.v0;
v___y_3701_ = _res.v1;
}
if (v___y_3701_ == 0)
{
lean_object* v_quotContext_x3f_3702_; 
lean_dec(v___y_3700_);
v_quotContext_x3f_3702_ = lean_ctor_get(v___y_3684_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3702_))
{
v___y_3638_ = v___x_3695_;
v___y_3639_ = v___y_3679_;
v___y_3640_ = v___x_3694_;
v___y_3641_ = v___y_3681_;
v___y_3642_ = v___x_3699_;
v___y_3643_ = v___y_3685_;
goto v___jp_3637_;
}
else
{
lean_object* v___y_3703_; uint8_t v___y_3704_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v___y_3683_);
v___y_3703_ = _res.v0;
v___y_3704_ = _res.v1;
}
lean_dec(v___y_3703_);
v___y_3638_ = v___x_3695_;
v___y_3639_ = v___y_3679_;
v___y_3640_ = v___x_3694_;
v___y_3641_ = v___y_3681_;
v___y_3642_ = v___x_3699_;
v___y_3643_ = v___y_3685_;
goto v___jp_3637_;
}
}
else
{
uint8_t v_tag_3705_; 
lean_dec(v___x_3699_);
lean_dec_ref_known(v___x_3695_, 3);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
v_tag_3705_ = 1;
struct lean_results_1 _res = {v___y_3700_, v_tag_3705_};
return _res;
}
}
else
{
uint8_t v_tag_3706_; 
lean_dec_ref_known(v___x_3695_, 3);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
v_tag_3706_ = 1;
struct lean_results_1 _res = {v___y_3696_, v_tag_3706_};
return _res;
}
}
v___jp_3708_:
{
lean_object* v_fieldMap_3714_; lean_object* v___x_3715_; lean_object* v_whereTk_3716_; lean_object* v___y_3717_; uint8_t v___y_3718_; 
v_fieldMap_3714_ = lean_ctor_get(v___x_3707_, 1);
v___x_3715_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0));
v_whereTk_3716_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_whereTk_3716_, 0, v_whereInfo_3709_);
lean_ctor_set(v_whereTk_3716_, 1, v___x_3715_);
{
struct lean_results_1 _res = l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(v_tyName_3630_, v_fieldMap_3714_, v_fs_3710_, v___y_3712_, v___y_3713_);
v___y_3717_ = _res.v0;
v___y_3718_ = _res.v1;
}
lean_dec_ref(v_fs_3710_);
if (v___y_3718_ == 0)
{
lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; 
v___x_3719_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_3720_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_3721_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_3722_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2));
if (!lean_is_scalar(v_wds_x3f_3711_))
{
lean_object* v_val_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3731_; 
v_val_3724_ = lean_ctor_get(v_wds_x3f_3711_, 0);
v_isSharedCheck_3731_ = !lean_is_exclusive(v_wds_x3f_3711_);
if (v_isSharedCheck_3731_ == 0)
{
v___x_3726_ = v_wds_x3f_3711_;
v_isShared_3727_ = v_isSharedCheck_3731_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_val_3724_);
lean_dec(v_wds_x3f_3711_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3731_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v___x_3729_; 
if (v_isShared_3727_ == 0)
{
v___x_3729_ = v___x_3726_;
goto v_reusejp_3728_;
}
else
{
lean_object* v_reuseFailAlloc_3730_; 
v_reuseFailAlloc_3730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3730_, 0, v_val_3724_);
v___x_3729_ = v_reuseFailAlloc_3730_;
goto v_reusejp_3728_;
}
v_reusejp_3728_:
{
v___y_3679_ = v___x_3719_;
v___y_3680_ = v___y_3717_;
v___y_3681_ = v___x_3721_;
v___y_3682_ = v_whereTk_3716_;
v___y_3683_ = v___y_3713_;
v___y_3684_ = v___y_3712_;
v___y_3685_ = v___x_3720_;
v___y_3686_ = v___x_3722_;
v___y_3687_ = v___x_3729_;
goto v___jp_3678_;
}
}
}
else
{
lean_object* v___x_3723_; 
v___x_3723_ = lean_box(0);
v___y_3679_ = v___x_3719_;
v___y_3680_ = v___y_3717_;
v___y_3681_ = v___x_3721_;
v___y_3682_ = v_whereTk_3716_;
v___y_3683_ = v___y_3713_;
v___y_3684_ = v___y_3712_;
v___y_3685_ = v___x_3720_;
v___y_3686_ = v___x_3722_;
v___y_3687_ = v___x_3723_;
goto v___jp_3678_;
}
}
else
{
lean_dec_ref_known(v_whereTk_3716_, 2);
lean_dec(v_wds_x3f_3711_);
lean_dec(v_ty_3632_);
lean_dec(v_id_3631_);
struct lean_results_1 _res = {v___y_3717_, v___y_3718_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0_spec__0___boxed(lean_object* v_tyName_3821_, lean_object* v_id_3822_, lean_object* v_ty_3823_, lean_object* v_config_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_){
_start:
{
lean_object* v_res_3828_; 
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0_spec__0(v_tyName_3821_, v_id_3822_, v_ty_3823_, v_config_3824_, v_a_3825_, v_a_3826_);
v_res_3828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3828_, 0, _res.v0);
}
lean_dec(v_a_3826_);
lean_dec_ref(v_a_3825_);
return v_res_3828_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0(lean_object* v_tyName_3829_, lean_object* v_attr_3830_, lean_object* v_kind_3831_, lean_object* v_delTyName_3832_, lean_object* v_doc_x3f_3833_, lean_object* v_attrs_x3f_3834_, lean_object* v_nameStx_x3f_3835_, lean_object* v_cfg_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_){
_start:
{
lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___y_3847_; lean_object* v___y_3848_; lean_object* v___y_3849_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3960_; lean_object* v___y_3961_; lean_object* v___y_3962_; lean_object* v___y_3963_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3971_; lean_object* v___y_3972_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v_a_3975_; lean_object* v___y_4056_; uint8_t v___y_4057_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_3837_);
v___y_4056_ = _res.v0;
v___y_4057_ = _res.v1;
}
if (v___y_4057_ == 0)
{
uint8_t v___x_4058_; lean_object* v___y_4060_; lean_object* v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; lean_object* v___y_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; lean_object* v___y_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4102_; lean_object* v___y_4103_; lean_object* v___y_4104_; lean_object* v___y_4105_; lean_object* v___y_4106_; lean_object* v___y_4107_; lean_object* v___y_4108_; lean_object* v_a_4109_; lean_object* v___x_4135_; lean_object* v___y_4136_; uint8_t v___y_4137_; 
v___x_4058_ = 0;
v___x_4135_ = l_Lean_SourceInfo_fromRef(v___y_4056_, v___x_4058_);
lean_dec(v___y_4056_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3837_);
v___y_4136_ = _res.v0;
v___y_4137_ = _res.v1;
}
if (v___y_4137_ == 0)
{
lean_object* v_quotContext_x3f_4138_; lean_object* v_a_4140_; 
v_quotContext_x3f_4138_ = lean_ctor_get(v_a_3837_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4138_))
{
lean_object* v_val_4173_; 
v_val_4173_ = lean_ctor_get(v_quotContext_x3f_4138_, 0);
lean_inc(v_val_4173_);
v_a_4140_ = v_val_4173_;
goto v___jp_4139_;
}
else
{
lean_object* v___y_4171_; uint8_t v___y_4172_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3838_);
v___y_4171_ = _res.v0;
v___y_4172_ = _res.v1;
}
v_a_4140_ = v___y_4171_;
goto v___jp_4139_;
}
v___jp_4139_:
{
lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___y_4146_; uint8_t v___y_4147_; 
v___x_4141_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18);
v___x_4142_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19));
v___x_4143_ = l_Lean_addMacroScope(v_a_4140_, v___x_4142_, v___y_4136_);
v___x_4144_ = lean_box(0);
v___x_4145_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4145_, 0, v___x_4135_);
lean_ctor_set(v___x_4145_, 1, v___x_4141_);
lean_ctor_set(v___x_4145_, 2, v___x_4143_);
lean_ctor_set(v___x_4145_, 3, v___x_4144_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v_nameStx_x3f_3835_, v_a_3837_, v_a_3838_);
v___y_4146_ = _res.v0;
v___y_4147_ = _res.v1;
}
if (v___y_4147_ == 0)
{
lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___y_4154_; uint8_t v___y_4155_; 
v___x_4148_ = l_Lean_TSyntax_getId(v___y_4146_);
lean_inc(v___y_4146_);
v___x_4149_ = l_Lake_Name_quoteFrom(v___y_4146_, v___x_4148_, v___x_4058_);
v___x_4150_ = lean_unsigned_to_nat(1u);
v___x_4151_ = lean_mk_empty_array_with_capacity(v___x_4150_);
lean_inc(v___x_4149_);
v___x_4152_ = lean_array_push(v___x_4151_, v___x_4149_);
lean_inc(v_tyName_3829_);
v___x_4153_ = l_Lean_Syntax_mkCApp(v_tyName_3829_, v___x_4152_);
lean_inc(v_cfg_3836_);
lean_inc_ref(v___x_4145_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0_spec__0(v_tyName_3829_, v___x_4145_, v___x_4153_, v_cfg_3836_, v_a_3837_, v_a_3838_);
v___y_4154_ = _res.v0;
v___y_4155_ = _res.v1;
}
if (v___y_4155_ == 0)
{
lean_object* v___x_4156_; lean_object* v___y_4157_; uint8_t v___y_4158_; 
lean_inc(v___y_4154_);
v___x_4156_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_4156_, 0, v___y_4154_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_cfg_3836_, v___y_4154_, v___x_4156_, v_a_3837_, v_a_3838_);
v___y_4157_ = _res.v0;
v___y_4158_ = _res.v1;
}
if (v___y_4158_ == 0)
{
lean_object* v___y_4159_; uint8_t v___y_4160_; 
lean_dec(v___y_4157_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_attr_3830_, v___x_4058_, v_a_3837_);
v___y_4159_ = _res.v0;
v___y_4160_ = _res.v1;
}
if (v___y_4160_ == 0)
{
lean_object* v___y_4161_; uint8_t v___y_4162_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_3837_, v_a_3838_);
v___y_4161_ = _res.v0;
v___y_4162_ = _res.v1;
}
if (v___y_4162_ == 0)
{
lean_object* v___y_4163_; uint8_t v___y_4164_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3837_);
v___y_4163_ = _res.v0;
v___y_4164_ = _res.v1;
}
if (v___y_4164_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_4138_))
{
lean_object* v_val_4167_; 
v_val_4167_ = lean_ctor_get(v_quotContext_x3f_4138_, 0);
lean_inc(v_val_4167_);
v___y_4102_ = v___y_4146_;
v___y_4103_ = v___x_4144_;
v___y_4104_ = v___x_4145_;
v___y_4105_ = v___y_4163_;
v___y_4106_ = v___x_4149_;
v___y_4107_ = v___y_4159_;
v___y_4108_ = v___y_4161_;
v_a_4109_ = v_val_4167_;
goto v___jp_4101_;
}
else
{
lean_object* v___y_4165_; uint8_t v___y_4166_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3838_);
v___y_4165_ = _res.v0;
v___y_4166_ = _res.v1;
}
v___y_4102_ = v___y_4146_;
v___y_4103_ = v___x_4144_;
v___y_4104_ = v___x_4145_;
v___y_4105_ = v___y_4163_;
v___y_4106_ = v___x_4149_;
v___y_4107_ = v___y_4159_;
v___y_4108_ = v___y_4161_;
v_a_4109_ = v___y_4165_;
goto v___jp_4101_;
}
}
else
{
uint8_t v_tag_4168_; 
lean_dec(v___y_4161_);
lean_dec(v___y_4159_);
lean_dec(v___x_4149_);
lean_dec(v___y_4146_);
lean_dec_ref_known(v___x_4145_, 4);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
v_tag_4168_ = 1;
struct lean_results_1 _res = {v___y_4163_, v_tag_4168_};
return _res;
}
}
else
{
uint8_t v_tag_4169_; 
lean_dec(v___y_4159_);
lean_dec(v___x_4149_);
lean_dec(v___y_4146_);
lean_dec_ref_known(v___x_4145_, 4);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
v_tag_4169_ = 1;
struct lean_results_1 _res = {v___y_4161_, v_tag_4169_};
return _res;
}
}
else
{
lean_dec(v___x_4149_);
lean_dec(v___y_4146_);
lean_dec_ref_known(v___x_4145_, 4);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
struct lean_results_1 _res = {v___y_4159_, v___y_4160_};
return _res;
}
}
else
{
uint8_t v_tag_4170_; 
lean_dec(v___x_4149_);
lean_dec(v___y_4146_);
lean_dec_ref_known(v___x_4145_, 4);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
lean_dec(v_attr_3830_);
v_tag_4170_ = 1;
struct lean_results_1 _res = {v___y_4157_, v_tag_4170_};
return _res;
}
}
else
{
lean_dec(v___x_4149_);
lean_dec(v___y_4146_);
lean_dec_ref_known(v___x_4145_, 4);
lean_dec(v_cfg_3836_);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
lean_dec(v_attr_3830_);
struct lean_results_1 _res = {v___y_4154_, v___y_4155_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_4145_, 4);
lean_dec(v_cfg_3836_);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
lean_dec(v_attr_3830_);
lean_dec(v_tyName_3829_);
struct lean_results_1 _res = {v___y_4146_, v___y_4147_};
return _res;
}
}
}
else
{
uint8_t v_tag_4174_; 
lean_dec(v___x_4135_);
lean_dec(v_cfg_3836_);
lean_dec(v_nameStx_x3f_3835_);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
lean_dec(v_attr_3830_);
lean_dec(v_tyName_3829_);
v_tag_4174_ = 1;
struct lean_results_1 _res = {v___y_4136_, v_tag_4174_};
return _res;
}
v___jp_4059_:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___y_4085_; uint8_t v___y_4086_; 
lean_inc_ref(v___y_4061_);
lean_inc(v___y_4064_);
lean_inc_n(v___y_4060_, 3);
v___x_4075_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4075_, 0, v___y_4060_);
lean_ctor_set(v___x_4075_, 1, v___y_4064_);
lean_ctor_set(v___x_4075_, 2, v___y_4061_);
lean_inc_ref(v___x_4075_);
v___x_4076_ = l_Lean_Syntax_node1(v___y_4060_, v___y_4074_, v___x_4075_);
v___x_4077_ = l_Lean_Syntax_node2(v___y_4060_, v___y_4073_, v___y_4065_, v___x_4075_);
v___x_4078_ = l_Lean_Syntax_node2(v___y_4060_, v___y_4062_, v___x_4076_, v___x_4077_);
v___x_4079_ = lean_unsigned_to_nat(2u);
v___x_4080_ = lean_mk_empty_array_with_capacity(v___x_4079_);
v___x_4081_ = lean_array_push(v___x_4080_, v___y_4067_);
v___x_4082_ = lean_array_push(v___x_4081_, v___x_4078_);
v___x_4083_ = l_Lake_DSL_expandAttrs(v_attrs_x3f_3834_);
v___x_4084_ = l_Array_append___redArg(v___x_4082_, v___x_4083_);
lean_dec_ref(v___x_4083_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_delTyName_3832_, v___x_4058_, v_a_3837_);
v___y_4085_ = _res.v0;
v___y_4086_ = _res.v1;
}
if (v___y_4086_ == 0)
{
lean_object* v___y_4087_; uint8_t v___y_4088_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_3837_);
v___y_4087_ = _res.v0;
v___y_4088_ = _res.v1;
}
if (v___y_4088_ == 0)
{
lean_object* v___x_4089_; lean_object* v___y_4090_; uint8_t v___y_4091_; 
v___x_4089_ = l_Lake_Name_quoteFrom(v___y_4087_, v_kind_3831_, v___x_4058_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_3837_, v_a_3838_);
v___y_4090_ = _res.v0;
v___y_4091_ = _res.v1;
}
if (v___y_4091_ == 0)
{
lean_object* v___y_4092_; uint8_t v___y_4093_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3837_);
v___y_4092_ = _res.v0;
v___y_4093_ = _res.v1;
}
if (v___y_4093_ == 0)
{
lean_object* v_quotContext_x3f_4094_; 
v_quotContext_x3f_4094_ = lean_ctor_get(v_a_3837_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4094_))
{
lean_object* v_val_4097_; 
v_val_4097_ = lean_ctor_get(v_quotContext_x3f_4094_, 0);
lean_inc(v_val_4097_);
v___y_3960_ = v___y_4090_;
v___y_3961_ = v___y_4061_;
v___y_3962_ = v___y_4092_;
v___y_3963_ = v___y_4063_;
v___y_3964_ = v___x_4084_;
v___y_3965_ = v___y_4064_;
v___y_3966_ = v___y_4066_;
v___y_3967_ = v___x_4079_;
v___y_3968_ = v___y_4068_;
v___y_3969_ = v___y_4069_;
v___y_3970_ = v___y_4070_;
v___y_3971_ = v___x_4089_;
v___y_3972_ = v___y_4071_;
v___y_3973_ = v___y_4072_;
v___y_3974_ = v___y_4085_;
v_a_3975_ = v_val_4097_;
goto v___jp_3959_;
}
else
{
lean_object* v___y_4095_; uint8_t v___y_4096_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3838_);
v___y_4095_ = _res.v0;
v___y_4096_ = _res.v1;
}
v___y_3960_ = v___y_4090_;
v___y_3961_ = v___y_4061_;
v___y_3962_ = v___y_4092_;
v___y_3963_ = v___y_4063_;
v___y_3964_ = v___x_4084_;
v___y_3965_ = v___y_4064_;
v___y_3966_ = v___y_4066_;
v___y_3967_ = v___x_4079_;
v___y_3968_ = v___y_4068_;
v___y_3969_ = v___y_4069_;
v___y_3970_ = v___y_4070_;
v___y_3971_ = v___x_4089_;
v___y_3972_ = v___y_4071_;
v___y_3973_ = v___y_4072_;
v___y_3974_ = v___y_4085_;
v_a_3975_ = v___y_4095_;
goto v___jp_3959_;
}
}
else
{
uint8_t v_tag_4098_; 
lean_dec(v___y_4090_);
lean_dec(v___x_4089_);
lean_dec(v___y_4085_);
lean_dec_ref(v___x_4084_);
lean_dec(v___y_4072_);
lean_dec(v___y_4066_);
lean_dec(v___y_4063_);
lean_dec(v_doc_x3f_3833_);
v_tag_4098_ = 1;
struct lean_results_1 _res = {v___y_4092_, v_tag_4098_};
return _res;
}
}
else
{
uint8_t v_tag_4099_; 
lean_dec(v___x_4089_);
lean_dec(v___y_4085_);
lean_dec_ref(v___x_4084_);
lean_dec(v___y_4072_);
lean_dec(v___y_4066_);
lean_dec(v___y_4063_);
lean_dec(v_doc_x3f_3833_);
v_tag_4099_ = 1;
struct lean_results_1 _res = {v___y_4090_, v_tag_4099_};
return _res;
}
}
else
{
uint8_t v_tag_4100_; 
lean_dec(v___y_4085_);
lean_dec_ref(v___x_4084_);
lean_dec(v___y_4072_);
lean_dec(v___y_4066_);
lean_dec(v___y_4063_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_kind_3831_);
v_tag_4100_ = 1;
struct lean_results_1 _res = {v___y_4087_, v_tag_4100_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4084_);
lean_dec(v___y_4072_);
lean_dec(v___y_4066_);
lean_dec(v___y_4063_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_kind_3831_);
struct lean_results_1 _res = {v___y_4085_, v___y_4086_};
return _res;
}
}
v___jp_4101_:
{
lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___y_4126_; uint8_t v___y_4127_; 
v___x_4110_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_4111_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_4112_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_4113_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14));
v___x_4114_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15));
v___x_4115_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_4116_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_4108_, 4);
v___x_4117_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4117_, 0, v___y_4108_);
lean_ctor_set(v___x_4117_, 1, v___x_4115_);
lean_ctor_set(v___x_4117_, 2, v___x_4116_);
lean_inc_ref(v___x_4117_);
v___x_4118_ = l_Lean_Syntax_node1(v___y_4108_, v___x_4114_, v___x_4117_);
v___x_4119_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16));
v___x_4120_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_4121_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
v___x_4122_ = l_Lean_addMacroScope(v_a_4109_, v___x_4121_, v___y_4105_);
lean_inc(v___y_4103_);
v___x_4123_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4123_, 0, v___y_4108_);
lean_ctor_set(v___x_4123_, 1, v___x_4120_);
lean_ctor_set(v___x_4123_, 2, v___x_4122_);
lean_ctor_set(v___x_4123_, 3, v___y_4103_);
v___x_4124_ = l_Lean_Syntax_node2(v___y_4108_, v___x_4119_, v___x_4123_, v___x_4117_);
v___x_4125_ = l_Lean_Syntax_node2(v___y_4108_, v___x_4113_, v___x_4118_, v___x_4124_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_3837_, v_a_3838_);
v___y_4126_ = _res.v0;
v___y_4127_ = _res.v1;
}
if (v___y_4127_ == 0)
{
lean_object* v___y_4128_; uint8_t v___y_4129_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_3837_);
v___y_4128_ = _res.v0;
v___y_4129_ = _res.v1;
}
if (v___y_4129_ == 0)
{
lean_object* v_quotContext_x3f_4130_; 
lean_dec(v___y_4128_);
v_quotContext_x3f_4130_ = lean_ctor_get(v_a_3837_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4130_))
{
v___y_4060_ = v___y_4126_;
v___y_4061_ = v___x_4116_;
v___y_4062_ = v___x_4113_;
v___y_4063_ = v___y_4102_;
v___y_4064_ = v___x_4115_;
v___y_4065_ = v___y_4107_;
v___y_4066_ = v___y_4106_;
v___y_4067_ = v___x_4125_;
v___y_4068_ = v___x_4112_;
v___y_4069_ = v___x_4110_;
v___y_4070_ = v___x_4111_;
v___y_4071_ = v___y_4103_;
v___y_4072_ = v___y_4104_;
v___y_4073_ = v___x_4119_;
v___y_4074_ = v___x_4114_;
goto v___jp_4059_;
}
else
{
lean_object* v___y_4131_; uint8_t v___y_4132_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_3838_);
v___y_4131_ = _res.v0;
v___y_4132_ = _res.v1;
}
lean_dec(v___y_4131_);
v___y_4060_ = v___y_4126_;
v___y_4061_ = v___x_4116_;
v___y_4062_ = v___x_4113_;
v___y_4063_ = v___y_4102_;
v___y_4064_ = v___x_4115_;
v___y_4065_ = v___y_4107_;
v___y_4066_ = v___y_4106_;
v___y_4067_ = v___x_4125_;
v___y_4068_ = v___x_4112_;
v___y_4069_ = v___x_4110_;
v___y_4070_ = v___x_4111_;
v___y_4071_ = v___y_4103_;
v___y_4072_ = v___y_4104_;
v___y_4073_ = v___x_4119_;
v___y_4074_ = v___x_4114_;
goto v___jp_4059_;
}
}
else
{
uint8_t v_tag_4133_; 
lean_dec(v___y_4126_);
lean_dec(v___x_4125_);
lean_dec(v___y_4107_);
lean_dec(v___y_4106_);
lean_dec(v___y_4104_);
lean_dec(v___y_4102_);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
v_tag_4133_ = 1;
struct lean_results_1 _res = {v___y_4128_, v_tag_4133_};
return _res;
}
}
else
{
uint8_t v_tag_4134_; 
lean_dec(v___x_4125_);
lean_dec(v___y_4107_);
lean_dec(v___y_4106_);
lean_dec(v___y_4104_);
lean_dec(v___y_4102_);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
v_tag_4134_ = 1;
struct lean_results_1 _res = {v___y_4126_, v_tag_4134_};
return _res;
}
}
}
else
{
uint8_t v_tag_4175_; 
lean_dec(v_cfg_3836_);
lean_dec(v_nameStx_x3f_3835_);
lean_dec(v_attrs_x3f_3834_);
lean_dec(v_doc_x3f_3833_);
lean_dec(v_delTyName_3832_);
lean_dec(v_kind_3831_);
lean_dec(v_attr_3830_);
lean_dec(v_tyName_3829_);
v_tag_4175_ = 1;
struct lean_results_1 _res = {v___y_4056_, v_tag_4175_};
return _res;
}
v___jp_3840_:
{
lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; uint8_t v_tag_3958_; 
lean_inc_ref_n(v___y_3855_, 2);
v___x_3871_ = l_Array_append___redArg(v___y_3855_, v___y_3870_);
lean_dec_ref(v___y_3870_);
lean_inc_n(v___y_3845_, 8);
lean_inc_n(v___y_3854_, 32);
v___x_3872_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3872_, 0, v___y_3854_);
lean_ctor_set(v___x_3872_, 1, v___y_3845_);
lean_ctor_set(v___x_3872_, 2, v___x_3871_);
lean_inc_n(v___y_3848_, 19);
lean_inc(v___y_3868_);
v___x_3873_ = l_Lean_Syntax_node7(v___y_3854_, v___y_3868_, v___x_3872_, v___y_3848_, v___y_3848_, v___y_3848_, v___y_3848_, v___y_3848_, v___y_3848_);
v___x_3874_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_3847_, 4);
lean_inc_ref_n(v___y_3862_, 9);
lean_inc_ref_n(v___y_3861_, 9);
v___x_3875_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3847_, v___x_3874_);
v___x_3876_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3876_, 0, v___y_3854_);
lean_ctor_set(v___x_3876_, 1, v___x_3874_);
v___x_3877_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_3878_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3847_, v___x_3877_);
v___x_3879_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_3880_ = lean_box(2);
v___x_3881_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3881_, 0, v___x_3880_);
lean_ctor_set(v___x_3881_, 1, v___y_3845_);
lean_ctor_set(v___x_3881_, 2, v___x_3879_);
v___x_3882_ = lean_mk_empty_array_with_capacity(v___y_3846_);
lean_inc(v___y_3856_);
v___x_3883_ = lean_array_push(v___x_3882_, v___y_3856_);
v___x_3884_ = lean_array_push(v___x_3883_, v___x_3881_);
lean_inc(v___x_3878_);
v___x_3885_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3885_, 0, v___x_3880_);
lean_ctor_set(v___x_3885_, 1, v___x_3878_);
lean_ctor_set(v___x_3885_, 2, v___x_3884_);
v___x_3886_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_3887_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3847_, v___x_3886_);
v___x_3888_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
lean_inc_ref_n(v___y_3860_, 3);
v___x_3889_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3860_, v___x_3888_);
lean_inc(v___y_3849_);
lean_inc(v___x_3889_);
v___x_3890_ = l_Lean_Syntax_node2(v___y_3854_, v___x_3889_, v___y_3849_, v___y_3869_);
v___x_3891_ = l_Lean_Syntax_node1(v___y_3854_, v___y_3845_, v___x_3890_);
lean_inc(v___x_3887_);
v___x_3892_ = l_Lean_Syntax_node2(v___y_3854_, v___x_3887_, v___y_3848_, v___x_3891_);
v___x_3893_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58));
v___x_3894_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3847_, v___x_3893_);
v___x_3895_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1);
v___x_3896_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2));
lean_inc_ref(v___y_3858_);
lean_inc_ref_n(v___y_3841_, 2);
v___x_3897_ = l_Lean_Name_mkStr3(v___y_3841_, v___y_3858_, v___x_3896_);
lean_inc_n(v___y_3842_, 3);
lean_inc(v___x_3897_);
lean_inc_n(v___y_3857_, 3);
v___x_3898_ = l_Lean_addMacroScope(v___y_3857_, v___x_3897_, v___y_3842_);
lean_inc_n(v___y_3863_, 2);
v___x_3899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3899_, 0, v___x_3897_);
lean_ctor_set(v___x_3899_, 1, v___y_3863_);
lean_inc_n(v___y_3851_, 4);
v___x_3900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3900_, 0, v___x_3899_);
lean_ctor_set(v___x_3900_, 1, v___y_3851_);
v___x_3901_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3901_, 0, v___y_3854_);
lean_ctor_set(v___x_3901_, 1, v___x_3895_);
lean_ctor_set(v___x_3901_, 2, v___x_3898_);
lean_ctor_set(v___x_3901_, 3, v___x_3900_);
v___x_3902_ = l_Lean_Syntax_node4(v___y_3854_, v___y_3845_, v___y_3853_, v___y_3859_, v___y_3864_, v___y_3866_);
v___x_3903_ = l_Lean_Syntax_node2(v___y_3854_, v___y_3850_, v___x_3901_, v___x_3902_);
v___x_3904_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60));
v___x_3905_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61));
v___x_3906_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___x_3904_, v___x_3905_);
v___x_3907_ = l_Lean_Syntax_node2(v___y_3854_, v___x_3906_, v___y_3848_, v___y_3848_);
lean_inc(v___x_3907_);
lean_inc(v___y_3867_);
lean_inc(v___x_3894_);
v___x_3908_ = l_Lean_Syntax_node4(v___y_3854_, v___x_3894_, v___y_3867_, v___x_3903_, v___x_3907_, v___y_3848_);
v___x_3909_ = l_Lean_Syntax_node4(v___y_3854_, v___x_3875_, v___x_3876_, v___x_3885_, v___x_3892_, v___x_3908_);
lean_inc(v___y_3852_);
v___x_3910_ = l_Lean_Syntax_node2(v___y_3854_, v___y_3852_, v___x_3873_, v___x_3909_);
v___x_3911_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
v___x_3912_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3860_, v___x_3911_);
v___x_3913_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_3914_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3914_, 0, v___y_3854_);
lean_ctor_set(v___x_3914_, 1, v___x_3913_);
lean_inc_ref(v___y_3844_);
v___x_3915_ = l_Lean_Syntax_SepArray_ofElems(v___y_3844_, v___y_3843_);
lean_dec_ref(v___y_3843_);
v___x_3916_ = l_Array_append___redArg(v___y_3855_, v___x_3915_);
lean_dec_ref(v___x_3915_);
v___x_3917_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3917_, 0, v___y_3854_);
lean_ctor_set(v___x_3917_, 1, v___y_3845_);
lean_ctor_set(v___x_3917_, 2, v___x_3916_);
v___x_3918_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_3919_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3919_, 0, v___y_3854_);
lean_ctor_set(v___x_3919_, 1, v___x_3918_);
v___x_3920_ = l_Lean_Syntax_node3(v___y_3854_, v___x_3912_, v___x_3914_, v___x_3917_, v___x_3919_);
v___x_3921_ = l_Lean_Syntax_node1(v___y_3854_, v___y_3845_, v___x_3920_);
v___x_3922_ = l_Lean_Syntax_node7(v___y_3854_, v___y_3868_, v___y_3848_, v___x_3921_, v___y_3848_, v___y_3848_, v___y_3848_, v___y_3848_, v___y_3848_);
v___x_3923_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_3924_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3847_, v___x_3923_);
v___x_3925_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_3926_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3926_, 0, v___y_3854_);
lean_ctor_set(v___x_3926_, 1, v___x_3925_);
v___x_3927_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_3928_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
v___x_3929_ = l_Lean_addMacroScope(v___y_3857_, v___x_3928_, v___y_3842_);
v___x_3930_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3930_, 0, v___y_3854_);
lean_ctor_set(v___x_3930_, 1, v___x_3927_);
lean_ctor_set(v___x_3930_, 2, v___x_3929_);
lean_ctor_set(v___x_3930_, 3, v___y_3851_);
v___x_3931_ = l_Lean_Syntax_node2(v___y_3854_, v___x_3878_, v___x_3930_, v___y_3848_);
v___x_3932_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5));
v___x_3933_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_3934_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_3935_ = l_Lean_addMacroScope(v___y_3857_, v___x_3934_, v___y_3842_);
v___x_3936_ = l_Lean_Name_mkStr2(v___y_3841_, v___x_3932_);
lean_inc(v___x_3936_);
v___x_3937_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3937_, 0, v___x_3936_);
lean_ctor_set(v___x_3937_, 1, v___y_3863_);
v___x_3938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3938_, 0, v___x_3936_);
v___x_3939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3939_, 0, v___x_3938_);
lean_ctor_set(v___x_3939_, 1, v___y_3851_);
v___x_3940_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3940_, 0, v___x_3937_);
lean_ctor_set(v___x_3940_, 1, v___x_3939_);
v___x_3941_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3941_, 0, v___y_3854_);
lean_ctor_set(v___x_3941_, 1, v___x_3933_);
lean_ctor_set(v___x_3941_, 2, v___x_3935_);
lean_ctor_set(v___x_3941_, 3, v___x_3940_);
v___x_3942_ = l_Lean_Syntax_node2(v___y_3854_, v___x_3889_, v___y_3849_, v___x_3941_);
v___x_3943_ = l_Lean_Syntax_node1(v___y_3854_, v___y_3845_, v___x_3942_);
v___x_3944_ = l_Lean_Syntax_node2(v___y_3854_, v___x_3887_, v___y_3848_, v___x_3943_);
v___x_3945_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_3946_ = l_Lean_Name_mkStr4(v___y_3861_, v___y_3862_, v___y_3860_, v___x_3945_);
v___x_3947_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_3948_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3948_, 0, v___y_3854_);
lean_ctor_set(v___x_3948_, 1, v___x_3947_);
v___x_3949_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_3950_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_3951_ = l_Lean_addMacroScope(v___y_3857_, v___x_3950_, v___y_3842_);
v___x_3952_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3952_, 0, v___y_3854_);
lean_ctor_set(v___x_3952_, 1, v___x_3949_);
lean_ctor_set(v___x_3952_, 2, v___x_3951_);
lean_ctor_set(v___x_3952_, 3, v___y_3851_);
v___x_3953_ = l_Lean_Syntax_node3(v___y_3854_, v___x_3946_, v___y_3856_, v___x_3948_, v___x_3952_);
v___x_3954_ = l_Lean_Syntax_node4(v___y_3854_, v___x_3894_, v___y_3867_, v___x_3953_, v___x_3907_, v___y_3848_);
v___x_3955_ = l_Lean_Syntax_node5(v___y_3854_, v___x_3924_, v___x_3926_, v___x_3931_, v___x_3944_, v___x_3954_, v___y_3848_);
v___x_3956_ = l_Lean_Syntax_node2(v___y_3854_, v___y_3852_, v___x_3922_, v___x_3955_);
v___x_3957_ = l_Lean_Syntax_node3(v___y_3854_, v___y_3845_, v___y_3865_, v___x_3910_, v___x_3956_);
v_tag_3958_ = 0;
struct lean_results_1 _res = {v___x_3957_, v_tag_3958_};
return _res;
}
v___jp_3959_:
{
lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; 
v___x_3976_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0));
v___x_3977_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
lean_inc_ref(v___y_3961_);
lean_inc_n(v___y_3965_, 4);
lean_inc_n(v___y_3960_, 20);
v___x_3978_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3978_, 0, v___y_3960_);
lean_ctor_set(v___x_3978_, 1, v___y_3965_);
lean_ctor_set(v___x_3978_, 2, v___y_3961_);
v___x_3979_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_3980_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3980_, 0, v___y_3960_);
lean_ctor_set(v___x_3980_, 1, v___x_3979_);
v___x_3981_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_3982_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3982_, 0, v___y_3960_);
lean_ctor_set(v___x_3982_, 1, v___x_3981_);
v___x_3983_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_3984_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
lean_inc_n(v___y_3962_, 3);
lean_inc_n(v_a_3975_, 3);
v___x_3985_ = l_Lean_addMacroScope(v_a_3975_, v___x_3984_, v___y_3962_);
v___x_3986_ = lean_box(0);
v___x_3987_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3));
lean_inc_n(v___y_3972_, 3);
v___x_3988_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3987_);
lean_ctor_set(v___x_3988_, 1, v___y_3972_);
v___x_3989_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3989_, 0, v___y_3960_);
lean_ctor_set(v___x_3989_, 1, v___x_3983_);
lean_ctor_set(v___x_3989_, 2, v___x_3985_);
lean_ctor_set(v___x_3989_, 3, v___x_3988_);
v___x_3990_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_3968_, 3);
lean_inc_ref_n(v___y_3970_, 7);
lean_inc_ref_n(v___y_3969_, 10);
v___x_3991_ = l_Lean_Name_mkStr4(v___y_3969_, v___y_3970_, v___y_3968_, v___x_3990_);
v___x_3992_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_3993_ = l_Lean_Name_mkStr4(v___y_3969_, v___y_3970_, v___y_3968_, v___x_3992_);
v___x_3994_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_3995_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3995_, 0, v___y_3960_);
lean_ctor_set(v___x_3995_, 1, v___x_3994_);
v___x_3996_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_3997_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_3998_ = lean_box(0);
v___x_3999_ = l_Lean_addMacroScope(v_a_3975_, v___x_3998_, v___y_3962_);
v___x_4000_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1));
v___x_4001_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_4002_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_4003_ = l_Lean_Name_mkStr3(v___y_3969_, v___y_3970_, v___x_4002_);
v___x_4004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4004_, 0, v___x_4003_);
v___x_4005_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_4006_ = l_Lean_Name_mkStr3(v___y_3969_, v___x_4005_, v___x_4002_);
v___x_4007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4007_, 0, v___x_4006_);
v___x_4008_ = l_Lean_Name_mkStr2(v___y_3969_, v___x_4005_);
v___x_4009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4009_, 0, v___x_4008_);
v___x_4010_ = l_Lean_Name_mkStr2(v___y_3969_, v___y_3970_);
v___x_4011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4011_, 0, v___x_4010_);
v___x_4012_ = l_Lean_Name_mkStr1(v___y_3969_);
v___x_4013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4013_, 0, v___x_4012_);
v___x_4014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4014_, 0, v___x_4013_);
lean_ctor_set(v___x_4014_, 1, v___y_3972_);
v___x_4015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4015_, 0, v___x_4011_);
lean_ctor_set(v___x_4015_, 1, v___x_4014_);
v___x_4016_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4016_, 0, v___x_4009_);
lean_ctor_set(v___x_4016_, 1, v___x_4015_);
v___x_4017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4017_, 0, v___x_4007_);
lean_ctor_set(v___x_4017_, 1, v___x_4016_);
v___x_4018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4018_, 0, v___x_4004_);
lean_ctor_set(v___x_4018_, 1, v___x_4017_);
v___x_4019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4001_);
lean_ctor_set(v___x_4019_, 1, v___x_4018_);
v___x_4020_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4020_, 0, v___y_3960_);
lean_ctor_set(v___x_4020_, 1, v___x_3997_);
lean_ctor_set(v___x_4020_, 2, v___x_3999_);
lean_ctor_set(v___x_4020_, 3, v___x_4019_);
v___x_4021_ = l_Lean_Syntax_node1(v___y_3960_, v___x_3996_, v___x_4020_);
v___x_4022_ = l_Lean_Syntax_node2(v___y_3960_, v___x_3993_, v___x_3995_, v___x_4021_);
v___x_4023_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_4024_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_4025_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4025_, 0, v___y_3960_);
lean_ctor_set(v___x_4025_, 1, v___x_4024_);
v___x_4026_ = l_Lean_Syntax_node1(v___y_3960_, v___x_4023_, v___x_4025_);
v___x_4027_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_4028_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4028_, 0, v___y_3960_);
lean_ctor_set(v___x_4028_, 1, v___x_4027_);
lean_inc(v___y_3966_);
v___x_4029_ = l_Lean_Syntax_node1(v___y_3960_, v___y_3965_, v___y_3966_);
lean_inc(v___x_4026_);
v___x_4030_ = l_Lean_Syntax_node3(v___y_3960_, v___y_3965_, v___x_4026_, v___x_4028_, v___x_4029_);
v___x_4031_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_4032_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4032_, 0, v___y_3960_);
lean_ctor_set(v___x_4032_, 1, v___x_4031_);
v___x_4033_ = l_Lean_Syntax_node3(v___y_3960_, v___x_3991_, v___x_4022_, v___x_4030_, v___x_4032_);
v___x_4034_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_4035_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4035_, 0, v___y_3960_);
lean_ctor_set(v___x_4035_, 1, v___x_4034_);
v___x_4036_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_4037_ = l_Lean_Name_mkStr4(v___y_3969_, v___y_3970_, v___y_3968_, v___x_4036_);
v___x_4038_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5);
v___x_4039_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6));
v___x_4040_ = l_Lean_addMacroScope(v_a_3975_, v___x_4039_, v___y_3962_);
v___x_4041_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8));
v___x_4042_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9));
v___x_4043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4042_);
lean_ctor_set(v___x_4043_, 1, v___y_3972_);
v___x_4044_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4044_, 0, v___x_4041_);
lean_ctor_set(v___x_4044_, 1, v___x_4043_);
v___x_4045_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4045_, 0, v___y_3960_);
lean_ctor_set(v___x_4045_, 1, v___x_4038_);
lean_ctor_set(v___x_4045_, 2, v___x_4040_);
lean_ctor_set(v___x_4045_, 3, v___x_4044_);
lean_inc(v___y_3971_);
v___x_4046_ = l_Lean_Syntax_node1(v___y_3960_, v___y_3965_, v___y_3971_);
lean_inc(v___x_4037_);
v___x_4047_ = l_Lean_Syntax_node2(v___y_3960_, v___x_4037_, v___x_4045_, v___x_4046_);
lean_inc_ref(v___x_4035_);
lean_inc_ref(v___x_3982_);
lean_inc(v___y_3963_);
lean_inc_ref(v___x_3978_);
v___x_4048_ = l_Lean_Syntax_node8(v___y_3960_, v___x_3977_, v___x_3978_, v___x_3980_, v___y_3963_, v___x_3982_, v___x_3989_, v___x_4033_, v___x_4035_, v___x_4047_);
v___x_4049_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_4050_ = l_Lean_Name_mkStr4(v___y_3969_, v___y_3970_, v___x_4002_, v___x_4049_);
v___x_4051_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_4052_ = l_Lean_Name_mkStr4(v___y_3969_, v___y_3970_, v___x_4002_, v___x_4051_);
if (lean_obj_tag(v_doc_x3f_3833_) == 1)
{
lean_object* v_val_4053_; lean_object* v___x_4054_; 
v_val_4053_ = lean_ctor_get(v_doc_x3f_3833_, 0);
lean_inc(v_val_4053_);
lean_dec_ref_known(v_doc_x3f_3833_, 1);
v___x_4054_ = l_Array_mkArray1___redArg(v_val_4053_);
v___y_3841_ = v___x_3976_;
v___y_3842_ = v___y_3962_;
v___y_3843_ = v___y_3964_;
v___y_3844_ = v___x_4027_;
v___y_3845_ = v___y_3965_;
v___y_3846_ = v___y_3967_;
v___y_3847_ = v___x_4002_;
v___y_3848_ = v___x_3978_;
v___y_3849_ = v___x_3982_;
v___y_3850_ = v___x_4037_;
v___y_3851_ = v___y_3972_;
v___y_3852_ = v___x_4050_;
v___y_3853_ = v___x_4026_;
v___y_3854_ = v___y_3960_;
v___y_3855_ = v___y_3961_;
v___y_3856_ = v___y_3963_;
v___y_3857_ = v_a_3975_;
v___y_3858_ = v___x_4000_;
v___y_3859_ = v___y_3966_;
v___y_3860_ = v___y_3968_;
v___y_3861_ = v___y_3969_;
v___y_3862_ = v___y_3970_;
v___y_3863_ = v___x_3986_;
v___y_3864_ = v___y_3971_;
v___y_3865_ = v___x_4048_;
v___y_3866_ = v___y_3973_;
v___y_3867_ = v___x_4035_;
v___y_3868_ = v___x_4052_;
v___y_3869_ = v___y_3974_;
v___y_3870_ = v___x_4054_;
goto v___jp_3840_;
}
else
{
lean_object* v___x_4055_; 
lean_dec(v_doc_x3f_3833_);
v___x_4055_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_3841_ = v___x_3976_;
v___y_3842_ = v___y_3962_;
v___y_3843_ = v___y_3964_;
v___y_3844_ = v___x_4027_;
v___y_3845_ = v___y_3965_;
v___y_3846_ = v___y_3967_;
v___y_3847_ = v___x_4002_;
v___y_3848_ = v___x_3978_;
v___y_3849_ = v___x_3982_;
v___y_3850_ = v___x_4037_;
v___y_3851_ = v___y_3972_;
v___y_3852_ = v___x_4050_;
v___y_3853_ = v___x_4026_;
v___y_3854_ = v___y_3960_;
v___y_3855_ = v___y_3961_;
v___y_3856_ = v___y_3963_;
v___y_3857_ = v_a_3975_;
v___y_3858_ = v___x_4000_;
v___y_3859_ = v___y_3966_;
v___y_3860_ = v___y_3968_;
v___y_3861_ = v___y_3969_;
v___y_3862_ = v___y_3970_;
v___y_3863_ = v___x_3986_;
v___y_3864_ = v___y_3971_;
v___y_3865_ = v___x_4048_;
v___y_3866_ = v___y_3973_;
v___y_3867_ = v___x_4035_;
v___y_3868_ = v___x_4052_;
v___y_3869_ = v___y_3974_;
v___y_3870_ = v___x_4055_;
goto v___jp_3840_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0___boxed(lean_object* v_tyName_4176_, lean_object* v_attr_4177_, lean_object* v_kind_4178_, lean_object* v_delTyName_4179_, lean_object* v_doc_x3f_4180_, lean_object* v_attrs_x3f_4181_, lean_object* v_nameStx_x3f_4182_, lean_object* v_cfg_4183_, lean_object* v_a_4184_, lean_object* v_a_4185_, lean_object* v_a_4186_){
_start:
{
lean_object* v_res_4187_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0(v_tyName_4176_, v_attr_4177_, v_kind_4178_, v_delTyName_4179_, v_doc_x3f_4180_, v_attrs_x3f_4181_, v_nameStx_x3f_4182_, v_cfg_4183_, v_a_4184_, v_a_4185_);
v_res_4187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4187_, 0, _res.v0);
}
lean_dec(v_a_4185_);
lean_dec_ref(v_a_4184_);
return v_res_4187_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__3(void){
_start:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; 
v___x_4194_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__2));
v___x_4195_ = l_Lean_stringToMessageData(v___x_4194_);
return v___x_4195_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand(lean_object* v_stx_4200_, lean_object* v_a_4201_, lean_object* v_a_4202_){
_start:
{
lean_object* v___x_4204_; uint8_t v___x_4205_; 
v___x_4204_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1));
lean_inc(v_stx_4200_);
v___x_4205_ = l_Lean_Syntax_isOfKind(v_stx_4200_, v___x_4204_);
if (v___x_4205_ == 0)
{
lean_object* v___x_4206_; lean_object* v___y_4207_; uint8_t v___y_4208_; 
v___x_4206_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_stx_4200_, v___x_4206_, v_a_4201_, v_a_4202_);
v___y_4207_ = _res.v0;
v___y_4208_ = _res.v1;
}
lean_dec(v_stx_4200_);
struct lean_results_1 _res = {v___y_4207_, v___y_4208_};
return _res;
}
else
{
lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v_kw_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v_cfg_4219_; lean_object* v___y_4221_; lean_object* v___y_4222_; lean_object* v___y_4223_; lean_object* v___y_4249_; lean_object* v___y_4250_; lean_object* v___y_4262_; lean_object* v___x_4273_; 
v___x_4209_ = l_Lake_instTypeNameLeanExeDecl;
v___x_4210_ = lean_unsigned_to_nat(0u);
v___x_4211_ = l_Lean_Syntax_getArg(v_stx_4200_, v___x_4210_);
v___x_4212_ = lean_unsigned_to_nat(1u);
v___x_4213_ = l_Lean_Syntax_getArg(v_stx_4200_, v___x_4212_);
v___x_4214_ = lean_unsigned_to_nat(2u);
v_kw_4215_ = l_Lean_Syntax_getArg(v_stx_4200_, v___x_4214_);
v___x_4216_ = lean_unsigned_to_nat(3u);
v___x_4217_ = l_Lean_Syntax_getArg(v_stx_4200_, v___x_4216_);
v___x_4218_ = lean_unsigned_to_nat(4u);
v_cfg_4219_ = l_Lean_Syntax_getArg(v_stx_4200_, v___x_4218_);
v___x_4273_ = l_Lean_Syntax_getOptional_x3f(v___x_4217_);
lean_dec(v___x_4217_);
if (!lean_is_scalar(v___x_4273_))
{
lean_object* v_val_4275_; lean_object* v___x_4277_; uint8_t v_isShared_4278_; uint8_t v_isSharedCheck_4282_; 
v_val_4275_ = lean_ctor_get(v___x_4273_, 0);
v_isSharedCheck_4282_ = !lean_is_exclusive(v___x_4273_);
if (v_isSharedCheck_4282_ == 0)
{
v___x_4277_ = v___x_4273_;
v_isShared_4278_ = v_isSharedCheck_4282_;
goto v_resetjp_4276_;
}
else
{
lean_inc(v_val_4275_);
lean_dec(v___x_4273_);
v___x_4277_ = lean_box(0);
v_isShared_4278_ = v_isSharedCheck_4282_;
goto v_resetjp_4276_;
}
v_resetjp_4276_:
{
lean_object* v___x_4280_; 
if (v_isShared_4278_ == 0)
{
v___x_4280_ = v___x_4277_;
goto v_reusejp_4279_;
}
else
{
lean_object* v_reuseFailAlloc_4281_; 
v_reuseFailAlloc_4281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4281_, 0, v_val_4275_);
v___x_4280_ = v_reuseFailAlloc_4281_;
goto v_reusejp_4279_;
}
v_reusejp_4279_:
{
v___y_4262_ = v___x_4280_;
goto v___jp_4261_;
}
}
}
else
{
lean_object* v___x_4274_; 
v___x_4274_ = lean_box(0);
v___y_4262_ = v___x_4274_;
goto v___jp_4261_;
}
v___jp_4220_:
{
lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___y_4226_; uint8_t v___y_4227_; 
v___x_4224_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__5));
v___x_4225_ = l_Lake_LeanExe_keyword;
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_4201_);
v___y_4226_ = _res.v0;
v___y_4227_ = _res.v1;
}
if (v___y_4227_ == 0)
{
lean_object* v_fileName_4228_; lean_object* v_fileMap_4229_; lean_object* v_currRecDepth_4230_; lean_object* v_cmdPos_4231_; lean_object* v_macroStack_4232_; lean_object* v_quotContext_x3f_4233_; lean_object* v_currMacroScope_4234_; lean_object* v_snap_x3f_4235_; lean_object* v_cancelTk_x3f_4236_; uint8_t v_suppressElabErrors_4237_; uint8_t v_checkDeprecated_4238_; lean_object* v_ref_4239_; lean_object* v___x_4240_; lean_object* v___y_4241_; uint8_t v___y_4242_; 
v_fileName_4228_ = lean_ctor_get(v_a_4201_, 0);
v_fileMap_4229_ = lean_ctor_get(v_a_4201_, 1);
v_currRecDepth_4230_ = lean_ctor_get(v_a_4201_, 2);
v_cmdPos_4231_ = lean_ctor_get(v_a_4201_, 3);
v_macroStack_4232_ = lean_ctor_get(v_a_4201_, 4);
v_quotContext_x3f_4233_ = lean_ctor_get(v_a_4201_, 5);
v_currMacroScope_4234_ = lean_ctor_get(v_a_4201_, 6);
v_snap_x3f_4235_ = lean_ctor_get(v_a_4201_, 8);
v_cancelTk_x3f_4236_ = lean_ctor_get(v_a_4201_, 9);
v_suppressElabErrors_4237_ = lean_ctor_get_uint8(v_a_4201_, sizeof(void*)*10);
v_checkDeprecated_4238_ = lean_ctor_get_uint8(v_a_4201_, sizeof(void*)*10 + 1);
v_ref_4239_ = l_Lean_replaceRef(v_kw_4215_, v___y_4226_);
lean_dec(v___y_4226_);
lean_dec(v_kw_4215_);
lean_inc(v_cancelTk_x3f_4236_);
lean_inc(v_snap_x3f_4235_);
lean_inc(v_currMacroScope_4234_);
lean_inc(v_quotContext_x3f_4233_);
lean_inc(v_macroStack_4232_);
lean_inc(v_cmdPos_4231_);
lean_inc(v_currRecDepth_4230_);
lean_inc_ref(v_fileMap_4229_);
lean_inc_ref(v_fileName_4228_);
v___x_4240_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_4240_, 0, v_fileName_4228_);
lean_ctor_set(v___x_4240_, 1, v_fileMap_4229_);
lean_ctor_set(v___x_4240_, 2, v_currRecDepth_4230_);
lean_ctor_set(v___x_4240_, 3, v_cmdPos_4231_);
lean_ctor_set(v___x_4240_, 4, v_macroStack_4232_);
lean_ctor_set(v___x_4240_, 5, v_quotContext_x3f_4233_);
lean_ctor_set(v___x_4240_, 6, v_currMacroScope_4234_);
lean_ctor_set(v___x_4240_, 7, v_ref_4239_);
lean_ctor_set(v___x_4240_, 8, v_snap_x3f_4235_);
lean_ctor_set(v___x_4240_, 9, v_cancelTk_x3f_4236_);
lean_ctor_set_uint8(v___x_4240_, sizeof(void*)*10, v_suppressElabErrors_4237_);
lean_ctor_set_uint8(v___x_4240_, sizeof(void*)*10 + 1, v_checkDeprecated_4238_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand_spec__0(v___x_4224_, v___x_4225_, v___x_4225_, v___x_4209_, v___y_4223_, v___y_4221_, v___y_4222_, v_cfg_4219_, v___x_4240_, v_a_4202_);
v___y_4241_ = _res.v0;
v___y_4242_ = _res.v1;
}
if (v___y_4242_ == 0)
{
lean_object* v___x_4243_; lean_object* v___y_4244_; uint8_t v___y_4245_; 
lean_inc(v___y_4241_);
v___x_4243_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_4243_, 0, v___y_4241_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_stx_4200_, v___y_4241_, v___x_4243_, v___x_4240_, v_a_4202_);
v___y_4244_ = _res.v0;
v___y_4245_ = _res.v1;
}
lean_dec_ref_known(v___x_4240_, 10);
struct lean_results_1 _res = {v___y_4244_, v___y_4245_};
return _res;
}
else
{
uint8_t v_tag_4246_; 
lean_dec_ref_known(v___x_4240_, 10);
lean_dec(v_stx_4200_);
v_tag_4246_ = 1;
struct lean_results_1 _res = {v___y_4241_, v_tag_4246_};
return _res;
}
}
else
{
uint8_t v_tag_4247_; 
lean_dec(v___y_4223_);
lean_dec(v___y_4222_);
lean_dec(v___y_4221_);
lean_dec(v_cfg_4219_);
lean_dec(v_kw_4215_);
lean_dec(v_stx_4200_);
v_tag_4247_ = 1;
struct lean_results_1 _res = {v___y_4226_, v_tag_4247_};
return _res;
}
}
v___jp_4248_:
{
lean_object* v___x_4251_; 
v___x_4251_ = l_Lean_Syntax_getOptional_x3f(v___x_4211_);
lean_dec(v___x_4211_);
if (!lean_is_scalar(v___x_4251_))
{
lean_object* v_val_4253_; lean_object* v___x_4255_; uint8_t v_isShared_4256_; uint8_t v_isSharedCheck_4260_; 
v_val_4253_ = lean_ctor_get(v___x_4251_, 0);
v_isSharedCheck_4260_ = !lean_is_exclusive(v___x_4251_);
if (v_isSharedCheck_4260_ == 0)
{
v___x_4255_ = v___x_4251_;
v_isShared_4256_ = v_isSharedCheck_4260_;
goto v_resetjp_4254_;
}
else
{
lean_inc(v_val_4253_);
lean_dec(v___x_4251_);
v___x_4255_ = lean_box(0);
v_isShared_4256_ = v_isSharedCheck_4260_;
goto v_resetjp_4254_;
}
v_resetjp_4254_:
{
lean_object* v___x_4258_; 
if (v_isShared_4256_ == 0)
{
v___x_4258_ = v___x_4255_;
goto v_reusejp_4257_;
}
else
{
lean_object* v_reuseFailAlloc_4259_; 
v_reuseFailAlloc_4259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4259_, 0, v_val_4253_);
v___x_4258_ = v_reuseFailAlloc_4259_;
goto v_reusejp_4257_;
}
v_reusejp_4257_:
{
v___y_4221_ = v___y_4250_;
v___y_4222_ = v___y_4249_;
v___y_4223_ = v___x_4258_;
goto v___jp_4220_;
}
}
}
else
{
lean_object* v___x_4252_; 
v___x_4252_ = lean_box(0);
v___y_4221_ = v___y_4250_;
v___y_4222_ = v___y_4249_;
v___y_4223_ = v___x_4252_;
goto v___jp_4220_;
}
}
v___jp_4261_:
{
lean_object* v___x_4263_; 
v___x_4263_ = l_Lean_Syntax_getOptional_x3f(v___x_4213_);
lean_dec(v___x_4213_);
if (!lean_is_scalar(v___x_4263_))
{
lean_object* v_val_4265_; lean_object* v___x_4267_; uint8_t v_isShared_4268_; uint8_t v_isSharedCheck_4272_; 
v_val_4265_ = lean_ctor_get(v___x_4263_, 0);
v_isSharedCheck_4272_ = !lean_is_exclusive(v___x_4263_);
if (v_isSharedCheck_4272_ == 0)
{
v___x_4267_ = v___x_4263_;
v_isShared_4268_ = v_isSharedCheck_4272_;
goto v_resetjp_4266_;
}
else
{
lean_inc(v_val_4265_);
lean_dec(v___x_4263_);
v___x_4267_ = lean_box(0);
v_isShared_4268_ = v_isSharedCheck_4272_;
goto v_resetjp_4266_;
}
v_resetjp_4266_:
{
lean_object* v___x_4270_; 
if (v_isShared_4268_ == 0)
{
v___x_4270_ = v___x_4267_;
goto v_reusejp_4269_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v_val_4265_);
v___x_4270_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4269_;
}
v_reusejp_4269_:
{
v___y_4249_ = v___y_4262_;
v___y_4250_ = v___x_4270_;
goto v___jp_4248_;
}
}
}
else
{
lean_object* v___x_4264_; 
v___x_4264_ = lean_box(0);
v___y_4249_ = v___y_4262_;
v___y_4250_ = v___x_4264_;
goto v___jp_4248_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___boxed(lean_object* v_stx_4283_, lean_object* v_a_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_){
_start:
{
lean_object* v_res_4287_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand(v_stx_4283_, v_a_4284_, v_a_4285_);
v_res_4287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4287_, 0, _res.v0);
}
lean_dec(v_a_4285_);
lean_dec_ref(v_a_4284_);
return v_res_4287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1(){
_start:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4293_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4294_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___closed__1));
v___x_4295_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___closed__1));
v___x_4296_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4293_, v___x_4294_, v___x_4295_, v___x_4296_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___boxed(lean_object* v_a_4299_){
_start:
{
lean_object* v_res_4300_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1();
v_res_4300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4300_, 0, _res.v0);
}
return v_res_4300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0_spec__0(lean_object* v_tyName_4301_, lean_object* v_id_4302_, lean_object* v_ty_4303_, lean_object* v_config_4304_, lean_object* v_a_4305_, lean_object* v_a_4306_){
_start:
{
lean_object* v___y_4309_; lean_object* v___y_4310_; lean_object* v___y_4311_; lean_object* v___y_4312_; lean_object* v___y_4313_; lean_object* v___y_4314_; lean_object* v___y_4350_; lean_object* v___y_4351_; lean_object* v___y_4352_; lean_object* v___y_4353_; lean_object* v___y_4354_; lean_object* v___y_4355_; lean_object* v___y_4356_; lean_object* v___y_4357_; lean_object* v___y_4358_; lean_object* v___x_4378_; lean_object* v_whereInfo_4380_; lean_object* v_fs_4381_; lean_object* v_wds_x3f_4382_; lean_object* v___y_4383_; lean_object* v___y_4384_; lean_object* v___x_4403_; uint8_t v___x_4404_; 
v___x_4378_ = l_Lake_InputFileConfig_instConfigInfo;
v___x_4403_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4));
lean_inc(v_config_4304_);
v___x_4404_ = l_Lean_Syntax_isOfKind(v_config_4304_, v___x_4403_);
if (v___x_4404_ == 0)
{
lean_object* v___x_4405_; lean_object* v___y_4406_; uint8_t v___y_4407_; 
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4405_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4405_, v_a_4305_, v_a_4306_);
v___y_4406_ = _res.v0;
v___y_4407_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4406_, v___y_4407_};
return _res;
}
else
{
lean_object* v___x_4408_; lean_object* v___x_4409_; uint8_t v___x_4410_; 
v___x_4408_ = lean_unsigned_to_nat(0u);
v___x_4409_ = l_Lean_Syntax_getArg(v_config_4304_, v___x_4408_);
lean_inc(v___x_4409_);
v___x_4410_ = l_Lean_Syntax_matchesNull(v___x_4409_, v___x_4408_);
if (v___x_4410_ == 0)
{
lean_object* v___x_4411_; uint8_t v___x_4412_; 
v___x_4411_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4409_);
v___x_4412_ = l_Lean_Syntax_matchesNull(v___x_4409_, v___x_4411_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; lean_object* v___y_4414_; uint8_t v___y_4415_; 
lean_dec(v___x_4409_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4413_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4413_, v_a_4305_, v_a_4306_);
v___y_4414_ = _res.v0;
v___y_4415_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4414_, v___y_4415_};
return _res;
}
else
{
lean_object* v___x_4416_; lean_object* v___x_4417_; uint8_t v___x_4418_; 
v___x_4416_ = l_Lean_Syntax_getArg(v___x_4409_, v___x_4408_);
lean_dec(v___x_4409_);
v___x_4417_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8));
lean_inc(v___x_4416_);
v___x_4418_ = l_Lean_Syntax_isOfKind(v___x_4416_, v___x_4417_);
if (v___x_4418_ == 0)
{
lean_object* v___x_4419_; uint8_t v___x_4420_; 
v___x_4419_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10));
lean_inc(v___x_4416_);
v___x_4420_ = l_Lean_Syntax_isOfKind(v___x_4416_, v___x_4419_);
if (v___x_4420_ == 0)
{
lean_object* v___x_4421_; lean_object* v___y_4422_; uint8_t v___y_4423_; 
lean_dec(v___x_4416_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4421_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4421_, v_a_4305_, v_a_4306_);
v___y_4422_ = _res.v0;
v___y_4423_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4422_, v___y_4423_};
return _res;
}
else
{
lean_object* v___x_4424_; lean_object* v___x_4425_; uint8_t v___x_4426_; 
v___x_4424_ = l_Lean_Syntax_getArg(v___x_4416_, v___x_4408_);
v___x_4425_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12));
lean_inc(v___x_4424_);
v___x_4426_ = l_Lean_Syntax_isOfKind(v___x_4424_, v___x_4425_);
if (v___x_4426_ == 0)
{
lean_object* v___x_4427_; lean_object* v___y_4428_; uint8_t v___y_4429_; 
lean_dec(v___x_4424_);
lean_dec(v___x_4416_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4427_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4427_, v_a_4305_, v_a_4306_);
v___y_4428_ = _res.v0;
v___y_4429_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4428_, v___y_4429_};
return _res;
}
else
{
lean_object* v___x_4430_; lean_object* v___x_4431_; uint8_t v___x_4432_; 
v___x_4430_ = l_Lean_Syntax_getArg(v___x_4424_, v___x_4411_);
v___x_4431_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_4430_);
v___x_4432_ = l_Lean_Syntax_isOfKind(v___x_4430_, v___x_4431_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4433_; lean_object* v___y_4434_; uint8_t v___y_4435_; 
lean_dec(v___x_4430_);
lean_dec(v___x_4424_);
lean_dec(v___x_4416_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4433_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4433_, v_a_4305_, v_a_4306_);
v___y_4434_ = _res.v0;
v___y_4435_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4434_, v___y_4435_};
return _res;
}
else
{
lean_object* v_tk_4436_; lean_object* v___x_4437_; lean_object* v_wds_x3f_4439_; lean_object* v___y_4440_; lean_object* v___y_4441_; lean_object* v___x_4445_; uint8_t v___x_4446_; 
v_tk_4436_ = l_Lean_Syntax_getArg(v___x_4424_, v___x_4408_);
lean_dec(v___x_4424_);
v___x_4437_ = l_Lean_Syntax_getArg(v___x_4430_, v___x_4408_);
lean_dec(v___x_4430_);
v___x_4445_ = l_Lean_Syntax_getArg(v___x_4416_, v___x_4411_);
lean_dec(v___x_4416_);
v___x_4446_ = l_Lean_Syntax_isNone(v___x_4445_);
if (v___x_4446_ == 0)
{
uint8_t v___x_4447_; 
lean_inc(v___x_4445_);
v___x_4447_ = l_Lean_Syntax_matchesNull(v___x_4445_, v___x_4411_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4448_; lean_object* v___y_4449_; uint8_t v___y_4450_; 
lean_dec(v___x_4445_);
lean_dec(v___x_4437_);
lean_dec(v_tk_4436_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4448_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4448_, v_a_4305_, v_a_4306_);
v___y_4449_ = _res.v0;
v___y_4450_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4449_, v___y_4450_};
return _res;
}
else
{
lean_object* v_wds_x3f_4451_; lean_object* v___x_4452_; uint8_t v___x_4453_; 
v_wds_x3f_4451_ = l_Lean_Syntax_getArg(v___x_4445_, v___x_4408_);
lean_dec(v___x_4445_);
v___x_4452_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_4451_);
v___x_4453_ = l_Lean_Syntax_isOfKind(v_wds_x3f_4451_, v___x_4452_);
if (v___x_4453_ == 0)
{
lean_object* v___x_4454_; lean_object* v___y_4455_; uint8_t v___y_4456_; 
lean_dec(v_wds_x3f_4451_);
lean_dec(v___x_4437_);
lean_dec(v_tk_4436_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4454_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4454_, v_a_4305_, v_a_4306_);
v___y_4455_ = _res.v0;
v___y_4456_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4455_, v___y_4456_};
return _res;
}
else
{
lean_object* v___x_4457_; 
lean_dec(v_config_4304_);
v___x_4457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4457_, 0, v_wds_x3f_4451_);
v_wds_x3f_4439_ = v___x_4457_;
v___y_4440_ = v_a_4305_;
v___y_4441_ = v_a_4306_;
goto v___jp_4438_;
}
}
}
else
{
lean_object* v___x_4458_; 
lean_dec(v___x_4445_);
lean_dec(v_config_4304_);
v___x_4458_ = lean_box(0);
v_wds_x3f_4439_ = v___x_4458_;
v___y_4440_ = v_a_4305_;
v___y_4441_ = v_a_4306_;
goto v___jp_4438_;
}
v___jp_4438_:
{
lean_object* v_fs_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v_fs_4442_ = l_Lean_Syntax_getArgs(v___x_4437_);
lean_dec(v___x_4437_);
v___x_4443_ = l_Lean_Syntax_getHeadInfo(v_tk_4436_);
lean_dec(v_tk_4436_);
v___x_4444_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_4442_);
lean_dec_ref(v_fs_4442_);
v_whereInfo_4380_ = v___x_4443_;
v_fs_4381_ = v___x_4444_;
v_wds_x3f_4382_ = v_wds_x3f_4439_;
v___y_4383_ = v___y_4440_;
v___y_4384_ = v___y_4441_;
goto v___jp_4379_;
}
}
}
}
}
else
{
lean_object* v___x_4459_; lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4459_ = l_Lean_Syntax_getArg(v___x_4416_, v___x_4411_);
v___x_4460_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_4459_);
v___x_4461_ = l_Lean_Syntax_isOfKind(v___x_4459_, v___x_4460_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; lean_object* v___y_4463_; uint8_t v___y_4464_; 
lean_dec(v___x_4459_);
lean_dec(v___x_4416_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4462_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4462_, v_a_4305_, v_a_4306_);
v___y_4463_ = _res.v0;
v___y_4464_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4463_, v___y_4464_};
return _res;
}
else
{
lean_object* v_tk_4465_; lean_object* v___x_4466_; lean_object* v_wds_x3f_4468_; lean_object* v___y_4469_; lean_object* v___y_4470_; lean_object* v___x_4474_; lean_object* v___x_4475_; uint8_t v___x_4476_; 
v_tk_4465_ = l_Lean_Syntax_getArg(v___x_4416_, v___x_4408_);
v___x_4466_ = l_Lean_Syntax_getArg(v___x_4459_, v___x_4408_);
lean_dec(v___x_4459_);
v___x_4474_ = lean_unsigned_to_nat(2u);
v___x_4475_ = l_Lean_Syntax_getArg(v___x_4416_, v___x_4474_);
lean_dec(v___x_4416_);
v___x_4476_ = l_Lean_Syntax_isNone(v___x_4475_);
if (v___x_4476_ == 0)
{
uint8_t v___x_4477_; 
lean_inc(v___x_4475_);
v___x_4477_ = l_Lean_Syntax_matchesNull(v___x_4475_, v___x_4411_);
if (v___x_4477_ == 0)
{
lean_object* v___x_4478_; lean_object* v___y_4479_; uint8_t v___y_4480_; 
lean_dec(v___x_4475_);
lean_dec(v___x_4466_);
lean_dec(v_tk_4465_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4478_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4478_, v_a_4305_, v_a_4306_);
v___y_4479_ = _res.v0;
v___y_4480_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4479_, v___y_4480_};
return _res;
}
else
{
lean_object* v_wds_x3f_4481_; lean_object* v___x_4482_; uint8_t v___x_4483_; 
v_wds_x3f_4481_ = l_Lean_Syntax_getArg(v___x_4475_, v___x_4408_);
lean_dec(v___x_4475_);
v___x_4482_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_4481_);
v___x_4483_ = l_Lean_Syntax_isOfKind(v_wds_x3f_4481_, v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4484_; lean_object* v___y_4485_; uint8_t v___y_4486_; 
lean_dec(v_wds_x3f_4481_);
lean_dec(v___x_4466_);
lean_dec(v_tk_4465_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
lean_dec(v_tyName_4301_);
v___x_4484_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4304_, v___x_4484_, v_a_4305_, v_a_4306_);
v___y_4485_ = _res.v0;
v___y_4486_ = _res.v1;
}
lean_dec(v_config_4304_);
struct lean_results_1 _res = {v___y_4485_, v___y_4486_};
return _res;
}
else
{
lean_object* v___x_4487_; 
lean_dec(v_config_4304_);
v___x_4487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4487_, 0, v_wds_x3f_4481_);
v_wds_x3f_4468_ = v___x_4487_;
v___y_4469_ = v_a_4305_;
v___y_4470_ = v_a_4306_;
goto v___jp_4467_;
}
}
}
else
{
lean_object* v___x_4488_; 
lean_dec(v___x_4475_);
lean_dec(v_config_4304_);
v___x_4488_ = lean_box(0);
v_wds_x3f_4468_ = v___x_4488_;
v___y_4469_ = v_a_4305_;
v___y_4470_ = v_a_4306_;
goto v___jp_4467_;
}
v___jp_4467_:
{
lean_object* v_fs_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; 
v_fs_4471_ = l_Lean_Syntax_getArgs(v___x_4466_);
lean_dec(v___x_4466_);
v___x_4472_ = l_Lean_Syntax_getHeadInfo(v_tk_4465_);
lean_dec(v_tk_4465_);
v___x_4473_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_4471_);
lean_dec_ref(v_fs_4471_);
v_whereInfo_4380_ = v___x_4472_;
v_fs_4381_ = v___x_4473_;
v_wds_x3f_4382_ = v_wds_x3f_4468_;
v___y_4383_ = v___y_4469_;
v___y_4384_ = v___y_4470_;
goto v___jp_4379_;
}
}
}
}
}
else
{
lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; 
lean_dec(v___x_4409_);
lean_dec(v_config_4304_);
v___x_4489_ = lean_box(2);
v___x_4490_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_4491_ = lean_box(0);
v_whereInfo_4380_ = v___x_4489_;
v_fs_4381_ = v___x_4490_;
v_wds_x3f_4382_ = v___x_4491_;
v___y_4383_ = v_a_4305_;
v___y_4384_ = v_a_4306_;
goto v___jp_4379_;
}
}
v___jp_4308_:
{
lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; uint8_t v_tag_4348_; 
v___x_4315_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_4311_, 5);
lean_inc_ref_n(v___y_4312_, 6);
lean_inc_ref_n(v___y_4313_, 6);
v___x_4316_ = l_Lean_Name_mkStr4(v___y_4313_, v___y_4312_, v___y_4311_, v___x_4315_);
v___x_4317_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_4318_ = l_Lean_Name_mkStr4(v___y_4313_, v___y_4312_, v___y_4311_, v___x_4317_);
v___x_4319_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_4320_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_4309_, 8);
v___x_4321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4321_, 0, v___y_4309_);
lean_ctor_set(v___x_4321_, 1, v___x_4319_);
lean_ctor_set(v___x_4321_, 2, v___x_4320_);
lean_inc_ref_n(v___x_4321_, 8);
v___x_4322_ = l_Lean_Syntax_node7(v___y_4309_, v___x_4318_, v___x_4321_, v___x_4321_, v___x_4321_, v___x_4321_, v___x_4321_, v___x_4321_, v___x_4321_);
v___x_4323_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_4324_ = l_Lean_Name_mkStr4(v___y_4313_, v___y_4312_, v___y_4311_, v___x_4323_);
v___x_4325_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_4326_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4326_, 0, v___y_4309_);
lean_ctor_set(v___x_4326_, 1, v___x_4325_);
v___x_4327_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_4328_ = l_Lean_Name_mkStr4(v___y_4313_, v___y_4312_, v___y_4311_, v___x_4327_);
v___x_4329_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
lean_inc_n(v___y_4314_, 2);
v___x_4330_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4330_, 0, v___y_4314_);
lean_ctor_set(v___x_4330_, 1, v___x_4319_);
lean_ctor_set(v___x_4330_, 2, v___x_4329_);
v___x_4331_ = lean_unsigned_to_nat(2u);
v___x_4332_ = lean_mk_empty_array_with_capacity(v___x_4331_);
v___x_4333_ = lean_array_push(v___x_4332_, v_id_4302_);
v___x_4334_ = lean_array_push(v___x_4333_, v___x_4330_);
v___x_4335_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4335_, 0, v___y_4314_);
lean_ctor_set(v___x_4335_, 1, v___x_4328_);
lean_ctor_set(v___x_4335_, 2, v___x_4334_);
v___x_4336_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_4337_ = l_Lean_Name_mkStr4(v___y_4313_, v___y_4312_, v___y_4311_, v___x_4336_);
v___x_4338_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_4339_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
v___x_4340_ = l_Lean_Name_mkStr4(v___y_4313_, v___y_4312_, v___x_4338_, v___x_4339_);
v___x_4341_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_4342_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4342_, 0, v___y_4309_);
lean_ctor_set(v___x_4342_, 1, v___x_4341_);
v___x_4343_ = l_Lean_Syntax_node2(v___y_4309_, v___x_4340_, v___x_4342_, v_ty_4303_);
v___x_4344_ = l_Lean_Syntax_node1(v___y_4309_, v___x_4319_, v___x_4343_);
v___x_4345_ = l_Lean_Syntax_node2(v___y_4309_, v___x_4337_, v___x_4321_, v___x_4344_);
v___x_4346_ = l_Lean_Syntax_node5(v___y_4309_, v___x_4324_, v___x_4326_, v___x_4335_, v___x_4345_, v___y_4310_, v___x_4321_);
v___x_4347_ = l_Lean_Syntax_node2(v___y_4309_, v___x_4316_, v___x_4322_, v___x_4346_);
v_tag_4348_ = 0;
struct lean_results_1 _res = {v___x_4347_, v_tag_4348_};
return _res;
}
v___jp_4349_:
{
lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___y_4367_; uint8_t v___y_4368_; 
v___x_4359_ = l_Lean_mkOptionalNode(v___y_4358_);
v___x_4360_ = lean_unsigned_to_nat(3u);
v___x_4361_ = lean_mk_empty_array_with_capacity(v___x_4360_);
v___x_4362_ = lean_array_push(v___x_4361_, v___y_4350_);
v___x_4363_ = lean_array_push(v___x_4362_, v___y_4357_);
v___x_4364_ = lean_array_push(v___x_4363_, v___x_4359_);
v___x_4365_ = lean_box(2);
lean_inc(v___y_4356_);
v___x_4366_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4366_, 0, v___x_4365_);
lean_ctor_set(v___x_4366_, 1, v___y_4356_);
lean_ctor_set(v___x_4366_, 2, v___x_4364_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_4353_);
v___y_4367_ = _res.v0;
v___y_4368_ = _res.v1;
}
if (v___y_4368_ == 0)
{
uint8_t v___x_4369_; lean_object* v___x_4370_; lean_object* v___y_4371_; uint8_t v___y_4372_; 
v___x_4369_ = 0;
v___x_4370_ = l_Lean_SourceInfo_fromRef(v___y_4367_, v___x_4369_);
lean_dec(v___y_4367_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_4353_);
v___y_4371_ = _res.v0;
v___y_4372_ = _res.v1;
}
if (v___y_4372_ == 0)
{
lean_object* v_quotContext_x3f_4373_; 
lean_dec(v___y_4371_);
v_quotContext_x3f_4373_ = lean_ctor_get(v___y_4353_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4373_))
{
v___y_4309_ = v___x_4370_;
v___y_4310_ = v___x_4366_;
v___y_4311_ = v___y_4351_;
v___y_4312_ = v___y_4354_;
v___y_4313_ = v___y_4355_;
v___y_4314_ = v___x_4365_;
goto v___jp_4308_;
}
else
{
lean_object* v___y_4374_; uint8_t v___y_4375_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v___y_4352_);
v___y_4374_ = _res.v0;
v___y_4375_ = _res.v1;
}
lean_dec(v___y_4374_);
v___y_4309_ = v___x_4370_;
v___y_4310_ = v___x_4366_;
v___y_4311_ = v___y_4351_;
v___y_4312_ = v___y_4354_;
v___y_4313_ = v___y_4355_;
v___y_4314_ = v___x_4365_;
goto v___jp_4308_;
}
}
else
{
uint8_t v_tag_4376_; 
lean_dec(v___x_4370_);
lean_dec_ref_known(v___x_4366_, 3);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
v_tag_4376_ = 1;
struct lean_results_1 _res = {v___y_4371_, v_tag_4376_};
return _res;
}
}
else
{
uint8_t v_tag_4377_; 
lean_dec_ref_known(v___x_4366_, 3);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
v_tag_4377_ = 1;
struct lean_results_1 _res = {v___y_4367_, v_tag_4377_};
return _res;
}
}
v___jp_4379_:
{
lean_object* v_fieldMap_4385_; lean_object* v___x_4386_; lean_object* v_whereTk_4387_; lean_object* v___y_4388_; uint8_t v___y_4389_; 
v_fieldMap_4385_ = lean_ctor_get(v___x_4378_, 1);
v___x_4386_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0));
v_whereTk_4387_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_whereTk_4387_, 0, v_whereInfo_4380_);
lean_ctor_set(v_whereTk_4387_, 1, v___x_4386_);
{
struct lean_results_1 _res = l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(v_tyName_4301_, v_fieldMap_4385_, v_fs_4381_, v___y_4383_, v___y_4384_);
v___y_4388_ = _res.v0;
v___y_4389_ = _res.v1;
}
lean_dec_ref(v_fs_4381_);
if (v___y_4389_ == 0)
{
lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; 
v___x_4390_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_4391_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_4392_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_4393_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2));
if (!lean_is_scalar(v_wds_x3f_4382_))
{
lean_object* v_val_4395_; lean_object* v___x_4397_; uint8_t v_isShared_4398_; uint8_t v_isSharedCheck_4402_; 
v_val_4395_ = lean_ctor_get(v_wds_x3f_4382_, 0);
v_isSharedCheck_4402_ = !lean_is_exclusive(v_wds_x3f_4382_);
if (v_isSharedCheck_4402_ == 0)
{
v___x_4397_ = v_wds_x3f_4382_;
v_isShared_4398_ = v_isSharedCheck_4402_;
goto v_resetjp_4396_;
}
else
{
lean_inc(v_val_4395_);
lean_dec(v_wds_x3f_4382_);
v___x_4397_ = lean_box(0);
v_isShared_4398_ = v_isSharedCheck_4402_;
goto v_resetjp_4396_;
}
v_resetjp_4396_:
{
lean_object* v___x_4400_; 
if (v_isShared_4398_ == 0)
{
v___x_4400_ = v___x_4397_;
goto v_reusejp_4399_;
}
else
{
lean_object* v_reuseFailAlloc_4401_; 
v_reuseFailAlloc_4401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4401_, 0, v_val_4395_);
v___x_4400_ = v_reuseFailAlloc_4401_;
goto v_reusejp_4399_;
}
v_reusejp_4399_:
{
v___y_4350_ = v_whereTk_4387_;
v___y_4351_ = v___x_4392_;
v___y_4352_ = v___y_4384_;
v___y_4353_ = v___y_4383_;
v___y_4354_ = v___x_4391_;
v___y_4355_ = v___x_4390_;
v___y_4356_ = v___x_4393_;
v___y_4357_ = v___y_4388_;
v___y_4358_ = v___x_4400_;
goto v___jp_4349_;
}
}
}
else
{
lean_object* v___x_4394_; 
v___x_4394_ = lean_box(0);
v___y_4350_ = v_whereTk_4387_;
v___y_4351_ = v___x_4392_;
v___y_4352_ = v___y_4384_;
v___y_4353_ = v___y_4383_;
v___y_4354_ = v___x_4391_;
v___y_4355_ = v___x_4390_;
v___y_4356_ = v___x_4393_;
v___y_4357_ = v___y_4388_;
v___y_4358_ = v___x_4394_;
goto v___jp_4349_;
}
}
else
{
lean_dec_ref_known(v_whereTk_4387_, 2);
lean_dec(v_wds_x3f_4382_);
lean_dec(v_ty_4303_);
lean_dec(v_id_4302_);
struct lean_results_1 _res = {v___y_4388_, v___y_4389_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0_spec__0___boxed(lean_object* v_tyName_4492_, lean_object* v_id_4493_, lean_object* v_ty_4494_, lean_object* v_config_4495_, lean_object* v_a_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_){
_start:
{
lean_object* v_res_4499_; 
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0_spec__0(v_tyName_4492_, v_id_4493_, v_ty_4494_, v_config_4495_, v_a_4496_, v_a_4497_);
v_res_4499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4499_, 0, _res.v0);
}
lean_dec(v_a_4497_);
lean_dec_ref(v_a_4496_);
return v_res_4499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0(lean_object* v_tyName_4500_, lean_object* v_attr_4501_, lean_object* v_kind_4502_, lean_object* v_delTyName_4503_, lean_object* v_doc_x3f_4504_, lean_object* v_attrs_x3f_4505_, lean_object* v_nameStx_x3f_4506_, lean_object* v_cfg_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_){
_start:
{
lean_object* v___y_4512_; lean_object* v___y_4513_; lean_object* v___y_4514_; lean_object* v___y_4515_; lean_object* v___y_4516_; lean_object* v___y_4517_; lean_object* v___y_4518_; lean_object* v___y_4519_; lean_object* v___y_4520_; lean_object* v___y_4521_; lean_object* v___y_4522_; lean_object* v___y_4523_; lean_object* v___y_4524_; lean_object* v___y_4525_; lean_object* v___y_4526_; lean_object* v___y_4527_; lean_object* v___y_4528_; lean_object* v___y_4529_; lean_object* v___y_4530_; lean_object* v___y_4531_; lean_object* v___y_4532_; lean_object* v___y_4533_; lean_object* v___y_4534_; lean_object* v___y_4535_; lean_object* v___y_4536_; lean_object* v___y_4537_; lean_object* v___y_4538_; lean_object* v___y_4539_; lean_object* v___y_4540_; lean_object* v___y_4541_; lean_object* v___y_4631_; lean_object* v___y_4632_; lean_object* v___y_4633_; lean_object* v___y_4634_; lean_object* v___y_4635_; lean_object* v___y_4636_; lean_object* v___y_4637_; lean_object* v___y_4638_; lean_object* v___y_4639_; lean_object* v___y_4640_; lean_object* v___y_4641_; lean_object* v___y_4642_; lean_object* v___y_4643_; lean_object* v___y_4644_; lean_object* v___y_4645_; lean_object* v_a_4646_; lean_object* v___y_4727_; uint8_t v___y_4728_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_4508_);
v___y_4727_ = _res.v0;
v___y_4728_ = _res.v1;
}
if (v___y_4728_ == 0)
{
uint8_t v___x_4729_; lean_object* v___y_4731_; lean_object* v___y_4732_; lean_object* v___y_4733_; lean_object* v___y_4734_; lean_object* v___y_4735_; lean_object* v___y_4736_; lean_object* v___y_4737_; lean_object* v___y_4738_; lean_object* v___y_4739_; lean_object* v___y_4740_; lean_object* v___y_4741_; lean_object* v___y_4742_; lean_object* v___y_4743_; lean_object* v___y_4744_; lean_object* v___y_4745_; lean_object* v___y_4773_; lean_object* v___y_4774_; lean_object* v___y_4775_; lean_object* v___y_4776_; lean_object* v___y_4777_; lean_object* v___y_4778_; lean_object* v___y_4779_; lean_object* v_a_4780_; lean_object* v___x_4806_; lean_object* v___y_4807_; uint8_t v___y_4808_; 
v___x_4729_ = 0;
v___x_4806_ = l_Lean_SourceInfo_fromRef(v___y_4727_, v___x_4729_);
lean_dec(v___y_4727_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_4508_);
v___y_4807_ = _res.v0;
v___y_4808_ = _res.v1;
}
if (v___y_4808_ == 0)
{
lean_object* v_quotContext_x3f_4809_; lean_object* v_a_4811_; 
v_quotContext_x3f_4809_ = lean_ctor_get(v_a_4508_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4809_))
{
lean_object* v_val_4844_; 
v_val_4844_ = lean_ctor_get(v_quotContext_x3f_4809_, 0);
lean_inc(v_val_4844_);
v_a_4811_ = v_val_4844_;
goto v___jp_4810_;
}
else
{
lean_object* v___y_4842_; uint8_t v___y_4843_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_4509_);
v___y_4842_ = _res.v0;
v___y_4843_ = _res.v1;
}
v_a_4811_ = v___y_4842_;
goto v___jp_4810_;
}
v___jp_4810_:
{
lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___y_4817_; uint8_t v___y_4818_; 
v___x_4812_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18);
v___x_4813_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19));
v___x_4814_ = l_Lean_addMacroScope(v_a_4811_, v___x_4813_, v___y_4807_);
v___x_4815_ = lean_box(0);
v___x_4816_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4816_, 0, v___x_4806_);
lean_ctor_set(v___x_4816_, 1, v___x_4812_);
lean_ctor_set(v___x_4816_, 2, v___x_4814_);
lean_ctor_set(v___x_4816_, 3, v___x_4815_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v_nameStx_x3f_4506_, v_a_4508_, v_a_4509_);
v___y_4817_ = _res.v0;
v___y_4818_ = _res.v1;
}
if (v___y_4818_ == 0)
{
lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___y_4825_; uint8_t v___y_4826_; 
v___x_4819_ = l_Lean_TSyntax_getId(v___y_4817_);
lean_inc(v___y_4817_);
v___x_4820_ = l_Lake_Name_quoteFrom(v___y_4817_, v___x_4819_, v___x_4729_);
v___x_4821_ = lean_unsigned_to_nat(1u);
v___x_4822_ = lean_mk_empty_array_with_capacity(v___x_4821_);
lean_inc(v___x_4820_);
v___x_4823_ = lean_array_push(v___x_4822_, v___x_4820_);
lean_inc(v_tyName_4500_);
v___x_4824_ = l_Lean_Syntax_mkCApp(v_tyName_4500_, v___x_4823_);
lean_inc(v_cfg_4507_);
lean_inc_ref(v___x_4816_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0_spec__0(v_tyName_4500_, v___x_4816_, v___x_4824_, v_cfg_4507_, v_a_4508_, v_a_4509_);
v___y_4825_ = _res.v0;
v___y_4826_ = _res.v1;
}
if (v___y_4826_ == 0)
{
lean_object* v___x_4827_; lean_object* v___y_4828_; uint8_t v___y_4829_; 
lean_inc(v___y_4825_);
v___x_4827_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_4827_, 0, v___y_4825_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_cfg_4507_, v___y_4825_, v___x_4827_, v_a_4508_, v_a_4509_);
v___y_4828_ = _res.v0;
v___y_4829_ = _res.v1;
}
if (v___y_4829_ == 0)
{
lean_object* v___y_4830_; uint8_t v___y_4831_; 
lean_dec(v___y_4828_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_attr_4501_, v___x_4729_, v_a_4508_);
v___y_4830_ = _res.v0;
v___y_4831_ = _res.v1;
}
if (v___y_4831_ == 0)
{
lean_object* v___y_4832_; uint8_t v___y_4833_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_4508_, v_a_4509_);
v___y_4832_ = _res.v0;
v___y_4833_ = _res.v1;
}
if (v___y_4833_ == 0)
{
lean_object* v___y_4834_; uint8_t v___y_4835_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_4508_);
v___y_4834_ = _res.v0;
v___y_4835_ = _res.v1;
}
if (v___y_4835_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_4809_))
{
lean_object* v_val_4838_; 
v_val_4838_ = lean_ctor_get(v_quotContext_x3f_4809_, 0);
lean_inc(v_val_4838_);
v___y_4773_ = v___y_4834_;
v___y_4774_ = v___x_4816_;
v___y_4775_ = v___x_4815_;
v___y_4776_ = v___y_4832_;
v___y_4777_ = v___x_4820_;
v___y_4778_ = v___y_4817_;
v___y_4779_ = v___y_4830_;
v_a_4780_ = v_val_4838_;
goto v___jp_4772_;
}
else
{
lean_object* v___y_4836_; uint8_t v___y_4837_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_4509_);
v___y_4836_ = _res.v0;
v___y_4837_ = _res.v1;
}
v___y_4773_ = v___y_4834_;
v___y_4774_ = v___x_4816_;
v___y_4775_ = v___x_4815_;
v___y_4776_ = v___y_4832_;
v___y_4777_ = v___x_4820_;
v___y_4778_ = v___y_4817_;
v___y_4779_ = v___y_4830_;
v_a_4780_ = v___y_4836_;
goto v___jp_4772_;
}
}
else
{
uint8_t v_tag_4839_; 
lean_dec(v___y_4832_);
lean_dec(v___y_4830_);
lean_dec(v___x_4820_);
lean_dec(v___y_4817_);
lean_dec_ref_known(v___x_4816_, 4);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
v_tag_4839_ = 1;
struct lean_results_1 _res = {v___y_4834_, v_tag_4839_};
return _res;
}
}
else
{
uint8_t v_tag_4840_; 
lean_dec(v___y_4830_);
lean_dec(v___x_4820_);
lean_dec(v___y_4817_);
lean_dec_ref_known(v___x_4816_, 4);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
v_tag_4840_ = 1;
struct lean_results_1 _res = {v___y_4832_, v_tag_4840_};
return _res;
}
}
else
{
lean_dec(v___x_4820_);
lean_dec(v___y_4817_);
lean_dec_ref_known(v___x_4816_, 4);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
struct lean_results_1 _res = {v___y_4830_, v___y_4831_};
return _res;
}
}
else
{
uint8_t v_tag_4841_; 
lean_dec(v___x_4820_);
lean_dec(v___y_4817_);
lean_dec_ref_known(v___x_4816_, 4);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
lean_dec(v_attr_4501_);
v_tag_4841_ = 1;
struct lean_results_1 _res = {v___y_4828_, v_tag_4841_};
return _res;
}
}
else
{
lean_dec(v___x_4820_);
lean_dec(v___y_4817_);
lean_dec_ref_known(v___x_4816_, 4);
lean_dec(v_cfg_4507_);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
lean_dec(v_attr_4501_);
struct lean_results_1 _res = {v___y_4825_, v___y_4826_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_4816_, 4);
lean_dec(v_cfg_4507_);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
lean_dec(v_attr_4501_);
lean_dec(v_tyName_4500_);
struct lean_results_1 _res = {v___y_4817_, v___y_4818_};
return _res;
}
}
}
else
{
uint8_t v_tag_4845_; 
lean_dec(v___x_4806_);
lean_dec(v_cfg_4507_);
lean_dec(v_nameStx_x3f_4506_);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
lean_dec(v_attr_4501_);
lean_dec(v_tyName_4500_);
v_tag_4845_ = 1;
struct lean_results_1 _res = {v___y_4807_, v_tag_4845_};
return _res;
}
v___jp_4730_:
{
lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___y_4756_; uint8_t v___y_4757_; 
lean_inc_ref(v___y_4741_);
lean_inc(v___y_4745_);
lean_inc_n(v___y_4731_, 3);
v___x_4746_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4746_, 0, v___y_4731_);
lean_ctor_set(v___x_4746_, 1, v___y_4745_);
lean_ctor_set(v___x_4746_, 2, v___y_4741_);
lean_inc_ref(v___x_4746_);
v___x_4747_ = l_Lean_Syntax_node1(v___y_4731_, v___y_4739_, v___x_4746_);
v___x_4748_ = l_Lean_Syntax_node2(v___y_4731_, v___y_4737_, v___y_4744_, v___x_4746_);
v___x_4749_ = l_Lean_Syntax_node2(v___y_4731_, v___y_4736_, v___x_4747_, v___x_4748_);
v___x_4750_ = lean_unsigned_to_nat(2u);
v___x_4751_ = lean_mk_empty_array_with_capacity(v___x_4750_);
v___x_4752_ = lean_array_push(v___x_4751_, v___y_4732_);
v___x_4753_ = lean_array_push(v___x_4752_, v___x_4749_);
v___x_4754_ = l_Lake_DSL_expandAttrs(v_attrs_x3f_4505_);
v___x_4755_ = l_Array_append___redArg(v___x_4753_, v___x_4754_);
lean_dec_ref(v___x_4754_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_delTyName_4503_, v___x_4729_, v_a_4508_);
v___y_4756_ = _res.v0;
v___y_4757_ = _res.v1;
}
if (v___y_4757_ == 0)
{
lean_object* v___y_4758_; uint8_t v___y_4759_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_4508_);
v___y_4758_ = _res.v0;
v___y_4759_ = _res.v1;
}
if (v___y_4759_ == 0)
{
lean_object* v___x_4760_; lean_object* v___y_4761_; uint8_t v___y_4762_; 
v___x_4760_ = l_Lake_Name_quoteFrom(v___y_4758_, v_kind_4502_, v___x_4729_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_4508_, v_a_4509_);
v___y_4761_ = _res.v0;
v___y_4762_ = _res.v1;
}
if (v___y_4762_ == 0)
{
lean_object* v___y_4763_; uint8_t v___y_4764_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_4508_);
v___y_4763_ = _res.v0;
v___y_4764_ = _res.v1;
}
if (v___y_4764_ == 0)
{
lean_object* v_quotContext_x3f_4765_; 
v_quotContext_x3f_4765_ = lean_ctor_get(v_a_4508_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4765_))
{
lean_object* v_val_4768_; 
v_val_4768_ = lean_ctor_get(v_quotContext_x3f_4765_, 0);
lean_inc(v_val_4768_);
v___y_4631_ = v___y_4733_;
v___y_4632_ = v___y_4734_;
v___y_4633_ = v___y_4735_;
v___y_4634_ = v___x_4755_;
v___y_4635_ = v___x_4750_;
v___y_4636_ = v___y_4756_;
v___y_4637_ = v___y_4738_;
v___y_4638_ = v___y_4761_;
v___y_4639_ = v___y_4740_;
v___y_4640_ = v___y_4763_;
v___y_4641_ = v___y_4741_;
v___y_4642_ = v___y_4742_;
v___y_4643_ = v___x_4760_;
v___y_4644_ = v___y_4743_;
v___y_4645_ = v___y_4745_;
v_a_4646_ = v_val_4768_;
goto v___jp_4630_;
}
else
{
lean_object* v___y_4766_; uint8_t v___y_4767_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_4509_);
v___y_4766_ = _res.v0;
v___y_4767_ = _res.v1;
}
v___y_4631_ = v___y_4733_;
v___y_4632_ = v___y_4734_;
v___y_4633_ = v___y_4735_;
v___y_4634_ = v___x_4755_;
v___y_4635_ = v___x_4750_;
v___y_4636_ = v___y_4756_;
v___y_4637_ = v___y_4738_;
v___y_4638_ = v___y_4761_;
v___y_4639_ = v___y_4740_;
v___y_4640_ = v___y_4763_;
v___y_4641_ = v___y_4741_;
v___y_4642_ = v___y_4742_;
v___y_4643_ = v___x_4760_;
v___y_4644_ = v___y_4743_;
v___y_4645_ = v___y_4745_;
v_a_4646_ = v___y_4766_;
goto v___jp_4630_;
}
}
else
{
uint8_t v_tag_4769_; 
lean_dec(v___y_4761_);
lean_dec(v___x_4760_);
lean_dec(v___y_4756_);
lean_dec_ref(v___x_4755_);
lean_dec(v___y_4743_);
lean_dec(v___y_4738_);
lean_dec(v___y_4734_);
lean_dec(v_doc_x3f_4504_);
v_tag_4769_ = 1;
struct lean_results_1 _res = {v___y_4763_, v_tag_4769_};
return _res;
}
}
else
{
uint8_t v_tag_4770_; 
lean_dec(v___x_4760_);
lean_dec(v___y_4756_);
lean_dec_ref(v___x_4755_);
lean_dec(v___y_4743_);
lean_dec(v___y_4738_);
lean_dec(v___y_4734_);
lean_dec(v_doc_x3f_4504_);
v_tag_4770_ = 1;
struct lean_results_1 _res = {v___y_4761_, v_tag_4770_};
return _res;
}
}
else
{
uint8_t v_tag_4771_; 
lean_dec(v___y_4756_);
lean_dec_ref(v___x_4755_);
lean_dec(v___y_4743_);
lean_dec(v___y_4738_);
lean_dec(v___y_4734_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_kind_4502_);
v_tag_4771_ = 1;
struct lean_results_1 _res = {v___y_4758_, v_tag_4771_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4755_);
lean_dec(v___y_4743_);
lean_dec(v___y_4738_);
lean_dec(v___y_4734_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_kind_4502_);
struct lean_results_1 _res = {v___y_4756_, v___y_4757_};
return _res;
}
}
v___jp_4772_:
{
lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___y_4797_; uint8_t v___y_4798_; 
v___x_4781_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_4782_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_4783_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_4784_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14));
v___x_4785_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15));
v___x_4786_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_4787_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_4776_, 4);
v___x_4788_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4788_, 0, v___y_4776_);
lean_ctor_set(v___x_4788_, 1, v___x_4786_);
lean_ctor_set(v___x_4788_, 2, v___x_4787_);
lean_inc_ref(v___x_4788_);
v___x_4789_ = l_Lean_Syntax_node1(v___y_4776_, v___x_4785_, v___x_4788_);
v___x_4790_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16));
v___x_4791_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_4792_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
v___x_4793_ = l_Lean_addMacroScope(v_a_4780_, v___x_4792_, v___y_4773_);
lean_inc(v___y_4775_);
v___x_4794_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4794_, 0, v___y_4776_);
lean_ctor_set(v___x_4794_, 1, v___x_4791_);
lean_ctor_set(v___x_4794_, 2, v___x_4793_);
lean_ctor_set(v___x_4794_, 3, v___y_4775_);
v___x_4795_ = l_Lean_Syntax_node2(v___y_4776_, v___x_4790_, v___x_4794_, v___x_4788_);
v___x_4796_ = l_Lean_Syntax_node2(v___y_4776_, v___x_4784_, v___x_4789_, v___x_4795_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_4508_, v_a_4509_);
v___y_4797_ = _res.v0;
v___y_4798_ = _res.v1;
}
if (v___y_4798_ == 0)
{
lean_object* v___y_4799_; uint8_t v___y_4800_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_4508_);
v___y_4799_ = _res.v0;
v___y_4800_ = _res.v1;
}
if (v___y_4800_ == 0)
{
lean_object* v_quotContext_x3f_4801_; 
lean_dec(v___y_4799_);
v_quotContext_x3f_4801_ = lean_ctor_get(v_a_4508_, 5);
if (!lean_is_scalar(v_quotContext_x3f_4801_))
{
v___y_4731_ = v___y_4797_;
v___y_4732_ = v___x_4796_;
v___y_4733_ = v___x_4782_;
v___y_4734_ = v___y_4774_;
v___y_4735_ = v___y_4775_;
v___y_4736_ = v___x_4784_;
v___y_4737_ = v___x_4790_;
v___y_4738_ = v___y_4778_;
v___y_4739_ = v___x_4785_;
v___y_4740_ = v___x_4781_;
v___y_4741_ = v___x_4787_;
v___y_4742_ = v___x_4783_;
v___y_4743_ = v___y_4777_;
v___y_4744_ = v___y_4779_;
v___y_4745_ = v___x_4786_;
goto v___jp_4730_;
}
else
{
lean_object* v___y_4802_; uint8_t v___y_4803_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_4509_);
v___y_4802_ = _res.v0;
v___y_4803_ = _res.v1;
}
lean_dec(v___y_4802_);
v___y_4731_ = v___y_4797_;
v___y_4732_ = v___x_4796_;
v___y_4733_ = v___x_4782_;
v___y_4734_ = v___y_4774_;
v___y_4735_ = v___y_4775_;
v___y_4736_ = v___x_4784_;
v___y_4737_ = v___x_4790_;
v___y_4738_ = v___y_4778_;
v___y_4739_ = v___x_4785_;
v___y_4740_ = v___x_4781_;
v___y_4741_ = v___x_4787_;
v___y_4742_ = v___x_4783_;
v___y_4743_ = v___y_4777_;
v___y_4744_ = v___y_4779_;
v___y_4745_ = v___x_4786_;
goto v___jp_4730_;
}
}
else
{
uint8_t v_tag_4804_; 
lean_dec(v___y_4797_);
lean_dec(v___x_4796_);
lean_dec(v___y_4779_);
lean_dec(v___y_4778_);
lean_dec(v___y_4777_);
lean_dec(v___y_4774_);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
v_tag_4804_ = 1;
struct lean_results_1 _res = {v___y_4799_, v_tag_4804_};
return _res;
}
}
else
{
uint8_t v_tag_4805_; 
lean_dec(v___x_4796_);
lean_dec(v___y_4779_);
lean_dec(v___y_4778_);
lean_dec(v___y_4777_);
lean_dec(v___y_4774_);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
v_tag_4805_ = 1;
struct lean_results_1 _res = {v___y_4797_, v_tag_4805_};
return _res;
}
}
}
else
{
uint8_t v_tag_4846_; 
lean_dec(v_cfg_4507_);
lean_dec(v_nameStx_x3f_4506_);
lean_dec(v_attrs_x3f_4505_);
lean_dec(v_doc_x3f_4504_);
lean_dec(v_delTyName_4503_);
lean_dec(v_kind_4502_);
lean_dec(v_attr_4501_);
lean_dec(v_tyName_4500_);
v_tag_4846_ = 1;
struct lean_results_1 _res = {v___y_4727_, v_tag_4846_};
return _res;
}
v___jp_4511_:
{
lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4618_; lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; uint8_t v_tag_4629_; 
lean_inc_ref_n(v___y_4520_, 2);
v___x_4542_ = l_Array_append___redArg(v___y_4520_, v___y_4541_);
lean_dec_ref(v___y_4541_);
lean_inc_n(v___y_4540_, 8);
lean_inc_n(v___y_4517_, 32);
v___x_4543_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4543_, 0, v___y_4517_);
lean_ctor_set(v___x_4543_, 1, v___y_4540_);
lean_ctor_set(v___x_4543_, 2, v___x_4542_);
lean_inc_n(v___y_4515_, 19);
lean_inc(v___y_4534_);
v___x_4544_ = l_Lean_Syntax_node7(v___y_4517_, v___y_4534_, v___x_4543_, v___y_4515_, v___y_4515_, v___y_4515_, v___y_4515_, v___y_4515_, v___y_4515_);
v___x_4545_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_4533_, 4);
lean_inc_ref_n(v___y_4512_, 9);
lean_inc_ref_n(v___y_4535_, 9);
v___x_4546_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4533_, v___x_4545_);
v___x_4547_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4547_, 0, v___y_4517_);
lean_ctor_set(v___x_4547_, 1, v___x_4545_);
v___x_4548_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_4549_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4533_, v___x_4548_);
v___x_4550_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_4551_ = lean_box(2);
v___x_4552_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4552_, 0, v___x_4551_);
lean_ctor_set(v___x_4552_, 1, v___y_4540_);
lean_ctor_set(v___x_4552_, 2, v___x_4550_);
v___x_4553_ = lean_mk_empty_array_with_capacity(v___y_4531_);
lean_inc(v___y_4532_);
v___x_4554_ = lean_array_push(v___x_4553_, v___y_4532_);
v___x_4555_ = lean_array_push(v___x_4554_, v___x_4552_);
lean_inc(v___x_4549_);
v___x_4556_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4556_, 0, v___x_4551_);
lean_ctor_set(v___x_4556_, 1, v___x_4549_);
lean_ctor_set(v___x_4556_, 2, v___x_4555_);
v___x_4557_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_4558_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4533_, v___x_4557_);
v___x_4559_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
lean_inc_ref_n(v___y_4522_, 3);
v___x_4560_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4522_, v___x_4559_);
lean_inc(v___y_4536_);
lean_inc(v___x_4560_);
v___x_4561_ = l_Lean_Syntax_node2(v___y_4517_, v___x_4560_, v___y_4536_, v___y_4530_);
v___x_4562_ = l_Lean_Syntax_node1(v___y_4517_, v___y_4540_, v___x_4561_);
lean_inc(v___x_4558_);
v___x_4563_ = l_Lean_Syntax_node2(v___y_4517_, v___x_4558_, v___y_4515_, v___x_4562_);
v___x_4564_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58));
v___x_4565_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4533_, v___x_4564_);
v___x_4566_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1);
v___x_4567_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2));
lean_inc_ref(v___y_4518_);
lean_inc_ref_n(v___y_4526_, 2);
v___x_4568_ = l_Lean_Name_mkStr3(v___y_4526_, v___y_4518_, v___x_4567_);
lean_inc_n(v___y_4519_, 3);
lean_inc(v___x_4568_);
lean_inc_n(v___y_4537_, 3);
v___x_4569_ = l_Lean_addMacroScope(v___y_4537_, v___x_4568_, v___y_4519_);
lean_inc_n(v___y_4516_, 2);
v___x_4570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4570_, 0, v___x_4568_);
lean_ctor_set(v___x_4570_, 1, v___y_4516_);
lean_inc_n(v___y_4529_, 4);
v___x_4571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4571_, 0, v___x_4570_);
lean_ctor_set(v___x_4571_, 1, v___y_4529_);
v___x_4572_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4572_, 0, v___y_4517_);
lean_ctor_set(v___x_4572_, 1, v___x_4566_);
lean_ctor_set(v___x_4572_, 2, v___x_4569_);
lean_ctor_set(v___x_4572_, 3, v___x_4571_);
v___x_4573_ = l_Lean_Syntax_node4(v___y_4517_, v___y_4540_, v___y_4514_, v___y_4539_, v___y_4523_, v___y_4528_);
v___x_4574_ = l_Lean_Syntax_node2(v___y_4517_, v___y_4524_, v___x_4572_, v___x_4573_);
v___x_4575_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60));
v___x_4576_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61));
v___x_4577_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___x_4575_, v___x_4576_);
v___x_4578_ = l_Lean_Syntax_node2(v___y_4517_, v___x_4577_, v___y_4515_, v___y_4515_);
lean_inc(v___x_4578_);
lean_inc(v___y_4521_);
lean_inc(v___x_4565_);
v___x_4579_ = l_Lean_Syntax_node4(v___y_4517_, v___x_4565_, v___y_4521_, v___x_4574_, v___x_4578_, v___y_4515_);
v___x_4580_ = l_Lean_Syntax_node4(v___y_4517_, v___x_4546_, v___x_4547_, v___x_4556_, v___x_4563_, v___x_4579_);
lean_inc(v___y_4538_);
v___x_4581_ = l_Lean_Syntax_node2(v___y_4517_, v___y_4538_, v___x_4544_, v___x_4580_);
v___x_4582_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
v___x_4583_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4522_, v___x_4582_);
v___x_4584_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_4585_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4585_, 0, v___y_4517_);
lean_ctor_set(v___x_4585_, 1, v___x_4584_);
lean_inc_ref(v___y_4527_);
v___x_4586_ = l_Lean_Syntax_SepArray_ofElems(v___y_4527_, v___y_4513_);
lean_dec_ref(v___y_4513_);
v___x_4587_ = l_Array_append___redArg(v___y_4520_, v___x_4586_);
lean_dec_ref(v___x_4586_);
v___x_4588_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4588_, 0, v___y_4517_);
lean_ctor_set(v___x_4588_, 1, v___y_4540_);
lean_ctor_set(v___x_4588_, 2, v___x_4587_);
v___x_4589_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_4590_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4590_, 0, v___y_4517_);
lean_ctor_set(v___x_4590_, 1, v___x_4589_);
v___x_4591_ = l_Lean_Syntax_node3(v___y_4517_, v___x_4583_, v___x_4585_, v___x_4588_, v___x_4590_);
v___x_4592_ = l_Lean_Syntax_node1(v___y_4517_, v___y_4540_, v___x_4591_);
v___x_4593_ = l_Lean_Syntax_node7(v___y_4517_, v___y_4534_, v___y_4515_, v___x_4592_, v___y_4515_, v___y_4515_, v___y_4515_, v___y_4515_, v___y_4515_);
v___x_4594_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_4595_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4533_, v___x_4594_);
v___x_4596_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_4597_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4597_, 0, v___y_4517_);
lean_ctor_set(v___x_4597_, 1, v___x_4596_);
v___x_4598_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_4599_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
v___x_4600_ = l_Lean_addMacroScope(v___y_4537_, v___x_4599_, v___y_4519_);
v___x_4601_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4601_, 0, v___y_4517_);
lean_ctor_set(v___x_4601_, 1, v___x_4598_);
lean_ctor_set(v___x_4601_, 2, v___x_4600_);
lean_ctor_set(v___x_4601_, 3, v___y_4529_);
v___x_4602_ = l_Lean_Syntax_node2(v___y_4517_, v___x_4549_, v___x_4601_, v___y_4515_);
v___x_4603_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5));
v___x_4604_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_4605_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_4606_ = l_Lean_addMacroScope(v___y_4537_, v___x_4605_, v___y_4519_);
v___x_4607_ = l_Lean_Name_mkStr2(v___y_4526_, v___x_4603_);
lean_inc(v___x_4607_);
v___x_4608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4608_, 0, v___x_4607_);
lean_ctor_set(v___x_4608_, 1, v___y_4516_);
v___x_4609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4609_, 0, v___x_4607_);
v___x_4610_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4610_, 0, v___x_4609_);
lean_ctor_set(v___x_4610_, 1, v___y_4529_);
v___x_4611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4611_, 0, v___x_4608_);
lean_ctor_set(v___x_4611_, 1, v___x_4610_);
v___x_4612_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4612_, 0, v___y_4517_);
lean_ctor_set(v___x_4612_, 1, v___x_4604_);
lean_ctor_set(v___x_4612_, 2, v___x_4606_);
lean_ctor_set(v___x_4612_, 3, v___x_4611_);
v___x_4613_ = l_Lean_Syntax_node2(v___y_4517_, v___x_4560_, v___y_4536_, v___x_4612_);
v___x_4614_ = l_Lean_Syntax_node1(v___y_4517_, v___y_4540_, v___x_4613_);
v___x_4615_ = l_Lean_Syntax_node2(v___y_4517_, v___x_4558_, v___y_4515_, v___x_4614_);
v___x_4616_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_4617_ = l_Lean_Name_mkStr4(v___y_4535_, v___y_4512_, v___y_4522_, v___x_4616_);
v___x_4618_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_4619_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4619_, 0, v___y_4517_);
lean_ctor_set(v___x_4619_, 1, v___x_4618_);
v___x_4620_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_4621_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_4622_ = l_Lean_addMacroScope(v___y_4537_, v___x_4621_, v___y_4519_);
v___x_4623_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4623_, 0, v___y_4517_);
lean_ctor_set(v___x_4623_, 1, v___x_4620_);
lean_ctor_set(v___x_4623_, 2, v___x_4622_);
lean_ctor_set(v___x_4623_, 3, v___y_4529_);
v___x_4624_ = l_Lean_Syntax_node3(v___y_4517_, v___x_4617_, v___y_4532_, v___x_4619_, v___x_4623_);
v___x_4625_ = l_Lean_Syntax_node4(v___y_4517_, v___x_4565_, v___y_4521_, v___x_4624_, v___x_4578_, v___y_4515_);
v___x_4626_ = l_Lean_Syntax_node5(v___y_4517_, v___x_4595_, v___x_4597_, v___x_4602_, v___x_4615_, v___x_4625_, v___y_4515_);
v___x_4627_ = l_Lean_Syntax_node2(v___y_4517_, v___y_4538_, v___x_4593_, v___x_4626_);
v___x_4628_ = l_Lean_Syntax_node3(v___y_4517_, v___y_4540_, v___y_4525_, v___x_4581_, v___x_4627_);
v_tag_4629_ = 0;
struct lean_results_1 _res = {v___x_4628_, v_tag_4629_};
return _res;
}
v___jp_4630_:
{
lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; 
v___x_4647_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0));
v___x_4648_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
lean_inc_ref(v___y_4641_);
lean_inc_n(v___y_4645_, 4);
lean_inc_n(v___y_4638_, 20);
v___x_4649_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4649_, 0, v___y_4638_);
lean_ctor_set(v___x_4649_, 1, v___y_4645_);
lean_ctor_set(v___x_4649_, 2, v___y_4641_);
v___x_4650_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_4651_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4651_, 0, v___y_4638_);
lean_ctor_set(v___x_4651_, 1, v___x_4650_);
v___x_4652_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_4653_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4653_, 0, v___y_4638_);
lean_ctor_set(v___x_4653_, 1, v___x_4652_);
v___x_4654_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_4655_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
lean_inc_n(v___y_4640_, 3);
lean_inc_n(v_a_4646_, 3);
v___x_4656_ = l_Lean_addMacroScope(v_a_4646_, v___x_4655_, v___y_4640_);
v___x_4657_ = lean_box(0);
v___x_4658_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3));
lean_inc_n(v___y_4633_, 3);
v___x_4659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4659_, 0, v___x_4658_);
lean_ctor_set(v___x_4659_, 1, v___y_4633_);
v___x_4660_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4660_, 0, v___y_4638_);
lean_ctor_set(v___x_4660_, 1, v___x_4654_);
lean_ctor_set(v___x_4660_, 2, v___x_4656_);
lean_ctor_set(v___x_4660_, 3, v___x_4659_);
v___x_4661_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_4642_, 3);
lean_inc_ref_n(v___y_4631_, 7);
lean_inc_ref_n(v___y_4639_, 10);
v___x_4662_ = l_Lean_Name_mkStr4(v___y_4639_, v___y_4631_, v___y_4642_, v___x_4661_);
v___x_4663_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_4664_ = l_Lean_Name_mkStr4(v___y_4639_, v___y_4631_, v___y_4642_, v___x_4663_);
v___x_4665_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_4666_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4666_, 0, v___y_4638_);
lean_ctor_set(v___x_4666_, 1, v___x_4665_);
v___x_4667_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_4668_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_4669_ = lean_box(0);
v___x_4670_ = l_Lean_addMacroScope(v_a_4646_, v___x_4669_, v___y_4640_);
v___x_4671_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1));
v___x_4672_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_4673_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_4674_ = l_Lean_Name_mkStr3(v___y_4639_, v___y_4631_, v___x_4673_);
v___x_4675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4675_, 0, v___x_4674_);
v___x_4676_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_4677_ = l_Lean_Name_mkStr3(v___y_4639_, v___x_4676_, v___x_4673_);
v___x_4678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4678_, 0, v___x_4677_);
v___x_4679_ = l_Lean_Name_mkStr2(v___y_4639_, v___x_4676_);
v___x_4680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4680_, 0, v___x_4679_);
v___x_4681_ = l_Lean_Name_mkStr2(v___y_4639_, v___y_4631_);
v___x_4682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4682_, 0, v___x_4681_);
v___x_4683_ = l_Lean_Name_mkStr1(v___y_4639_);
v___x_4684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4684_, 0, v___x_4683_);
v___x_4685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4685_, 0, v___x_4684_);
lean_ctor_set(v___x_4685_, 1, v___y_4633_);
v___x_4686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4686_, 0, v___x_4682_);
lean_ctor_set(v___x_4686_, 1, v___x_4685_);
v___x_4687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4687_, 0, v___x_4680_);
lean_ctor_set(v___x_4687_, 1, v___x_4686_);
v___x_4688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4688_, 0, v___x_4678_);
lean_ctor_set(v___x_4688_, 1, v___x_4687_);
v___x_4689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4689_, 0, v___x_4675_);
lean_ctor_set(v___x_4689_, 1, v___x_4688_);
v___x_4690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4672_);
lean_ctor_set(v___x_4690_, 1, v___x_4689_);
v___x_4691_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4691_, 0, v___y_4638_);
lean_ctor_set(v___x_4691_, 1, v___x_4668_);
lean_ctor_set(v___x_4691_, 2, v___x_4670_);
lean_ctor_set(v___x_4691_, 3, v___x_4690_);
v___x_4692_ = l_Lean_Syntax_node1(v___y_4638_, v___x_4667_, v___x_4691_);
v___x_4693_ = l_Lean_Syntax_node2(v___y_4638_, v___x_4664_, v___x_4666_, v___x_4692_);
v___x_4694_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_4695_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_4696_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4696_, 0, v___y_4638_);
lean_ctor_set(v___x_4696_, 1, v___x_4695_);
v___x_4697_ = l_Lean_Syntax_node1(v___y_4638_, v___x_4694_, v___x_4696_);
v___x_4698_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_4699_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4699_, 0, v___y_4638_);
lean_ctor_set(v___x_4699_, 1, v___x_4698_);
lean_inc(v___y_4644_);
v___x_4700_ = l_Lean_Syntax_node1(v___y_4638_, v___y_4645_, v___y_4644_);
lean_inc(v___x_4697_);
v___x_4701_ = l_Lean_Syntax_node3(v___y_4638_, v___y_4645_, v___x_4697_, v___x_4699_, v___x_4700_);
v___x_4702_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_4703_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4703_, 0, v___y_4638_);
lean_ctor_set(v___x_4703_, 1, v___x_4702_);
v___x_4704_ = l_Lean_Syntax_node3(v___y_4638_, v___x_4662_, v___x_4693_, v___x_4701_, v___x_4703_);
v___x_4705_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_4706_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4706_, 0, v___y_4638_);
lean_ctor_set(v___x_4706_, 1, v___x_4705_);
v___x_4707_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_4708_ = l_Lean_Name_mkStr4(v___y_4639_, v___y_4631_, v___y_4642_, v___x_4707_);
v___x_4709_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5);
v___x_4710_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6));
v___x_4711_ = l_Lean_addMacroScope(v_a_4646_, v___x_4710_, v___y_4640_);
v___x_4712_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8));
v___x_4713_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9));
v___x_4714_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4714_, 0, v___x_4713_);
lean_ctor_set(v___x_4714_, 1, v___y_4633_);
v___x_4715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4715_, 0, v___x_4712_);
lean_ctor_set(v___x_4715_, 1, v___x_4714_);
v___x_4716_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4716_, 0, v___y_4638_);
lean_ctor_set(v___x_4716_, 1, v___x_4709_);
lean_ctor_set(v___x_4716_, 2, v___x_4711_);
lean_ctor_set(v___x_4716_, 3, v___x_4715_);
lean_inc(v___y_4643_);
v___x_4717_ = l_Lean_Syntax_node1(v___y_4638_, v___y_4645_, v___y_4643_);
lean_inc(v___x_4708_);
v___x_4718_ = l_Lean_Syntax_node2(v___y_4638_, v___x_4708_, v___x_4716_, v___x_4717_);
lean_inc_ref(v___x_4706_);
lean_inc_ref(v___x_4653_);
lean_inc(v___y_4637_);
lean_inc_ref(v___x_4649_);
v___x_4719_ = l_Lean_Syntax_node8(v___y_4638_, v___x_4648_, v___x_4649_, v___x_4651_, v___y_4637_, v___x_4653_, v___x_4660_, v___x_4704_, v___x_4706_, v___x_4718_);
v___x_4720_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_4721_ = l_Lean_Name_mkStr4(v___y_4639_, v___y_4631_, v___x_4673_, v___x_4720_);
v___x_4722_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_4723_ = l_Lean_Name_mkStr4(v___y_4639_, v___y_4631_, v___x_4673_, v___x_4722_);
if (lean_obj_tag(v_doc_x3f_4504_) == 1)
{
lean_object* v_val_4724_; lean_object* v___x_4725_; 
v_val_4724_ = lean_ctor_get(v_doc_x3f_4504_, 0);
lean_inc(v_val_4724_);
lean_dec_ref_known(v_doc_x3f_4504_, 1);
v___x_4725_ = l_Array_mkArray1___redArg(v_val_4724_);
v___y_4512_ = v___y_4631_;
v___y_4513_ = v___y_4634_;
v___y_4514_ = v___x_4697_;
v___y_4515_ = v___x_4649_;
v___y_4516_ = v___x_4657_;
v___y_4517_ = v___y_4638_;
v___y_4518_ = v___x_4671_;
v___y_4519_ = v___y_4640_;
v___y_4520_ = v___y_4641_;
v___y_4521_ = v___x_4706_;
v___y_4522_ = v___y_4642_;
v___y_4523_ = v___y_4643_;
v___y_4524_ = v___x_4708_;
v___y_4525_ = v___x_4719_;
v___y_4526_ = v___x_4647_;
v___y_4527_ = v___x_4698_;
v___y_4528_ = v___y_4632_;
v___y_4529_ = v___y_4633_;
v___y_4530_ = v___y_4636_;
v___y_4531_ = v___y_4635_;
v___y_4532_ = v___y_4637_;
v___y_4533_ = v___x_4673_;
v___y_4534_ = v___x_4723_;
v___y_4535_ = v___y_4639_;
v___y_4536_ = v___x_4653_;
v___y_4537_ = v_a_4646_;
v___y_4538_ = v___x_4721_;
v___y_4539_ = v___y_4644_;
v___y_4540_ = v___y_4645_;
v___y_4541_ = v___x_4725_;
goto v___jp_4511_;
}
else
{
lean_object* v___x_4726_; 
lean_dec(v_doc_x3f_4504_);
v___x_4726_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_4512_ = v___y_4631_;
v___y_4513_ = v___y_4634_;
v___y_4514_ = v___x_4697_;
v___y_4515_ = v___x_4649_;
v___y_4516_ = v___x_4657_;
v___y_4517_ = v___y_4638_;
v___y_4518_ = v___x_4671_;
v___y_4519_ = v___y_4640_;
v___y_4520_ = v___y_4641_;
v___y_4521_ = v___x_4706_;
v___y_4522_ = v___y_4642_;
v___y_4523_ = v___y_4643_;
v___y_4524_ = v___x_4708_;
v___y_4525_ = v___x_4719_;
v___y_4526_ = v___x_4647_;
v___y_4527_ = v___x_4698_;
v___y_4528_ = v___y_4632_;
v___y_4529_ = v___y_4633_;
v___y_4530_ = v___y_4636_;
v___y_4531_ = v___y_4635_;
v___y_4532_ = v___y_4637_;
v___y_4533_ = v___x_4673_;
v___y_4534_ = v___x_4723_;
v___y_4535_ = v___y_4639_;
v___y_4536_ = v___x_4653_;
v___y_4537_ = v_a_4646_;
v___y_4538_ = v___x_4721_;
v___y_4539_ = v___y_4644_;
v___y_4540_ = v___y_4645_;
v___y_4541_ = v___x_4726_;
goto v___jp_4511_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0___boxed(lean_object* v_tyName_4847_, lean_object* v_attr_4848_, lean_object* v_kind_4849_, lean_object* v_delTyName_4850_, lean_object* v_doc_x3f_4851_, lean_object* v_attrs_x3f_4852_, lean_object* v_nameStx_x3f_4853_, lean_object* v_cfg_4854_, lean_object* v_a_4855_, lean_object* v_a_4856_, lean_object* v_a_4857_){
_start:
{
lean_object* v_res_4858_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0(v_tyName_4847_, v_attr_4848_, v_kind_4849_, v_delTyName_4850_, v_doc_x3f_4851_, v_attrs_x3f_4852_, v_nameStx_x3f_4853_, v_cfg_4854_, v_a_4855_, v_a_4856_);
v_res_4858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4858_, 0, _res.v0);
}
lean_dec(v_a_4856_);
lean_dec_ref(v_a_4855_);
return v_res_4858_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__3(void){
_start:
{
lean_object* v___x_4865_; lean_object* v___x_4866_; 
v___x_4865_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__2));
v___x_4866_ = l_Lean_stringToMessageData(v___x_4865_);
return v___x_4866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand(lean_object* v_stx_4871_, lean_object* v_a_4872_, lean_object* v_a_4873_){
_start:
{
lean_object* v___x_4875_; uint8_t v___x_4876_; 
v___x_4875_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1));
lean_inc(v_stx_4871_);
v___x_4876_ = l_Lean_Syntax_isOfKind(v_stx_4871_, v___x_4875_);
if (v___x_4876_ == 0)
{
lean_object* v___x_4877_; lean_object* v___y_4878_; uint8_t v___y_4879_; 
v___x_4877_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_stx_4871_, v___x_4877_, v_a_4872_, v_a_4873_);
v___y_4878_ = _res.v0;
v___y_4879_ = _res.v1;
}
lean_dec(v_stx_4871_);
struct lean_results_1 _res = {v___y_4878_, v___y_4879_};
return _res;
}
else
{
lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v___x_4885_; lean_object* v_kw_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; lean_object* v___x_4889_; lean_object* v_cfg_4890_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4894_; lean_object* v___y_4920_; lean_object* v___y_4921_; lean_object* v___y_4933_; lean_object* v___x_4944_; 
v___x_4880_ = l_Lake_instTypeNameInputFileDecl;
v___x_4881_ = lean_unsigned_to_nat(0u);
v___x_4882_ = l_Lean_Syntax_getArg(v_stx_4871_, v___x_4881_);
v___x_4883_ = lean_unsigned_to_nat(1u);
v___x_4884_ = l_Lean_Syntax_getArg(v_stx_4871_, v___x_4883_);
v___x_4885_ = lean_unsigned_to_nat(2u);
v_kw_4886_ = l_Lean_Syntax_getArg(v_stx_4871_, v___x_4885_);
v___x_4887_ = lean_unsigned_to_nat(3u);
v___x_4888_ = l_Lean_Syntax_getArg(v_stx_4871_, v___x_4887_);
v___x_4889_ = lean_unsigned_to_nat(4u);
v_cfg_4890_ = l_Lean_Syntax_getArg(v_stx_4871_, v___x_4889_);
v___x_4944_ = l_Lean_Syntax_getOptional_x3f(v___x_4888_);
lean_dec(v___x_4888_);
if (!lean_is_scalar(v___x_4944_))
{
lean_object* v_val_4946_; lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_4953_; 
v_val_4946_ = lean_ctor_get(v___x_4944_, 0);
v_isSharedCheck_4953_ = !lean_is_exclusive(v___x_4944_);
if (v_isSharedCheck_4953_ == 0)
{
v___x_4948_ = v___x_4944_;
v_isShared_4949_ = v_isSharedCheck_4953_;
goto v_resetjp_4947_;
}
else
{
lean_inc(v_val_4946_);
lean_dec(v___x_4944_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_4953_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4951_; 
if (v_isShared_4949_ == 0)
{
v___x_4951_ = v___x_4948_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v_val_4946_);
v___x_4951_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
v___y_4933_ = v___x_4951_;
goto v___jp_4932_;
}
}
}
else
{
lean_object* v___x_4945_; 
v___x_4945_ = lean_box(0);
v___y_4933_ = v___x_4945_;
goto v___jp_4932_;
}
v___jp_4891_:
{
lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___y_4897_; uint8_t v___y_4898_; 
v___x_4895_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__5));
v___x_4896_ = l_Lake_InputFile_keyword;
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_4872_);
v___y_4897_ = _res.v0;
v___y_4898_ = _res.v1;
}
if (v___y_4898_ == 0)
{
lean_object* v_fileName_4899_; lean_object* v_fileMap_4900_; lean_object* v_currRecDepth_4901_; lean_object* v_cmdPos_4902_; lean_object* v_macroStack_4903_; lean_object* v_quotContext_x3f_4904_; lean_object* v_currMacroScope_4905_; lean_object* v_snap_x3f_4906_; lean_object* v_cancelTk_x3f_4907_; uint8_t v_suppressElabErrors_4908_; uint8_t v_checkDeprecated_4909_; lean_object* v_ref_4910_; lean_object* v___x_4911_; lean_object* v___y_4912_; uint8_t v___y_4913_; 
v_fileName_4899_ = lean_ctor_get(v_a_4872_, 0);
v_fileMap_4900_ = lean_ctor_get(v_a_4872_, 1);
v_currRecDepth_4901_ = lean_ctor_get(v_a_4872_, 2);
v_cmdPos_4902_ = lean_ctor_get(v_a_4872_, 3);
v_macroStack_4903_ = lean_ctor_get(v_a_4872_, 4);
v_quotContext_x3f_4904_ = lean_ctor_get(v_a_4872_, 5);
v_currMacroScope_4905_ = lean_ctor_get(v_a_4872_, 6);
v_snap_x3f_4906_ = lean_ctor_get(v_a_4872_, 8);
v_cancelTk_x3f_4907_ = lean_ctor_get(v_a_4872_, 9);
v_suppressElabErrors_4908_ = lean_ctor_get_uint8(v_a_4872_, sizeof(void*)*10);
v_checkDeprecated_4909_ = lean_ctor_get_uint8(v_a_4872_, sizeof(void*)*10 + 1);
v_ref_4910_ = l_Lean_replaceRef(v_kw_4886_, v___y_4897_);
lean_dec(v___y_4897_);
lean_dec(v_kw_4886_);
lean_inc(v_cancelTk_x3f_4907_);
lean_inc(v_snap_x3f_4906_);
lean_inc(v_currMacroScope_4905_);
lean_inc(v_quotContext_x3f_4904_);
lean_inc(v_macroStack_4903_);
lean_inc(v_cmdPos_4902_);
lean_inc(v_currRecDepth_4901_);
lean_inc_ref(v_fileMap_4900_);
lean_inc_ref(v_fileName_4899_);
v___x_4911_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_4911_, 0, v_fileName_4899_);
lean_ctor_set(v___x_4911_, 1, v_fileMap_4900_);
lean_ctor_set(v___x_4911_, 2, v_currRecDepth_4901_);
lean_ctor_set(v___x_4911_, 3, v_cmdPos_4902_);
lean_ctor_set(v___x_4911_, 4, v_macroStack_4903_);
lean_ctor_set(v___x_4911_, 5, v_quotContext_x3f_4904_);
lean_ctor_set(v___x_4911_, 6, v_currMacroScope_4905_);
lean_ctor_set(v___x_4911_, 7, v_ref_4910_);
lean_ctor_set(v___x_4911_, 8, v_snap_x3f_4906_);
lean_ctor_set(v___x_4911_, 9, v_cancelTk_x3f_4907_);
lean_ctor_set_uint8(v___x_4911_, sizeof(void*)*10, v_suppressElabErrors_4908_);
lean_ctor_set_uint8(v___x_4911_, sizeof(void*)*10 + 1, v_checkDeprecated_4909_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand_spec__0(v___x_4895_, v___x_4896_, v___x_4896_, v___x_4880_, v___y_4894_, v___y_4893_, v___y_4892_, v_cfg_4890_, v___x_4911_, v_a_4873_);
v___y_4912_ = _res.v0;
v___y_4913_ = _res.v1;
}
if (v___y_4913_ == 0)
{
lean_object* v___x_4914_; lean_object* v___y_4915_; uint8_t v___y_4916_; 
lean_inc(v___y_4912_);
v___x_4914_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_4914_, 0, v___y_4912_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_stx_4871_, v___y_4912_, v___x_4914_, v___x_4911_, v_a_4873_);
v___y_4915_ = _res.v0;
v___y_4916_ = _res.v1;
}
lean_dec_ref_known(v___x_4911_, 10);
struct lean_results_1 _res = {v___y_4915_, v___y_4916_};
return _res;
}
else
{
uint8_t v_tag_4917_; 
lean_dec_ref_known(v___x_4911_, 10);
lean_dec(v_stx_4871_);
v_tag_4917_ = 1;
struct lean_results_1 _res = {v___y_4912_, v_tag_4917_};
return _res;
}
}
else
{
uint8_t v_tag_4918_; 
lean_dec(v___y_4894_);
lean_dec(v___y_4893_);
lean_dec(v___y_4892_);
lean_dec(v_cfg_4890_);
lean_dec(v_kw_4886_);
lean_dec(v_stx_4871_);
v_tag_4918_ = 1;
struct lean_results_1 _res = {v___y_4897_, v_tag_4918_};
return _res;
}
}
v___jp_4919_:
{
lean_object* v___x_4922_; 
v___x_4922_ = l_Lean_Syntax_getOptional_x3f(v___x_4882_);
lean_dec(v___x_4882_);
if (!lean_is_scalar(v___x_4922_))
{
lean_object* v_val_4924_; lean_object* v___x_4926_; uint8_t v_isShared_4927_; uint8_t v_isSharedCheck_4931_; 
v_val_4924_ = lean_ctor_get(v___x_4922_, 0);
v_isSharedCheck_4931_ = !lean_is_exclusive(v___x_4922_);
if (v_isSharedCheck_4931_ == 0)
{
v___x_4926_ = v___x_4922_;
v_isShared_4927_ = v_isSharedCheck_4931_;
goto v_resetjp_4925_;
}
else
{
lean_inc(v_val_4924_);
lean_dec(v___x_4922_);
v___x_4926_ = lean_box(0);
v_isShared_4927_ = v_isSharedCheck_4931_;
goto v_resetjp_4925_;
}
v_resetjp_4925_:
{
lean_object* v___x_4929_; 
if (v_isShared_4927_ == 0)
{
v___x_4929_ = v___x_4926_;
goto v_reusejp_4928_;
}
else
{
lean_object* v_reuseFailAlloc_4930_; 
v_reuseFailAlloc_4930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4930_, 0, v_val_4924_);
v___x_4929_ = v_reuseFailAlloc_4930_;
goto v_reusejp_4928_;
}
v_reusejp_4928_:
{
v___y_4892_ = v___y_4920_;
v___y_4893_ = v___y_4921_;
v___y_4894_ = v___x_4929_;
goto v___jp_4891_;
}
}
}
else
{
lean_object* v___x_4923_; 
v___x_4923_ = lean_box(0);
v___y_4892_ = v___y_4920_;
v___y_4893_ = v___y_4921_;
v___y_4894_ = v___x_4923_;
goto v___jp_4891_;
}
}
v___jp_4932_:
{
lean_object* v___x_4934_; 
v___x_4934_ = l_Lean_Syntax_getOptional_x3f(v___x_4884_);
lean_dec(v___x_4884_);
if (!lean_is_scalar(v___x_4934_))
{
lean_object* v_val_4936_; lean_object* v___x_4938_; uint8_t v_isShared_4939_; uint8_t v_isSharedCheck_4943_; 
v_val_4936_ = lean_ctor_get(v___x_4934_, 0);
v_isSharedCheck_4943_ = !lean_is_exclusive(v___x_4934_);
if (v_isSharedCheck_4943_ == 0)
{
v___x_4938_ = v___x_4934_;
v_isShared_4939_ = v_isSharedCheck_4943_;
goto v_resetjp_4937_;
}
else
{
lean_inc(v_val_4936_);
lean_dec(v___x_4934_);
v___x_4938_ = lean_box(0);
v_isShared_4939_ = v_isSharedCheck_4943_;
goto v_resetjp_4937_;
}
v_resetjp_4937_:
{
lean_object* v___x_4941_; 
if (v_isShared_4939_ == 0)
{
v___x_4941_ = v___x_4938_;
goto v_reusejp_4940_;
}
else
{
lean_object* v_reuseFailAlloc_4942_; 
v_reuseFailAlloc_4942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4942_, 0, v_val_4936_);
v___x_4941_ = v_reuseFailAlloc_4942_;
goto v_reusejp_4940_;
}
v_reusejp_4940_:
{
v___y_4920_ = v___y_4933_;
v___y_4921_ = v___x_4941_;
goto v___jp_4919_;
}
}
}
else
{
lean_object* v___x_4935_; 
v___x_4935_ = lean_box(0);
v___y_4920_ = v___y_4933_;
v___y_4921_ = v___x_4935_;
goto v___jp_4919_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___boxed(lean_object* v_stx_4954_, lean_object* v_a_4955_, lean_object* v_a_4956_, lean_object* v_a_4957_){
_start:
{
lean_object* v_res_4958_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand(v_stx_4954_, v_a_4955_, v_a_4956_);
v_res_4958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4958_, 0, _res.v0);
}
lean_dec(v_a_4956_);
lean_dec_ref(v_a_4955_);
return v_res_4958_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1(){
_start:
{
lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; 
v___x_4964_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4965_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___closed__1));
v___x_4966_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___closed__1));
v___x_4967_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4964_, v___x_4965_, v___x_4966_, v___x_4967_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___boxed(lean_object* v_a_4970_){
_start:
{
lean_object* v_res_4971_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1();
v_res_4971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4971_, 0, _res.v0);
}
return v_res_4971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0_spec__0(lean_object* v_tyName_4972_, lean_object* v_id_4973_, lean_object* v_ty_4974_, lean_object* v_config_4975_, lean_object* v_a_4976_, lean_object* v_a_4977_){
_start:
{
lean_object* v___y_4980_; lean_object* v___y_4981_; lean_object* v___y_4982_; lean_object* v___y_4983_; lean_object* v___y_4984_; lean_object* v___y_4985_; lean_object* v___y_5021_; lean_object* v___y_5022_; lean_object* v___y_5023_; lean_object* v___y_5024_; lean_object* v___y_5025_; lean_object* v___y_5026_; lean_object* v___y_5027_; lean_object* v___y_5028_; lean_object* v___y_5029_; lean_object* v___x_5049_; lean_object* v_whereInfo_5051_; lean_object* v_fs_5052_; lean_object* v_wds_x3f_5053_; lean_object* v___y_5054_; lean_object* v___y_5055_; lean_object* v___x_5074_; uint8_t v___x_5075_; 
v___x_5049_ = l_Lake_InputDirConfig_instConfigInfo;
v___x_5074_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__4));
lean_inc(v_config_4975_);
v___x_5075_ = l_Lean_Syntax_isOfKind(v_config_4975_, v___x_5074_);
if (v___x_5075_ == 0)
{
lean_object* v___x_5076_; lean_object* v___y_5077_; uint8_t v___y_5078_; 
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5076_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5076_, v_a_4976_, v_a_4977_);
v___y_5077_ = _res.v0;
v___y_5078_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5077_, v___y_5078_};
return _res;
}
else
{
lean_object* v___x_5079_; lean_object* v___x_5080_; uint8_t v___x_5081_; 
v___x_5079_ = lean_unsigned_to_nat(0u);
v___x_5080_ = l_Lean_Syntax_getArg(v_config_4975_, v___x_5079_);
lean_inc(v___x_5080_);
v___x_5081_ = l_Lean_Syntax_matchesNull(v___x_5080_, v___x_5079_);
if (v___x_5081_ == 0)
{
lean_object* v___x_5082_; uint8_t v___x_5083_; 
v___x_5082_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_5080_);
v___x_5083_ = l_Lean_Syntax_matchesNull(v___x_5080_, v___x_5082_);
if (v___x_5083_ == 0)
{
lean_object* v___x_5084_; lean_object* v___y_5085_; uint8_t v___y_5086_; 
lean_dec(v___x_5080_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5084_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5084_, v_a_4976_, v_a_4977_);
v___y_5085_ = _res.v0;
v___y_5086_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5085_, v___y_5086_};
return _res;
}
else
{
lean_object* v___x_5087_; lean_object* v___x_5088_; uint8_t v___x_5089_; 
v___x_5087_ = l_Lean_Syntax_getArg(v___x_5080_, v___x_5079_);
lean_dec(v___x_5080_);
v___x_5088_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__8));
lean_inc(v___x_5087_);
v___x_5089_ = l_Lean_Syntax_isOfKind(v___x_5087_, v___x_5088_);
if (v___x_5089_ == 0)
{
lean_object* v___x_5090_; uint8_t v___x_5091_; 
v___x_5090_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__10));
lean_inc(v___x_5087_);
v___x_5091_ = l_Lean_Syntax_isOfKind(v___x_5087_, v___x_5090_);
if (v___x_5091_ == 0)
{
lean_object* v___x_5092_; lean_object* v___y_5093_; uint8_t v___y_5094_; 
lean_dec(v___x_5087_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5092_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5092_, v_a_4976_, v_a_4977_);
v___y_5093_ = _res.v0;
v___y_5094_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5093_, v___y_5094_};
return _res;
}
else
{
lean_object* v___x_5095_; lean_object* v___x_5096_; uint8_t v___x_5097_; 
v___x_5095_ = l_Lean_Syntax_getArg(v___x_5087_, v___x_5079_);
v___x_5096_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__12));
lean_inc(v___x_5095_);
v___x_5097_ = l_Lean_Syntax_isOfKind(v___x_5095_, v___x_5096_);
if (v___x_5097_ == 0)
{
lean_object* v___x_5098_; lean_object* v___y_5099_; uint8_t v___y_5100_; 
lean_dec(v___x_5095_);
lean_dec(v___x_5087_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5098_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5098_, v_a_4976_, v_a_4977_);
v___y_5099_ = _res.v0;
v___y_5100_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5099_, v___y_5100_};
return _res;
}
else
{
lean_object* v___x_5101_; lean_object* v___x_5102_; uint8_t v___x_5103_; 
v___x_5101_ = l_Lean_Syntax_getArg(v___x_5095_, v___x_5082_);
v___x_5102_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_5101_);
v___x_5103_ = l_Lean_Syntax_isOfKind(v___x_5101_, v___x_5102_);
if (v___x_5103_ == 0)
{
lean_object* v___x_5104_; lean_object* v___y_5105_; uint8_t v___y_5106_; 
lean_dec(v___x_5101_);
lean_dec(v___x_5095_);
lean_dec(v___x_5087_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5104_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5104_, v_a_4976_, v_a_4977_);
v___y_5105_ = _res.v0;
v___y_5106_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5105_, v___y_5106_};
return _res;
}
else
{
lean_object* v_tk_5107_; lean_object* v___x_5108_; lean_object* v_wds_x3f_5110_; lean_object* v___y_5111_; lean_object* v___y_5112_; lean_object* v___x_5116_; uint8_t v___x_5117_; 
v_tk_5107_ = l_Lean_Syntax_getArg(v___x_5095_, v___x_5079_);
lean_dec(v___x_5095_);
v___x_5108_ = l_Lean_Syntax_getArg(v___x_5101_, v___x_5079_);
lean_dec(v___x_5101_);
v___x_5116_ = l_Lean_Syntax_getArg(v___x_5087_, v___x_5082_);
lean_dec(v___x_5087_);
v___x_5117_ = l_Lean_Syntax_isNone(v___x_5116_);
if (v___x_5117_ == 0)
{
uint8_t v___x_5118_; 
lean_inc(v___x_5116_);
v___x_5118_ = l_Lean_Syntax_matchesNull(v___x_5116_, v___x_5082_);
if (v___x_5118_ == 0)
{
lean_object* v___x_5119_; lean_object* v___y_5120_; uint8_t v___y_5121_; 
lean_dec(v___x_5116_);
lean_dec(v___x_5108_);
lean_dec(v_tk_5107_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5119_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5119_, v_a_4976_, v_a_4977_);
v___y_5120_ = _res.v0;
v___y_5121_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5120_, v___y_5121_};
return _res;
}
else
{
lean_object* v_wds_x3f_5122_; lean_object* v___x_5123_; uint8_t v___x_5124_; 
v_wds_x3f_5122_ = l_Lean_Syntax_getArg(v___x_5116_, v___x_5079_);
lean_dec(v___x_5116_);
v___x_5123_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_5122_);
v___x_5124_ = l_Lean_Syntax_isOfKind(v_wds_x3f_5122_, v___x_5123_);
if (v___x_5124_ == 0)
{
lean_object* v___x_5125_; lean_object* v___y_5126_; uint8_t v___y_5127_; 
lean_dec(v_wds_x3f_5122_);
lean_dec(v___x_5108_);
lean_dec(v_tk_5107_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5125_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5125_, v_a_4976_, v_a_4977_);
v___y_5126_ = _res.v0;
v___y_5127_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5126_, v___y_5127_};
return _res;
}
else
{
lean_object* v___x_5128_; 
lean_dec(v_config_4975_);
v___x_5128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5128_, 0, v_wds_x3f_5122_);
v_wds_x3f_5110_ = v___x_5128_;
v___y_5111_ = v_a_4976_;
v___y_5112_ = v_a_4977_;
goto v___jp_5109_;
}
}
}
else
{
lean_object* v___x_5129_; 
lean_dec(v___x_5116_);
lean_dec(v_config_4975_);
v___x_5129_ = lean_box(0);
v_wds_x3f_5110_ = v___x_5129_;
v___y_5111_ = v_a_4976_;
v___y_5112_ = v_a_4977_;
goto v___jp_5109_;
}
v___jp_5109_:
{
lean_object* v_fs_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; 
v_fs_5113_ = l_Lean_Syntax_getArgs(v___x_5108_);
lean_dec(v___x_5108_);
v___x_5114_ = l_Lean_Syntax_getHeadInfo(v_tk_5107_);
lean_dec(v_tk_5107_);
v___x_5115_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_5113_);
lean_dec_ref(v_fs_5113_);
v_whereInfo_5051_ = v___x_5114_;
v_fs_5052_ = v___x_5115_;
v_wds_x3f_5053_ = v_wds_x3f_5110_;
v___y_5054_ = v___y_5111_;
v___y_5055_ = v___y_5112_;
goto v___jp_5050_;
}
}
}
}
}
else
{
lean_object* v___x_5130_; lean_object* v___x_5131_; uint8_t v___x_5132_; 
v___x_5130_ = l_Lean_Syntax_getArg(v___x_5087_, v___x_5082_);
v___x_5131_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__14));
lean_inc(v___x_5130_);
v___x_5132_ = l_Lean_Syntax_isOfKind(v___x_5130_, v___x_5131_);
if (v___x_5132_ == 0)
{
lean_object* v___x_5133_; lean_object* v___y_5134_; uint8_t v___y_5135_; 
lean_dec(v___x_5130_);
lean_dec(v___x_5087_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5133_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5133_, v_a_4976_, v_a_4977_);
v___y_5134_ = _res.v0;
v___y_5135_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5134_, v___y_5135_};
return _res;
}
else
{
lean_object* v_tk_5136_; lean_object* v___x_5137_; lean_object* v_wds_x3f_5139_; lean_object* v___y_5140_; lean_object* v___y_5141_; lean_object* v___x_5145_; lean_object* v___x_5146_; uint8_t v___x_5147_; 
v_tk_5136_ = l_Lean_Syntax_getArg(v___x_5087_, v___x_5079_);
v___x_5137_ = l_Lean_Syntax_getArg(v___x_5130_, v___x_5079_);
lean_dec(v___x_5130_);
v___x_5145_ = lean_unsigned_to_nat(2u);
v___x_5146_ = l_Lean_Syntax_getArg(v___x_5087_, v___x_5145_);
lean_dec(v___x_5087_);
v___x_5147_ = l_Lean_Syntax_isNone(v___x_5146_);
if (v___x_5147_ == 0)
{
uint8_t v___x_5148_; 
lean_inc(v___x_5146_);
v___x_5148_ = l_Lean_Syntax_matchesNull(v___x_5146_, v___x_5082_);
if (v___x_5148_ == 0)
{
lean_object* v___x_5149_; lean_object* v___y_5150_; uint8_t v___y_5151_; 
lean_dec(v___x_5146_);
lean_dec(v___x_5137_);
lean_dec(v_tk_5136_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5149_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5149_, v_a_4976_, v_a_4977_);
v___y_5150_ = _res.v0;
v___y_5151_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5150_, v___y_5151_};
return _res;
}
else
{
lean_object* v_wds_x3f_5152_; lean_object* v___x_5153_; uint8_t v___x_5154_; 
v_wds_x3f_5152_ = l_Lean_Syntax_getArg(v___x_5146_, v___x_5079_);
lean_dec(v___x_5146_);
v___x_5153_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_5152_);
v___x_5154_ = l_Lean_Syntax_isOfKind(v_wds_x3f_5152_, v___x_5153_);
if (v___x_5154_ == 0)
{
lean_object* v___x_5155_; lean_object* v___y_5156_; uint8_t v___y_5157_; 
lean_dec(v_wds_x3f_5152_);
lean_dec(v___x_5137_);
lean_dec(v_tk_5136_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
lean_dec(v_tyName_4972_);
v___x_5155_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__6);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_config_4975_, v___x_5155_, v_a_4976_, v_a_4977_);
v___y_5156_ = _res.v0;
v___y_5157_ = _res.v1;
}
lean_dec(v_config_4975_);
struct lean_results_1 _res = {v___y_5156_, v___y_5157_};
return _res;
}
else
{
lean_object* v___x_5158_; 
lean_dec(v_config_4975_);
v___x_5158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5158_, 0, v_wds_x3f_5152_);
v_wds_x3f_5139_ = v___x_5158_;
v___y_5140_ = v_a_4976_;
v___y_5141_ = v_a_4977_;
goto v___jp_5138_;
}
}
}
else
{
lean_object* v___x_5159_; 
lean_dec(v___x_5146_);
lean_dec(v_config_4975_);
v___x_5159_ = lean_box(0);
v_wds_x3f_5139_ = v___x_5159_;
v___y_5140_ = v_a_4976_;
v___y_5141_ = v_a_4977_;
goto v___jp_5138_;
}
v___jp_5138_:
{
lean_object* v_fs_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; 
v_fs_5142_ = l_Lean_Syntax_getArgs(v___x_5137_);
lean_dec(v___x_5137_);
v___x_5143_ = l_Lean_Syntax_getHeadInfo(v_tk_5136_);
lean_dec(v_tk_5136_);
v___x_5144_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_5142_);
lean_dec_ref(v_fs_5142_);
v_whereInfo_5051_ = v___x_5143_;
v_fs_5052_ = v___x_5144_;
v_wds_x3f_5053_ = v_wds_x3f_5139_;
v___y_5054_ = v___y_5140_;
v___y_5055_ = v___y_5141_;
goto v___jp_5050_;
}
}
}
}
}
else
{
lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; 
lean_dec(v___x_5080_);
lean_dec(v_config_4975_);
v___x_5160_ = lean_box(2);
v___x_5161_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_5162_ = lean_box(0);
v_whereInfo_5051_ = v___x_5160_;
v_fs_5052_ = v___x_5161_;
v_wds_x3f_5053_ = v___x_5162_;
v___y_5054_ = v_a_4976_;
v___y_5055_ = v_a_4977_;
goto v___jp_5050_;
}
}
v___jp_4979_:
{
lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; uint8_t v_tag_5019_; 
v___x_4986_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
lean_inc_ref_n(v___y_4985_, 5);
lean_inc_ref_n(v___y_4982_, 6);
lean_inc_ref_n(v___y_4983_, 6);
v___x_4987_ = l_Lean_Name_mkStr4(v___y_4983_, v___y_4982_, v___y_4985_, v___x_4986_);
v___x_4988_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_4989_ = l_Lean_Name_mkStr4(v___y_4983_, v___y_4982_, v___y_4985_, v___x_4988_);
v___x_4990_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_4991_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_4981_, 8);
v___x_4992_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4992_, 0, v___y_4981_);
lean_ctor_set(v___x_4992_, 1, v___x_4990_);
lean_ctor_set(v___x_4992_, 2, v___x_4991_);
lean_inc_ref_n(v___x_4992_, 8);
v___x_4993_ = l_Lean_Syntax_node7(v___y_4981_, v___x_4989_, v___x_4992_, v___x_4992_, v___x_4992_, v___x_4992_, v___x_4992_, v___x_4992_, v___x_4992_);
v___x_4994_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_4995_ = l_Lean_Name_mkStr4(v___y_4983_, v___y_4982_, v___y_4985_, v___x_4994_);
v___x_4996_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_4997_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4997_, 0, v___y_4981_);
lean_ctor_set(v___x_4997_, 1, v___x_4996_);
v___x_4998_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_4999_ = l_Lean_Name_mkStr4(v___y_4983_, v___y_4982_, v___y_4985_, v___x_4998_);
v___x_5000_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
lean_inc_n(v___y_4984_, 2);
v___x_5001_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5001_, 0, v___y_4984_);
lean_ctor_set(v___x_5001_, 1, v___x_4990_);
lean_ctor_set(v___x_5001_, 2, v___x_5000_);
v___x_5002_ = lean_unsigned_to_nat(2u);
v___x_5003_ = lean_mk_empty_array_with_capacity(v___x_5002_);
v___x_5004_ = lean_array_push(v___x_5003_, v_id_4973_);
v___x_5005_ = lean_array_push(v___x_5004_, v___x_5001_);
v___x_5006_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5006_, 0, v___y_4984_);
lean_ctor_set(v___x_5006_, 1, v___x_4999_);
lean_ctor_set(v___x_5006_, 2, v___x_5005_);
v___x_5007_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_5008_ = l_Lean_Name_mkStr4(v___y_4983_, v___y_4982_, v___y_4985_, v___x_5007_);
v___x_5009_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_5010_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
v___x_5011_ = l_Lean_Name_mkStr4(v___y_4983_, v___y_4982_, v___x_5009_, v___x_5010_);
v___x_5012_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_5013_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5013_, 0, v___y_4981_);
lean_ctor_set(v___x_5013_, 1, v___x_5012_);
v___x_5014_ = l_Lean_Syntax_node2(v___y_4981_, v___x_5011_, v___x_5013_, v_ty_4974_);
v___x_5015_ = l_Lean_Syntax_node1(v___y_4981_, v___x_4990_, v___x_5014_);
v___x_5016_ = l_Lean_Syntax_node2(v___y_4981_, v___x_5008_, v___x_4992_, v___x_5015_);
v___x_5017_ = l_Lean_Syntax_node5(v___y_4981_, v___x_4995_, v___x_4997_, v___x_5006_, v___x_5016_, v___y_4980_, v___x_4992_);
v___x_5018_ = l_Lean_Syntax_node2(v___y_4981_, v___x_4987_, v___x_4993_, v___x_5017_);
v_tag_5019_ = 0;
struct lean_results_1 _res = {v___x_5018_, v_tag_5019_};
return _res;
}
v___jp_5020_:
{
lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; lean_object* v___x_5036_; lean_object* v___x_5037_; lean_object* v___y_5038_; uint8_t v___y_5039_; 
v___x_5030_ = l_Lean_mkOptionalNode(v___y_5029_);
v___x_5031_ = lean_unsigned_to_nat(3u);
v___x_5032_ = lean_mk_empty_array_with_capacity(v___x_5031_);
v___x_5033_ = lean_array_push(v___x_5032_, v___y_5027_);
v___x_5034_ = lean_array_push(v___x_5033_, v___y_5026_);
v___x_5035_ = lean_array_push(v___x_5034_, v___x_5030_);
v___x_5036_ = lean_box(2);
lean_inc(v___y_5021_);
v___x_5037_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5037_, 0, v___x_5036_);
lean_ctor_set(v___x_5037_, 1, v___y_5021_);
lean_ctor_set(v___x_5037_, 2, v___x_5035_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_5025_);
v___y_5038_ = _res.v0;
v___y_5039_ = _res.v1;
}
if (v___y_5039_ == 0)
{
uint8_t v___x_5040_; lean_object* v___x_5041_; lean_object* v___y_5042_; uint8_t v___y_5043_; 
v___x_5040_ = 0;
v___x_5041_ = l_Lean_SourceInfo_fromRef(v___y_5038_, v___x_5040_);
lean_dec(v___y_5038_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_5025_);
v___y_5042_ = _res.v0;
v___y_5043_ = _res.v1;
}
if (v___y_5043_ == 0)
{
lean_object* v_quotContext_x3f_5044_; 
lean_dec(v___y_5042_);
v_quotContext_x3f_5044_ = lean_ctor_get(v___y_5025_, 5);
if (!lean_is_scalar(v_quotContext_x3f_5044_))
{
v___y_4980_ = v___x_5037_;
v___y_4981_ = v___x_5041_;
v___y_4982_ = v___y_5023_;
v___y_4983_ = v___y_5024_;
v___y_4984_ = v___x_5036_;
v___y_4985_ = v___y_5028_;
goto v___jp_4979_;
}
else
{
lean_object* v___y_5045_; uint8_t v___y_5046_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v___y_5022_);
v___y_5045_ = _res.v0;
v___y_5046_ = _res.v1;
}
lean_dec(v___y_5045_);
v___y_4980_ = v___x_5037_;
v___y_4981_ = v___x_5041_;
v___y_4982_ = v___y_5023_;
v___y_4983_ = v___y_5024_;
v___y_4984_ = v___x_5036_;
v___y_4985_ = v___y_5028_;
goto v___jp_4979_;
}
}
else
{
uint8_t v_tag_5047_; 
lean_dec(v___x_5041_);
lean_dec_ref_known(v___x_5037_, 3);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
v_tag_5047_ = 1;
struct lean_results_1 _res = {v___y_5042_, v_tag_5047_};
return _res;
}
}
else
{
uint8_t v_tag_5048_; 
lean_dec_ref_known(v___x_5037_, 3);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
v_tag_5048_ = 1;
struct lean_results_1 _res = {v___y_5038_, v_tag_5048_};
return _res;
}
}
v___jp_5050_:
{
lean_object* v_fieldMap_5056_; lean_object* v___x_5057_; lean_object* v_whereTk_5058_; lean_object* v___y_5059_; uint8_t v___y_5060_; 
v_fieldMap_5056_ = lean_ctor_get(v___x_5049_, 1);
v___x_5057_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__0));
v_whereTk_5058_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_whereTk_5058_, 0, v_whereInfo_5051_);
lean_ctor_set(v_whereTk_5058_, 1, v___x_5057_);
{
struct lean_results_1 _res = l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(v_tyName_4972_, v_fieldMap_5056_, v_fs_5052_, v___y_5054_, v___y_5055_);
v___y_5059_ = _res.v0;
v___y_5060_ = _res.v1;
}
lean_dec_ref(v_fs_5052_);
if (v___y_5060_ == 0)
{
lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; 
v___x_5061_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_5062_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_5063_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_5064_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__2___closed__2));
if (!lean_is_scalar(v_wds_x3f_5053_))
{
lean_object* v_val_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5073_; 
v_val_5066_ = lean_ctor_get(v_wds_x3f_5053_, 0);
v_isSharedCheck_5073_ = !lean_is_exclusive(v_wds_x3f_5053_);
if (v_isSharedCheck_5073_ == 0)
{
v___x_5068_ = v_wds_x3f_5053_;
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_val_5066_);
lean_dec(v_wds_x3f_5053_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5071_; 
if (v_isShared_5069_ == 0)
{
v___x_5071_ = v___x_5068_;
goto v_reusejp_5070_;
}
else
{
lean_object* v_reuseFailAlloc_5072_; 
v_reuseFailAlloc_5072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5072_, 0, v_val_5066_);
v___x_5071_ = v_reuseFailAlloc_5072_;
goto v_reusejp_5070_;
}
v_reusejp_5070_:
{
v___y_5021_ = v___x_5064_;
v___y_5022_ = v___y_5055_;
v___y_5023_ = v___x_5062_;
v___y_5024_ = v___x_5061_;
v___y_5025_ = v___y_5054_;
v___y_5026_ = v___y_5059_;
v___y_5027_ = v_whereTk_5058_;
v___y_5028_ = v___x_5063_;
v___y_5029_ = v___x_5071_;
goto v___jp_5020_;
}
}
}
else
{
lean_object* v___x_5065_; 
v___x_5065_ = lean_box(0);
v___y_5021_ = v___x_5064_;
v___y_5022_ = v___y_5055_;
v___y_5023_ = v___x_5062_;
v___y_5024_ = v___x_5061_;
v___y_5025_ = v___y_5054_;
v___y_5026_ = v___y_5059_;
v___y_5027_ = v_whereTk_5058_;
v___y_5028_ = v___x_5063_;
v___y_5029_ = v___x_5065_;
goto v___jp_5020_;
}
}
else
{
lean_dec_ref_known(v_whereTk_5058_, 2);
lean_dec(v_wds_x3f_5053_);
lean_dec(v_ty_4974_);
lean_dec(v_id_4973_);
struct lean_results_1 _res = {v___y_5059_, v___y_5060_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0_spec__0___boxed(lean_object* v_tyName_5163_, lean_object* v_id_5164_, lean_object* v_ty_5165_, lean_object* v_config_5166_, lean_object* v_a_5167_, lean_object* v_a_5168_, lean_object* v_a_5169_){
_start:
{
lean_object* v_res_5170_; 
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0_spec__0(v_tyName_5163_, v_id_5164_, v_ty_5165_, v_config_5166_, v_a_5167_, v_a_5168_);
v_res_5170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5170_, 0, _res.v0);
}
lean_dec(v_a_5168_);
lean_dec_ref(v_a_5167_);
return v_res_5170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0(lean_object* v_tyName_5171_, lean_object* v_attr_5172_, lean_object* v_kind_5173_, lean_object* v_delTyName_5174_, lean_object* v_doc_x3f_5175_, lean_object* v_attrs_x3f_5176_, lean_object* v_nameStx_x3f_5177_, lean_object* v_cfg_5178_, lean_object* v_a_5179_, lean_object* v_a_5180_){
_start:
{
lean_object* v___y_5183_; lean_object* v___y_5184_; lean_object* v___y_5185_; lean_object* v___y_5186_; lean_object* v___y_5187_; lean_object* v___y_5188_; lean_object* v___y_5189_; lean_object* v___y_5190_; lean_object* v___y_5191_; lean_object* v___y_5192_; lean_object* v___y_5193_; lean_object* v___y_5194_; lean_object* v___y_5195_; lean_object* v___y_5196_; lean_object* v___y_5197_; lean_object* v___y_5198_; lean_object* v___y_5199_; lean_object* v___y_5200_; lean_object* v___y_5201_; lean_object* v___y_5202_; lean_object* v___y_5203_; lean_object* v___y_5204_; lean_object* v___y_5205_; lean_object* v___y_5206_; lean_object* v___y_5207_; lean_object* v___y_5208_; lean_object* v___y_5209_; lean_object* v___y_5210_; lean_object* v___y_5211_; lean_object* v___y_5212_; lean_object* v___y_5302_; lean_object* v___y_5303_; lean_object* v___y_5304_; lean_object* v___y_5305_; lean_object* v___y_5306_; lean_object* v___y_5307_; lean_object* v___y_5308_; lean_object* v___y_5309_; lean_object* v___y_5310_; lean_object* v___y_5311_; lean_object* v___y_5312_; lean_object* v___y_5313_; lean_object* v___y_5314_; lean_object* v___y_5315_; lean_object* v___y_5316_; lean_object* v_a_5317_; lean_object* v___y_5398_; uint8_t v___y_5399_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_5179_);
v___y_5398_ = _res.v0;
v___y_5399_ = _res.v1;
}
if (v___y_5399_ == 0)
{
uint8_t v___x_5400_; lean_object* v___y_5402_; lean_object* v___y_5403_; lean_object* v___y_5404_; lean_object* v___y_5405_; lean_object* v___y_5406_; lean_object* v___y_5407_; lean_object* v___y_5408_; lean_object* v___y_5409_; lean_object* v___y_5410_; lean_object* v___y_5411_; lean_object* v___y_5412_; lean_object* v___y_5413_; lean_object* v___y_5414_; lean_object* v___y_5415_; lean_object* v___y_5416_; lean_object* v___y_5444_; lean_object* v___y_5445_; lean_object* v___y_5446_; lean_object* v___y_5447_; lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v_a_5451_; lean_object* v___x_5477_; lean_object* v___y_5478_; uint8_t v___y_5479_; 
v___x_5400_ = 0;
v___x_5477_ = l_Lean_SourceInfo_fromRef(v___y_5398_, v___x_5400_);
lean_dec(v___y_5398_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_5179_);
v___y_5478_ = _res.v0;
v___y_5479_ = _res.v1;
}
if (v___y_5479_ == 0)
{
lean_object* v_quotContext_x3f_5480_; lean_object* v_a_5482_; 
v_quotContext_x3f_5480_ = lean_ctor_get(v_a_5179_, 5);
if (!lean_is_scalar(v_quotContext_x3f_5480_))
{
lean_object* v_val_5515_; 
v_val_5515_ = lean_ctor_get(v_quotContext_x3f_5480_, 0);
lean_inc(v_val_5515_);
v_a_5482_ = v_val_5515_;
goto v___jp_5481_;
}
else
{
lean_object* v___y_5513_; uint8_t v___y_5514_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_5180_);
v___y_5513_ = _res.v0;
v___y_5514_ = _res.v1;
}
v_a_5482_ = v___y_5513_;
goto v___jp_5481_;
}
v___jp_5481_:
{
lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5486_; lean_object* v___x_5487_; lean_object* v___y_5488_; uint8_t v___y_5489_; 
v___x_5483_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__18);
v___x_5484_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__19));
v___x_5485_ = l_Lean_addMacroScope(v_a_5482_, v___x_5484_, v___y_5478_);
v___x_5486_ = lean_box(0);
v___x_5487_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5487_, 0, v___x_5477_);
lean_ctor_set(v___x_5487_, 1, v___x_5483_);
lean_ctor_set(v___x_5487_, 2, v___x_5485_);
lean_ctor_set(v___x_5487_, 3, v___x_5486_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v_nameStx_x3f_5177_, v_a_5179_, v_a_5180_);
v___y_5488_ = _res.v0;
v___y_5489_ = _res.v1;
}
if (v___y_5489_ == 0)
{
lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v___x_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___y_5496_; uint8_t v___y_5497_; 
v___x_5490_ = l_Lean_TSyntax_getId(v___y_5488_);
lean_inc(v___y_5488_);
v___x_5491_ = l_Lake_Name_quoteFrom(v___y_5488_, v___x_5490_, v___x_5400_);
v___x_5492_ = lean_unsigned_to_nat(1u);
v___x_5493_ = lean_mk_empty_array_with_capacity(v___x_5492_);
lean_inc(v___x_5491_);
v___x_5494_ = lean_array_push(v___x_5493_, v___x_5491_);
lean_inc(v_tyName_5171_);
v___x_5495_ = l_Lean_Syntax_mkCApp(v_tyName_5171_, v___x_5494_);
lean_inc(v_cfg_5178_);
lean_inc_ref(v___x_5487_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0_spec__0(v_tyName_5171_, v___x_5487_, v___x_5495_, v_cfg_5178_, v_a_5179_, v_a_5180_);
v___y_5496_ = _res.v0;
v___y_5497_ = _res.v1;
}
if (v___y_5497_ == 0)
{
lean_object* v___x_5498_; lean_object* v___y_5499_; uint8_t v___y_5500_; 
lean_inc(v___y_5496_);
v___x_5498_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_5498_, 0, v___y_5496_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_cfg_5178_, v___y_5496_, v___x_5498_, v_a_5179_, v_a_5180_);
v___y_5499_ = _res.v0;
v___y_5500_ = _res.v1;
}
if (v___y_5500_ == 0)
{
lean_object* v___y_5501_; uint8_t v___y_5502_; 
lean_dec(v___y_5499_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_attr_5172_, v___x_5400_, v_a_5179_);
v___y_5501_ = _res.v0;
v___y_5502_ = _res.v1;
}
if (v___y_5502_ == 0)
{
lean_object* v___y_5503_; uint8_t v___y_5504_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_5179_, v_a_5180_);
v___y_5503_ = _res.v0;
v___y_5504_ = _res.v1;
}
if (v___y_5504_ == 0)
{
lean_object* v___y_5505_; uint8_t v___y_5506_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_5179_);
v___y_5505_ = _res.v0;
v___y_5506_ = _res.v1;
}
if (v___y_5506_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_5480_))
{
lean_object* v_val_5509_; 
v_val_5509_ = lean_ctor_get(v_quotContext_x3f_5480_, 0);
lean_inc(v_val_5509_);
v___y_5444_ = v___y_5505_;
v___y_5445_ = v___y_5488_;
v___y_5446_ = v___x_5491_;
v___y_5447_ = v___x_5487_;
v___y_5448_ = v___x_5486_;
v___y_5449_ = v___y_5501_;
v___y_5450_ = v___y_5503_;
v_a_5451_ = v_val_5509_;
goto v___jp_5443_;
}
else
{
lean_object* v___y_5507_; uint8_t v___y_5508_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_5180_);
v___y_5507_ = _res.v0;
v___y_5508_ = _res.v1;
}
v___y_5444_ = v___y_5505_;
v___y_5445_ = v___y_5488_;
v___y_5446_ = v___x_5491_;
v___y_5447_ = v___x_5487_;
v___y_5448_ = v___x_5486_;
v___y_5449_ = v___y_5501_;
v___y_5450_ = v___y_5503_;
v_a_5451_ = v___y_5507_;
goto v___jp_5443_;
}
}
else
{
uint8_t v_tag_5510_; 
lean_dec(v___y_5503_);
lean_dec(v___y_5501_);
lean_dec(v___x_5491_);
lean_dec(v___y_5488_);
lean_dec_ref_known(v___x_5487_, 4);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
v_tag_5510_ = 1;
struct lean_results_1 _res = {v___y_5505_, v_tag_5510_};
return _res;
}
}
else
{
uint8_t v_tag_5511_; 
lean_dec(v___y_5501_);
lean_dec(v___x_5491_);
lean_dec(v___y_5488_);
lean_dec_ref_known(v___x_5487_, 4);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
v_tag_5511_ = 1;
struct lean_results_1 _res = {v___y_5503_, v_tag_5511_};
return _res;
}
}
else
{
lean_dec(v___x_5491_);
lean_dec(v___y_5488_);
lean_dec_ref_known(v___x_5487_, 4);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
struct lean_results_1 _res = {v___y_5501_, v___y_5502_};
return _res;
}
}
else
{
uint8_t v_tag_5512_; 
lean_dec(v___x_5491_);
lean_dec(v___y_5488_);
lean_dec_ref_known(v___x_5487_, 4);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
lean_dec(v_attr_5172_);
v_tag_5512_ = 1;
struct lean_results_1 _res = {v___y_5499_, v_tag_5512_};
return _res;
}
}
else
{
lean_dec(v___x_5491_);
lean_dec(v___y_5488_);
lean_dec_ref_known(v___x_5487_, 4);
lean_dec(v_cfg_5178_);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
lean_dec(v_attr_5172_);
struct lean_results_1 _res = {v___y_5496_, v___y_5497_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_5487_, 4);
lean_dec(v_cfg_5178_);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
lean_dec(v_attr_5172_);
lean_dec(v_tyName_5171_);
struct lean_results_1 _res = {v___y_5488_, v___y_5489_};
return _res;
}
}
}
else
{
uint8_t v_tag_5516_; 
lean_dec(v___x_5477_);
lean_dec(v_cfg_5178_);
lean_dec(v_nameStx_x3f_5177_);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
lean_dec(v_attr_5172_);
lean_dec(v_tyName_5171_);
v_tag_5516_ = 1;
struct lean_results_1 _res = {v___y_5478_, v_tag_5516_};
return _res;
}
v___jp_5401_:
{
lean_object* v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; lean_object* v___x_5425_; lean_object* v___x_5426_; lean_object* v___y_5427_; uint8_t v___y_5428_; 
lean_inc_ref(v___y_5406_);
lean_inc(v___y_5409_);
lean_inc_n(v___y_5411_, 3);
v___x_5417_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5417_, 0, v___y_5411_);
lean_ctor_set(v___x_5417_, 1, v___y_5409_);
lean_ctor_set(v___x_5417_, 2, v___y_5406_);
lean_inc_ref(v___x_5417_);
v___x_5418_ = l_Lean_Syntax_node1(v___y_5411_, v___y_5402_, v___x_5417_);
v___x_5419_ = l_Lean_Syntax_node2(v___y_5411_, v___y_5414_, v___y_5415_, v___x_5417_);
v___x_5420_ = l_Lean_Syntax_node2(v___y_5411_, v___y_5416_, v___x_5418_, v___x_5419_);
v___x_5421_ = lean_unsigned_to_nat(2u);
v___x_5422_ = lean_mk_empty_array_with_capacity(v___x_5421_);
v___x_5423_ = lean_array_push(v___x_5422_, v___y_5408_);
v___x_5424_ = lean_array_push(v___x_5423_, v___x_5420_);
v___x_5425_ = l_Lake_DSL_expandAttrs(v_attrs_x3f_5176_);
v___x_5426_ = l_Array_append___redArg(v___x_5424_, v___x_5425_);
lean_dec_ref(v___x_5425_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__3___redArg(v_delTyName_5174_, v___x_5400_, v_a_5179_);
v___y_5427_ = _res.v0;
v___y_5428_ = _res.v1;
}
if (v___y_5428_ == 0)
{
lean_object* v___y_5429_; uint8_t v___y_5430_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_5179_);
v___y_5429_ = _res.v0;
v___y_5430_ = _res.v1;
}
if (v___y_5430_ == 0)
{
lean_object* v___x_5431_; lean_object* v___y_5432_; uint8_t v___y_5433_; 
v___x_5431_ = l_Lake_Name_quoteFrom(v___y_5429_, v_kind_5173_, v___x_5400_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_5179_, v_a_5180_);
v___y_5432_ = _res.v0;
v___y_5433_ = _res.v1;
}
if (v___y_5433_ == 0)
{
lean_object* v___y_5434_; uint8_t v___y_5435_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_5179_);
v___y_5434_ = _res.v0;
v___y_5435_ = _res.v1;
}
if (v___y_5435_ == 0)
{
lean_object* v_quotContext_x3f_5436_; 
v_quotContext_x3f_5436_ = lean_ctor_get(v_a_5179_, 5);
if (!lean_is_scalar(v_quotContext_x3f_5436_))
{
lean_object* v_val_5439_; 
v_val_5439_ = lean_ctor_get(v_quotContext_x3f_5436_, 0);
lean_inc(v_val_5439_);
v___y_5302_ = v___y_5403_;
v___y_5303_ = v___y_5427_;
v___y_5304_ = v___y_5432_;
v___y_5305_ = v___y_5404_;
v___y_5306_ = v___x_5421_;
v___y_5307_ = v___y_5405_;
v___y_5308_ = v___y_5406_;
v___y_5309_ = v___y_5407_;
v___y_5310_ = v___y_5409_;
v___y_5311_ = v___y_5434_;
v___y_5312_ = v___y_5410_;
v___y_5313_ = v___x_5431_;
v___y_5314_ = v___x_5426_;
v___y_5315_ = v___y_5412_;
v___y_5316_ = v___y_5413_;
v_a_5317_ = v_val_5439_;
goto v___jp_5301_;
}
else
{
lean_object* v___y_5437_; uint8_t v___y_5438_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_5180_);
v___y_5437_ = _res.v0;
v___y_5438_ = _res.v1;
}
v___y_5302_ = v___y_5403_;
v___y_5303_ = v___y_5427_;
v___y_5304_ = v___y_5432_;
v___y_5305_ = v___y_5404_;
v___y_5306_ = v___x_5421_;
v___y_5307_ = v___y_5405_;
v___y_5308_ = v___y_5406_;
v___y_5309_ = v___y_5407_;
v___y_5310_ = v___y_5409_;
v___y_5311_ = v___y_5434_;
v___y_5312_ = v___y_5410_;
v___y_5313_ = v___x_5431_;
v___y_5314_ = v___x_5426_;
v___y_5315_ = v___y_5412_;
v___y_5316_ = v___y_5413_;
v_a_5317_ = v___y_5437_;
goto v___jp_5301_;
}
}
else
{
uint8_t v_tag_5440_; 
lean_dec(v___y_5432_);
lean_dec(v___x_5431_);
lean_dec(v___y_5427_);
lean_dec_ref(v___x_5426_);
lean_dec(v___y_5413_);
lean_dec(v___y_5412_);
lean_dec(v___y_5403_);
lean_dec(v_doc_x3f_5175_);
v_tag_5440_ = 1;
struct lean_results_1 _res = {v___y_5434_, v_tag_5440_};
return _res;
}
}
else
{
uint8_t v_tag_5441_; 
lean_dec(v___x_5431_);
lean_dec(v___y_5427_);
lean_dec_ref(v___x_5426_);
lean_dec(v___y_5413_);
lean_dec(v___y_5412_);
lean_dec(v___y_5403_);
lean_dec(v_doc_x3f_5175_);
v_tag_5441_ = 1;
struct lean_results_1 _res = {v___y_5432_, v_tag_5441_};
return _res;
}
}
else
{
uint8_t v_tag_5442_; 
lean_dec(v___y_5427_);
lean_dec_ref(v___x_5426_);
lean_dec(v___y_5413_);
lean_dec(v___y_5412_);
lean_dec(v___y_5403_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_kind_5173_);
v_tag_5442_ = 1;
struct lean_results_1 _res = {v___y_5429_, v_tag_5442_};
return _res;
}
}
else
{
lean_dec_ref(v___x_5426_);
lean_dec(v___y_5413_);
lean_dec(v___y_5412_);
lean_dec(v___y_5403_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_kind_5173_);
struct lean_results_1 _res = {v___y_5427_, v___y_5428_};
return _res;
}
}
v___jp_5443_:
{
lean_object* v___x_5452_; lean_object* v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; lean_object* v___x_5458_; lean_object* v___x_5459_; lean_object* v___x_5460_; lean_object* v___x_5461_; lean_object* v___x_5462_; lean_object* v___x_5463_; lean_object* v___x_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; lean_object* v___x_5467_; lean_object* v___y_5468_; uint8_t v___y_5469_; 
v___x_5452_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_5453_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_5454_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_5455_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__14));
v___x_5456_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__15));
v___x_5457_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_5458_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
lean_inc_n(v___y_5450_, 4);
v___x_5459_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5459_, 0, v___y_5450_);
lean_ctor_set(v___x_5459_, 1, v___x_5457_);
lean_ctor_set(v___x_5459_, 2, v___x_5458_);
lean_inc_ref(v___x_5459_);
v___x_5460_ = l_Lean_Syntax_node1(v___y_5450_, v___x_5456_, v___x_5459_);
v___x_5461_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__16));
v___x_5462_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_5463_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
v___x_5464_ = l_Lean_addMacroScope(v_a_5451_, v___x_5463_, v___y_5444_);
lean_inc(v___y_5448_);
v___x_5465_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5465_, 0, v___y_5450_);
lean_ctor_set(v___x_5465_, 1, v___x_5462_);
lean_ctor_set(v___x_5465_, 2, v___x_5464_);
lean_ctor_set(v___x_5465_, 3, v___y_5448_);
v___x_5466_ = l_Lean_Syntax_node2(v___y_5450_, v___x_5461_, v___x_5465_, v___x_5459_);
v___x_5467_ = l_Lean_Syntax_node2(v___y_5450_, v___x_5455_, v___x_5460_, v___x_5466_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___lam__0(v_a_5179_, v_a_5180_);
v___y_5468_ = _res.v0;
v___y_5469_ = _res.v1;
}
if (v___y_5469_ == 0)
{
lean_object* v___y_5470_; uint8_t v___y_5471_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_5179_);
v___y_5470_ = _res.v0;
v___y_5471_ = _res.v1;
}
if (v___y_5471_ == 0)
{
lean_object* v_quotContext_x3f_5472_; 
lean_dec(v___y_5470_);
v_quotContext_x3f_5472_ = lean_ctor_get(v_a_5179_, 5);
if (!lean_is_scalar(v_quotContext_x3f_5472_))
{
v___y_5402_ = v___x_5456_;
v___y_5403_ = v___y_5445_;
v___y_5404_ = v___x_5454_;
v___y_5405_ = v___y_5448_;
v___y_5406_ = v___x_5458_;
v___y_5407_ = v___x_5453_;
v___y_5408_ = v___x_5467_;
v___y_5409_ = v___x_5457_;
v___y_5410_ = v___x_5452_;
v___y_5411_ = v___y_5468_;
v___y_5412_ = v___y_5446_;
v___y_5413_ = v___y_5447_;
v___y_5414_ = v___x_5461_;
v___y_5415_ = v___y_5449_;
v___y_5416_ = v___x_5455_;
goto v___jp_5401_;
}
else
{
lean_object* v___y_5473_; uint8_t v___y_5474_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__1_spec__4___redArg(v_a_5180_);
v___y_5473_ = _res.v0;
v___y_5474_ = _res.v1;
}
lean_dec(v___y_5473_);
v___y_5402_ = v___x_5456_;
v___y_5403_ = v___y_5445_;
v___y_5404_ = v___x_5454_;
v___y_5405_ = v___y_5448_;
v___y_5406_ = v___x_5458_;
v___y_5407_ = v___x_5453_;
v___y_5408_ = v___x_5467_;
v___y_5409_ = v___x_5457_;
v___y_5410_ = v___x_5452_;
v___y_5411_ = v___y_5468_;
v___y_5412_ = v___y_5446_;
v___y_5413_ = v___y_5447_;
v___y_5414_ = v___x_5461_;
v___y_5415_ = v___y_5449_;
v___y_5416_ = v___x_5455_;
goto v___jp_5401_;
}
}
else
{
uint8_t v_tag_5475_; 
lean_dec(v___y_5468_);
lean_dec(v___x_5467_);
lean_dec(v___y_5449_);
lean_dec(v___y_5447_);
lean_dec(v___y_5446_);
lean_dec(v___y_5445_);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
v_tag_5475_ = 1;
struct lean_results_1 _res = {v___y_5470_, v_tag_5475_};
return _res;
}
}
else
{
uint8_t v_tag_5476_; 
lean_dec(v___x_5467_);
lean_dec(v___y_5449_);
lean_dec(v___y_5447_);
lean_dec(v___y_5446_);
lean_dec(v___y_5445_);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
v_tag_5476_ = 1;
struct lean_results_1 _res = {v___y_5468_, v_tag_5476_};
return _res;
}
}
}
else
{
uint8_t v_tag_5517_; 
lean_dec(v_cfg_5178_);
lean_dec(v_nameStx_x3f_5177_);
lean_dec(v_attrs_x3f_5176_);
lean_dec(v_doc_x3f_5175_);
lean_dec(v_delTyName_5174_);
lean_dec(v_kind_5173_);
lean_dec(v_attr_5172_);
lean_dec(v_tyName_5171_);
v_tag_5517_ = 1;
struct lean_results_1 _res = {v___y_5398_, v_tag_5517_};
return _res;
}
v___jp_5182_:
{
lean_object* v___x_5213_; lean_object* v___x_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___x_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; lean_object* v___x_5223_; lean_object* v___x_5224_; lean_object* v___x_5225_; lean_object* v___x_5226_; lean_object* v___x_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; lean_object* v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; lean_object* v___x_5252_; lean_object* v___x_5253_; lean_object* v___x_5254_; lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; lean_object* v___x_5262_; lean_object* v___x_5263_; lean_object* v___x_5264_; lean_object* v___x_5265_; lean_object* v___x_5266_; lean_object* v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; lean_object* v___x_5272_; lean_object* v___x_5273_; lean_object* v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5277_; lean_object* v___x_5278_; lean_object* v___x_5279_; lean_object* v___x_5280_; lean_object* v___x_5281_; lean_object* v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; lean_object* v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; lean_object* v___x_5294_; lean_object* v___x_5295_; lean_object* v___x_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; uint8_t v_tag_5300_; 
lean_inc_ref_n(v___y_5205_, 2);
v___x_5213_ = l_Array_append___redArg(v___y_5205_, v___y_5212_);
lean_dec_ref(v___y_5212_);
lean_inc_n(v___y_5209_, 8);
lean_inc_n(v___y_5202_, 32);
v___x_5214_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5214_, 0, v___y_5202_);
lean_ctor_set(v___x_5214_, 1, v___y_5209_);
lean_ctor_set(v___x_5214_, 2, v___x_5213_);
lean_inc_n(v___y_5187_, 19);
lean_inc(v___y_5201_);
v___x_5215_ = l_Lean_Syntax_node7(v___y_5202_, v___y_5201_, v___x_5214_, v___y_5187_, v___y_5187_, v___y_5187_, v___y_5187_, v___y_5187_, v___y_5187_);
v___x_5216_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__9));
lean_inc_ref_n(v___y_5206_, 4);
lean_inc_ref_n(v___y_5191_, 9);
lean_inc_ref_n(v___y_5192_, 9);
v___x_5217_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5206_, v___x_5216_);
v___x_5218_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5218_, 0, v___y_5202_);
lean_ctor_set(v___x_5218_, 1, v___x_5216_);
v___x_5219_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_5220_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5206_, v___x_5219_);
v___x_5221_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_5222_ = lean_box(2);
v___x_5223_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5223_, 0, v___x_5222_);
lean_ctor_set(v___x_5223_, 1, v___y_5209_);
lean_ctor_set(v___x_5223_, 2, v___x_5221_);
v___x_5224_ = lean_mk_empty_array_with_capacity(v___y_5189_);
lean_inc(v___y_5184_);
v___x_5225_ = lean_array_push(v___x_5224_, v___y_5184_);
v___x_5226_ = lean_array_push(v___x_5225_, v___x_5223_);
lean_inc(v___x_5220_);
v___x_5227_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5227_, 0, v___x_5222_);
lean_ctor_set(v___x_5227_, 1, v___x_5220_);
lean_ctor_set(v___x_5227_, 2, v___x_5226_);
v___x_5228_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_5229_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5206_, v___x_5228_);
v___x_5230_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
lean_inc_ref_n(v___y_5200_, 3);
v___x_5231_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5200_, v___x_5230_);
lean_inc(v___y_5185_);
lean_inc(v___x_5231_);
v___x_5232_ = l_Lean_Syntax_node2(v___y_5202_, v___x_5231_, v___y_5185_, v___y_5186_);
v___x_5233_ = l_Lean_Syntax_node1(v___y_5202_, v___y_5209_, v___x_5232_);
lean_inc(v___x_5229_);
v___x_5234_ = l_Lean_Syntax_node2(v___y_5202_, v___x_5229_, v___y_5187_, v___x_5233_);
v___x_5235_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__58));
v___x_5236_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5206_, v___x_5235_);
v___x_5237_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__1);
v___x_5238_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__2));
lean_inc_ref(v___y_5188_);
lean_inc_ref_n(v___y_5207_, 2);
v___x_5239_ = l_Lean_Name_mkStr3(v___y_5207_, v___y_5188_, v___x_5238_);
lean_inc_n(v___y_5193_, 3);
lean_inc(v___x_5239_);
lean_inc_n(v___y_5211_, 3);
v___x_5240_ = l_Lean_addMacroScope(v___y_5211_, v___x_5239_, v___y_5193_);
lean_inc_n(v___y_5208_, 2);
v___x_5241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5241_, 0, v___x_5239_);
lean_ctor_set(v___x_5241_, 1, v___y_5208_);
lean_inc_n(v___y_5204_, 4);
v___x_5242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5242_, 0, v___x_5241_);
lean_ctor_set(v___x_5242_, 1, v___y_5204_);
v___x_5243_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5243_, 0, v___y_5202_);
lean_ctor_set(v___x_5243_, 1, v___x_5237_);
lean_ctor_set(v___x_5243_, 2, v___x_5240_);
lean_ctor_set(v___x_5243_, 3, v___x_5242_);
v___x_5244_ = l_Lean_Syntax_node4(v___y_5202_, v___y_5209_, v___y_5190_, v___y_5197_, v___y_5194_, v___y_5198_);
v___x_5245_ = l_Lean_Syntax_node2(v___y_5202_, v___y_5210_, v___x_5243_, v___x_5244_);
v___x_5246_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__60));
v___x_5247_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__61));
v___x_5248_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___x_5246_, v___x_5247_);
v___x_5249_ = l_Lean_Syntax_node2(v___y_5202_, v___x_5248_, v___y_5187_, v___y_5187_);
lean_inc(v___x_5249_);
lean_inc(v___y_5183_);
lean_inc(v___x_5236_);
v___x_5250_ = l_Lean_Syntax_node4(v___y_5202_, v___x_5236_, v___y_5183_, v___x_5245_, v___x_5249_, v___y_5187_);
v___x_5251_ = l_Lean_Syntax_node4(v___y_5202_, v___x_5217_, v___x_5218_, v___x_5227_, v___x_5234_, v___x_5250_);
lean_inc(v___y_5199_);
v___x_5252_ = l_Lean_Syntax_node2(v___y_5202_, v___y_5199_, v___x_5215_, v___x_5251_);
v___x_5253_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
v___x_5254_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5200_, v___x_5253_);
v___x_5255_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_5256_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5256_, 0, v___y_5202_);
lean_ctor_set(v___x_5256_, 1, v___x_5255_);
lean_inc_ref(v___y_5195_);
v___x_5257_ = l_Lean_Syntax_SepArray_ofElems(v___y_5195_, v___y_5196_);
lean_dec_ref(v___y_5196_);
v___x_5258_ = l_Array_append___redArg(v___y_5205_, v___x_5257_);
lean_dec_ref(v___x_5257_);
v___x_5259_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5259_, 0, v___y_5202_);
lean_ctor_set(v___x_5259_, 1, v___y_5209_);
lean_ctor_set(v___x_5259_, 2, v___x_5258_);
v___x_5260_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_5261_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5261_, 0, v___y_5202_);
lean_ctor_set(v___x_5261_, 1, v___x_5260_);
v___x_5262_ = l_Lean_Syntax_node3(v___y_5202_, v___x_5254_, v___x_5256_, v___x_5259_, v___x_5261_);
v___x_5263_ = l_Lean_Syntax_node1(v___y_5202_, v___y_5209_, v___x_5262_);
v___x_5264_ = l_Lean_Syntax_node7(v___y_5202_, v___y_5201_, v___y_5187_, v___x_5263_, v___y_5187_, v___y_5187_, v___y_5187_, v___y_5187_, v___y_5187_);
v___x_5265_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
v___x_5266_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5206_, v___x_5265_);
v___x_5267_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_5268_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5268_, 0, v___y_5202_);
lean_ctor_set(v___x_5268_, 1, v___x_5267_);
v___x_5269_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_5270_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
v___x_5271_ = l_Lean_addMacroScope(v___y_5211_, v___x_5270_, v___y_5193_);
v___x_5272_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5272_, 0, v___y_5202_);
lean_ctor_set(v___x_5272_, 1, v___x_5269_);
lean_ctor_set(v___x_5272_, 2, v___x_5271_);
lean_ctor_set(v___x_5272_, 3, v___y_5204_);
v___x_5273_ = l_Lean_Syntax_node2(v___y_5202_, v___x_5220_, v___x_5272_, v___y_5187_);
v___x_5274_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__5));
v___x_5275_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_5276_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_5277_ = l_Lean_addMacroScope(v___y_5211_, v___x_5276_, v___y_5193_);
v___x_5278_ = l_Lean_Name_mkStr2(v___y_5207_, v___x_5274_);
lean_inc(v___x_5278_);
v___x_5279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5279_, 0, v___x_5278_);
lean_ctor_set(v___x_5279_, 1, v___y_5208_);
v___x_5280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5280_, 0, v___x_5278_);
v___x_5281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5281_, 0, v___x_5280_);
lean_ctor_set(v___x_5281_, 1, v___y_5204_);
v___x_5282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5282_, 0, v___x_5279_);
lean_ctor_set(v___x_5282_, 1, v___x_5281_);
v___x_5283_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5283_, 0, v___y_5202_);
lean_ctor_set(v___x_5283_, 1, v___x_5275_);
lean_ctor_set(v___x_5283_, 2, v___x_5277_);
lean_ctor_set(v___x_5283_, 3, v___x_5282_);
v___x_5284_ = l_Lean_Syntax_node2(v___y_5202_, v___x_5231_, v___y_5185_, v___x_5283_);
v___x_5285_ = l_Lean_Syntax_node1(v___y_5202_, v___y_5209_, v___x_5284_);
v___x_5286_ = l_Lean_Syntax_node2(v___y_5202_, v___x_5229_, v___y_5187_, v___x_5285_);
v___x_5287_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_5288_ = l_Lean_Name_mkStr4(v___y_5192_, v___y_5191_, v___y_5200_, v___x_5287_);
v___x_5289_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_5290_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5290_, 0, v___y_5202_);
lean_ctor_set(v___x_5290_, 1, v___x_5289_);
v___x_5291_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_5292_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_5293_ = l_Lean_addMacroScope(v___y_5211_, v___x_5292_, v___y_5193_);
v___x_5294_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5294_, 0, v___y_5202_);
lean_ctor_set(v___x_5294_, 1, v___x_5291_);
lean_ctor_set(v___x_5294_, 2, v___x_5293_);
lean_ctor_set(v___x_5294_, 3, v___y_5204_);
v___x_5295_ = l_Lean_Syntax_node3(v___y_5202_, v___x_5288_, v___y_5184_, v___x_5290_, v___x_5294_);
v___x_5296_ = l_Lean_Syntax_node4(v___y_5202_, v___x_5236_, v___y_5183_, v___x_5295_, v___x_5249_, v___y_5187_);
v___x_5297_ = l_Lean_Syntax_node5(v___y_5202_, v___x_5266_, v___x_5268_, v___x_5273_, v___x_5286_, v___x_5296_, v___y_5187_);
v___x_5298_ = l_Lean_Syntax_node2(v___y_5202_, v___y_5199_, v___x_5264_, v___x_5297_);
v___x_5299_ = l_Lean_Syntax_node3(v___y_5202_, v___y_5209_, v___y_5203_, v___x_5252_, v___x_5298_);
v_tag_5300_ = 0;
struct lean_results_1 _res = {v___x_5299_, v_tag_5300_};
return _res;
}
v___jp_5301_:
{
lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; lean_object* v___x_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; 
v___x_5318_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__0));
v___x_5319_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
lean_inc_ref(v___y_5308_);
lean_inc_n(v___y_5310_, 4);
lean_inc_n(v___y_5304_, 20);
v___x_5320_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5320_, 0, v___y_5304_);
lean_ctor_set(v___x_5320_, 1, v___y_5310_);
lean_ctor_set(v___x_5320_, 2, v___y_5308_);
v___x_5321_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_5322_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5322_, 0, v___y_5304_);
lean_ctor_set(v___x_5322_, 1, v___x_5321_);
v___x_5323_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_5324_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5324_, 0, v___y_5304_);
lean_ctor_set(v___x_5324_, 1, v___x_5323_);
v___x_5325_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_5326_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
lean_inc_n(v___y_5311_, 3);
lean_inc_n(v_a_5317_, 3);
v___x_5327_ = l_Lean_addMacroScope(v_a_5317_, v___x_5326_, v___y_5311_);
v___x_5328_ = lean_box(0);
v___x_5329_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__3));
lean_inc_n(v___y_5307_, 3);
v___x_5330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5330_, 0, v___x_5329_);
lean_ctor_set(v___x_5330_, 1, v___y_5307_);
v___x_5331_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5331_, 0, v___y_5304_);
lean_ctor_set(v___x_5331_, 1, v___x_5325_);
lean_ctor_set(v___x_5331_, 2, v___x_5327_);
lean_ctor_set(v___x_5331_, 3, v___x_5330_);
v___x_5332_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_5305_, 3);
lean_inc_ref_n(v___y_5309_, 7);
lean_inc_ref_n(v___y_5312_, 10);
v___x_5333_ = l_Lean_Name_mkStr4(v___y_5312_, v___y_5309_, v___y_5305_, v___x_5332_);
v___x_5334_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_5335_ = l_Lean_Name_mkStr4(v___y_5312_, v___y_5309_, v___y_5305_, v___x_5334_);
v___x_5336_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_5337_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5337_, 0, v___y_5304_);
lean_ctor_set(v___x_5337_, 1, v___x_5336_);
v___x_5338_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_5339_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_5340_ = lean_box(0);
v___x_5341_ = l_Lean_addMacroScope(v_a_5317_, v___x_5340_, v___y_5311_);
v___x_5342_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__1));
v___x_5343_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
v___x_5344_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_5345_ = l_Lean_Name_mkStr3(v___y_5312_, v___y_5309_, v___x_5344_);
v___x_5346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5346_, 0, v___x_5345_);
v___x_5347_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_5348_ = l_Lean_Name_mkStr3(v___y_5312_, v___x_5347_, v___x_5344_);
v___x_5349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5349_, 0, v___x_5348_);
v___x_5350_ = l_Lean_Name_mkStr2(v___y_5312_, v___x_5347_);
v___x_5351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5351_, 0, v___x_5350_);
v___x_5352_ = l_Lean_Name_mkStr2(v___y_5312_, v___y_5309_);
v___x_5353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5353_, 0, v___x_5352_);
v___x_5354_ = l_Lean_Name_mkStr1(v___y_5312_);
v___x_5355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5355_, 0, v___x_5354_);
v___x_5356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5356_, 0, v___x_5355_);
lean_ctor_set(v___x_5356_, 1, v___y_5307_);
v___x_5357_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5357_, 0, v___x_5353_);
lean_ctor_set(v___x_5357_, 1, v___x_5356_);
v___x_5358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5358_, 0, v___x_5351_);
lean_ctor_set(v___x_5358_, 1, v___x_5357_);
v___x_5359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5359_, 0, v___x_5349_);
lean_ctor_set(v___x_5359_, 1, v___x_5358_);
v___x_5360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5360_, 0, v___x_5346_);
lean_ctor_set(v___x_5360_, 1, v___x_5359_);
v___x_5361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5361_, 0, v___x_5343_);
lean_ctor_set(v___x_5361_, 1, v___x_5360_);
v___x_5362_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5362_, 0, v___y_5304_);
lean_ctor_set(v___x_5362_, 1, v___x_5339_);
lean_ctor_set(v___x_5362_, 2, v___x_5341_);
lean_ctor_set(v___x_5362_, 3, v___x_5361_);
v___x_5363_ = l_Lean_Syntax_node1(v___y_5304_, v___x_5338_, v___x_5362_);
v___x_5364_ = l_Lean_Syntax_node2(v___y_5304_, v___x_5335_, v___x_5337_, v___x_5363_);
v___x_5365_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_5366_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_5367_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5367_, 0, v___y_5304_);
lean_ctor_set(v___x_5367_, 1, v___x_5366_);
v___x_5368_ = l_Lean_Syntax_node1(v___y_5304_, v___x_5365_, v___x_5367_);
v___x_5369_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_5370_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5370_, 0, v___y_5304_);
lean_ctor_set(v___x_5370_, 1, v___x_5369_);
lean_inc(v___y_5315_);
v___x_5371_ = l_Lean_Syntax_node1(v___y_5304_, v___y_5310_, v___y_5315_);
lean_inc(v___x_5368_);
v___x_5372_ = l_Lean_Syntax_node3(v___y_5304_, v___y_5310_, v___x_5368_, v___x_5370_, v___x_5371_);
v___x_5373_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_5374_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5374_, 0, v___y_5304_);
lean_ctor_set(v___x_5374_, 1, v___x_5373_);
v___x_5375_ = l_Lean_Syntax_node3(v___y_5304_, v___x_5333_, v___x_5364_, v___x_5372_, v___x_5374_);
v___x_5376_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_5377_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5377_, 0, v___y_5304_);
lean_ctor_set(v___x_5377_, 1, v___x_5376_);
v___x_5378_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_5379_ = l_Lean_Name_mkStr4(v___y_5312_, v___y_5309_, v___y_5305_, v___x_5378_);
v___x_5380_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5);
v___x_5381_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6));
v___x_5382_ = l_Lean_addMacroScope(v_a_5317_, v___x_5381_, v___y_5311_);
v___x_5383_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__8));
v___x_5384_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9));
v___x_5385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5385_, 0, v___x_5384_);
lean_ctor_set(v___x_5385_, 1, v___y_5307_);
v___x_5386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5386_, 0, v___x_5383_);
lean_ctor_set(v___x_5386_, 1, v___x_5385_);
v___x_5387_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5387_, 0, v___y_5304_);
lean_ctor_set(v___x_5387_, 1, v___x_5380_);
lean_ctor_set(v___x_5387_, 2, v___x_5382_);
lean_ctor_set(v___x_5387_, 3, v___x_5386_);
lean_inc(v___y_5313_);
v___x_5388_ = l_Lean_Syntax_node1(v___y_5304_, v___y_5310_, v___y_5313_);
lean_inc(v___x_5379_);
v___x_5389_ = l_Lean_Syntax_node2(v___y_5304_, v___x_5379_, v___x_5387_, v___x_5388_);
lean_inc_ref(v___x_5377_);
lean_inc_ref(v___x_5324_);
lean_inc(v___y_5302_);
lean_inc_ref(v___x_5320_);
v___x_5390_ = l_Lean_Syntax_node8(v___y_5304_, v___x_5319_, v___x_5320_, v___x_5322_, v___y_5302_, v___x_5324_, v___x_5331_, v___x_5375_, v___x_5377_, v___x_5389_);
v___x_5391_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_5392_ = l_Lean_Name_mkStr4(v___y_5312_, v___y_5309_, v___x_5344_, v___x_5391_);
v___x_5393_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_5394_ = l_Lean_Name_mkStr4(v___y_5312_, v___y_5309_, v___x_5344_, v___x_5393_);
if (lean_obj_tag(v_doc_x3f_5175_) == 1)
{
lean_object* v_val_5395_; lean_object* v___x_5396_; 
v_val_5395_ = lean_ctor_get(v_doc_x3f_5175_, 0);
lean_inc(v_val_5395_);
lean_dec_ref_known(v_doc_x3f_5175_, 1);
v___x_5396_ = l_Array_mkArray1___redArg(v_val_5395_);
v___y_5183_ = v___x_5377_;
v___y_5184_ = v___y_5302_;
v___y_5185_ = v___x_5324_;
v___y_5186_ = v___y_5303_;
v___y_5187_ = v___x_5320_;
v___y_5188_ = v___x_5342_;
v___y_5189_ = v___y_5306_;
v___y_5190_ = v___x_5368_;
v___y_5191_ = v___y_5309_;
v___y_5192_ = v___y_5312_;
v___y_5193_ = v___y_5311_;
v___y_5194_ = v___y_5313_;
v___y_5195_ = v___x_5369_;
v___y_5196_ = v___y_5314_;
v___y_5197_ = v___y_5315_;
v___y_5198_ = v___y_5316_;
v___y_5199_ = v___x_5392_;
v___y_5200_ = v___y_5305_;
v___y_5201_ = v___x_5394_;
v___y_5202_ = v___y_5304_;
v___y_5203_ = v___x_5390_;
v___y_5204_ = v___y_5307_;
v___y_5205_ = v___y_5308_;
v___y_5206_ = v___x_5344_;
v___y_5207_ = v___x_5318_;
v___y_5208_ = v___x_5328_;
v___y_5209_ = v___y_5310_;
v___y_5210_ = v___x_5379_;
v___y_5211_ = v_a_5317_;
v___y_5212_ = v___x_5396_;
goto v___jp_5182_;
}
else
{
lean_object* v___x_5397_; 
lean_dec(v_doc_x3f_5175_);
v___x_5397_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_5183_ = v___x_5377_;
v___y_5184_ = v___y_5302_;
v___y_5185_ = v___x_5324_;
v___y_5186_ = v___y_5303_;
v___y_5187_ = v___x_5320_;
v___y_5188_ = v___x_5342_;
v___y_5189_ = v___y_5306_;
v___y_5190_ = v___x_5368_;
v___y_5191_ = v___y_5309_;
v___y_5192_ = v___y_5312_;
v___y_5193_ = v___y_5311_;
v___y_5194_ = v___y_5313_;
v___y_5195_ = v___x_5369_;
v___y_5196_ = v___y_5314_;
v___y_5197_ = v___y_5315_;
v___y_5198_ = v___y_5316_;
v___y_5199_ = v___x_5392_;
v___y_5200_ = v___y_5305_;
v___y_5201_ = v___x_5394_;
v___y_5202_ = v___y_5304_;
v___y_5203_ = v___x_5390_;
v___y_5204_ = v___y_5307_;
v___y_5205_ = v___y_5308_;
v___y_5206_ = v___x_5344_;
v___y_5207_ = v___x_5318_;
v___y_5208_ = v___x_5328_;
v___y_5209_ = v___y_5310_;
v___y_5210_ = v___x_5379_;
v___y_5211_ = v_a_5317_;
v___y_5212_ = v___x_5397_;
goto v___jp_5182_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0___boxed(lean_object* v_tyName_5518_, lean_object* v_attr_5519_, lean_object* v_kind_5520_, lean_object* v_delTyName_5521_, lean_object* v_doc_x3f_5522_, lean_object* v_attrs_x3f_5523_, lean_object* v_nameStx_x3f_5524_, lean_object* v_cfg_5525_, lean_object* v_a_5526_, lean_object* v_a_5527_, lean_object* v_a_5528_){
_start:
{
lean_object* v_res_5529_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0(v_tyName_5518_, v_attr_5519_, v_kind_5520_, v_delTyName_5521_, v_doc_x3f_5522_, v_attrs_x3f_5523_, v_nameStx_x3f_5524_, v_cfg_5525_, v_a_5526_, v_a_5527_);
v_res_5529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5529_, 0, _res.v0);
}
lean_dec(v_a_5527_);
lean_dec_ref(v_a_5526_);
return v_res_5529_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__3(void){
_start:
{
lean_object* v___x_5536_; lean_object* v___x_5537_; 
v___x_5536_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__2));
v___x_5537_ = l_Lean_stringToMessageData(v___x_5536_);
return v___x_5537_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand(lean_object* v_stx_5542_, lean_object* v_a_5543_, lean_object* v_a_5544_){
_start:
{
lean_object* v___x_5546_; uint8_t v___x_5547_; 
v___x_5546_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1));
lean_inc(v_stx_5542_);
v___x_5547_ = l_Lean_Syntax_isOfKind(v_stx_5542_, v___x_5546_);
if (v___x_5547_ == 0)
{
lean_object* v___x_5548_; lean_object* v___y_5549_; uint8_t v___y_5550_; 
v___x_5548_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand_spec__0___redArg(v_stx_5542_, v___x_5548_, v_a_5543_, v_a_5544_);
v___y_5549_ = _res.v0;
v___y_5550_ = _res.v1;
}
lean_dec(v_stx_5542_);
struct lean_results_1 _res = {v___y_5549_, v___y_5550_};
return _res;
}
else
{
lean_object* v___x_5551_; lean_object* v___x_5552_; lean_object* v___x_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; lean_object* v_kw_5557_; lean_object* v___x_5558_; lean_object* v___x_5559_; lean_object* v___x_5560_; lean_object* v_cfg_5561_; lean_object* v___y_5563_; lean_object* v___y_5564_; lean_object* v___y_5565_; lean_object* v___y_5591_; lean_object* v___y_5592_; lean_object* v___y_5604_; lean_object* v___x_5615_; 
v___x_5551_ = l_Lake_instTypeNameInputDirDecl;
v___x_5552_ = lean_unsigned_to_nat(0u);
v___x_5553_ = l_Lean_Syntax_getArg(v_stx_5542_, v___x_5552_);
v___x_5554_ = lean_unsigned_to_nat(1u);
v___x_5555_ = l_Lean_Syntax_getArg(v_stx_5542_, v___x_5554_);
v___x_5556_ = lean_unsigned_to_nat(2u);
v_kw_5557_ = l_Lean_Syntax_getArg(v_stx_5542_, v___x_5556_);
v___x_5558_ = lean_unsigned_to_nat(3u);
v___x_5559_ = l_Lean_Syntax_getArg(v_stx_5542_, v___x_5558_);
v___x_5560_ = lean_unsigned_to_nat(4u);
v_cfg_5561_ = l_Lean_Syntax_getArg(v_stx_5542_, v___x_5560_);
v___x_5615_ = l_Lean_Syntax_getOptional_x3f(v___x_5559_);
lean_dec(v___x_5559_);
if (!lean_is_scalar(v___x_5615_))
{
lean_object* v_val_5617_; lean_object* v___x_5619_; uint8_t v_isShared_5620_; uint8_t v_isSharedCheck_5624_; 
v_val_5617_ = lean_ctor_get(v___x_5615_, 0);
v_isSharedCheck_5624_ = !lean_is_exclusive(v___x_5615_);
if (v_isSharedCheck_5624_ == 0)
{
v___x_5619_ = v___x_5615_;
v_isShared_5620_ = v_isSharedCheck_5624_;
goto v_resetjp_5618_;
}
else
{
lean_inc(v_val_5617_);
lean_dec(v___x_5615_);
v___x_5619_ = lean_box(0);
v_isShared_5620_ = v_isSharedCheck_5624_;
goto v_resetjp_5618_;
}
v_resetjp_5618_:
{
lean_object* v___x_5622_; 
if (v_isShared_5620_ == 0)
{
v___x_5622_ = v___x_5619_;
goto v_reusejp_5621_;
}
else
{
lean_object* v_reuseFailAlloc_5623_; 
v_reuseFailAlloc_5623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5623_, 0, v_val_5617_);
v___x_5622_ = v_reuseFailAlloc_5623_;
goto v_reusejp_5621_;
}
v_reusejp_5621_:
{
v___y_5604_ = v___x_5622_;
goto v___jp_5603_;
}
}
}
else
{
lean_object* v___x_5616_; 
v___x_5616_ = lean_box(0);
v___y_5604_ = v___x_5616_;
goto v___jp_5603_;
}
v___jp_5562_:
{
lean_object* v___x_5566_; lean_object* v___x_5567_; lean_object* v___y_5568_; uint8_t v___y_5569_; 
v___x_5566_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__5));
v___x_5567_ = l_Lake_InputDir_keyword;
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_5543_);
v___y_5568_ = _res.v0;
v___y_5569_ = _res.v1;
}
if (v___y_5569_ == 0)
{
lean_object* v_fileName_5570_; lean_object* v_fileMap_5571_; lean_object* v_currRecDepth_5572_; lean_object* v_cmdPos_5573_; lean_object* v_macroStack_5574_; lean_object* v_quotContext_x3f_5575_; lean_object* v_currMacroScope_5576_; lean_object* v_snap_x3f_5577_; lean_object* v_cancelTk_x3f_5578_; uint8_t v_suppressElabErrors_5579_; uint8_t v_checkDeprecated_5580_; lean_object* v_ref_5581_; lean_object* v___x_5582_; lean_object* v___y_5583_; uint8_t v___y_5584_; 
v_fileName_5570_ = lean_ctor_get(v_a_5543_, 0);
v_fileMap_5571_ = lean_ctor_get(v_a_5543_, 1);
v_currRecDepth_5572_ = lean_ctor_get(v_a_5543_, 2);
v_cmdPos_5573_ = lean_ctor_get(v_a_5543_, 3);
v_macroStack_5574_ = lean_ctor_get(v_a_5543_, 4);
v_quotContext_x3f_5575_ = lean_ctor_get(v_a_5543_, 5);
v_currMacroScope_5576_ = lean_ctor_get(v_a_5543_, 6);
v_snap_x3f_5577_ = lean_ctor_get(v_a_5543_, 8);
v_cancelTk_x3f_5578_ = lean_ctor_get(v_a_5543_, 9);
v_suppressElabErrors_5579_ = lean_ctor_get_uint8(v_a_5543_, sizeof(void*)*10);
v_checkDeprecated_5580_ = lean_ctor_get_uint8(v_a_5543_, sizeof(void*)*10 + 1);
v_ref_5581_ = l_Lean_replaceRef(v_kw_5557_, v___y_5568_);
lean_dec(v___y_5568_);
lean_dec(v_kw_5557_);
lean_inc(v_cancelTk_x3f_5578_);
lean_inc(v_snap_x3f_5577_);
lean_inc(v_currMacroScope_5576_);
lean_inc(v_quotContext_x3f_5575_);
lean_inc(v_macroStack_5574_);
lean_inc(v_cmdPos_5573_);
lean_inc(v_currRecDepth_5572_);
lean_inc_ref(v_fileMap_5571_);
lean_inc_ref(v_fileName_5570_);
v___x_5582_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_5582_, 0, v_fileName_5570_);
lean_ctor_set(v___x_5582_, 1, v_fileMap_5571_);
lean_ctor_set(v___x_5582_, 2, v_currRecDepth_5572_);
lean_ctor_set(v___x_5582_, 3, v_cmdPos_5573_);
lean_ctor_set(v___x_5582_, 4, v_macroStack_5574_);
lean_ctor_set(v___x_5582_, 5, v_quotContext_x3f_5575_);
lean_ctor_set(v___x_5582_, 6, v_currMacroScope_5576_);
lean_ctor_set(v___x_5582_, 7, v_ref_5581_);
lean_ctor_set(v___x_5582_, 8, v_snap_x3f_5577_);
lean_ctor_set(v___x_5582_, 9, v_cancelTk_x3f_5578_);
lean_ctor_set_uint8(v___x_5582_, sizeof(void*)*10, v_suppressElabErrors_5579_);
lean_ctor_set_uint8(v___x_5582_, sizeof(void*)*10 + 1, v_checkDeprecated_5580_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___at___00__private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand_spec__0(v___x_5566_, v___x_5567_, v___x_5567_, v___x_5551_, v___y_5565_, v___y_5564_, v___y_5563_, v_cfg_5561_, v___x_5582_, v_a_5544_);
v___y_5583_ = _res.v0;
v___y_5584_ = _res.v1;
}
if (v___y_5584_ == 0)
{
lean_object* v___x_5585_; lean_object* v___y_5586_; uint8_t v___y_5587_; 
lean_inc(v___y_5583_);
v___x_5585_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_5585_, 0, v___y_5583_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_stx_5542_, v___y_5583_, v___x_5585_, v___x_5582_, v_a_5544_);
v___y_5586_ = _res.v0;
v___y_5587_ = _res.v1;
}
lean_dec_ref_known(v___x_5582_, 10);
struct lean_results_1 _res = {v___y_5586_, v___y_5587_};
return _res;
}
else
{
uint8_t v_tag_5588_; 
lean_dec_ref_known(v___x_5582_, 10);
lean_dec(v_stx_5542_);
v_tag_5588_ = 1;
struct lean_results_1 _res = {v___y_5583_, v_tag_5588_};
return _res;
}
}
else
{
uint8_t v_tag_5589_; 
lean_dec(v___y_5565_);
lean_dec(v___y_5564_);
lean_dec(v___y_5563_);
lean_dec(v_cfg_5561_);
lean_dec(v_kw_5557_);
lean_dec(v_stx_5542_);
v_tag_5589_ = 1;
struct lean_results_1 _res = {v___y_5568_, v_tag_5589_};
return _res;
}
}
v___jp_5590_:
{
lean_object* v___x_5593_; 
v___x_5593_ = l_Lean_Syntax_getOptional_x3f(v___x_5553_);
lean_dec(v___x_5553_);
if (!lean_is_scalar(v___x_5593_))
{
lean_object* v_val_5595_; lean_object* v___x_5597_; uint8_t v_isShared_5598_; uint8_t v_isSharedCheck_5602_; 
v_val_5595_ = lean_ctor_get(v___x_5593_, 0);
v_isSharedCheck_5602_ = !lean_is_exclusive(v___x_5593_);
if (v_isSharedCheck_5602_ == 0)
{
v___x_5597_ = v___x_5593_;
v_isShared_5598_ = v_isSharedCheck_5602_;
goto v_resetjp_5596_;
}
else
{
lean_inc(v_val_5595_);
lean_dec(v___x_5593_);
v___x_5597_ = lean_box(0);
v_isShared_5598_ = v_isSharedCheck_5602_;
goto v_resetjp_5596_;
}
v_resetjp_5596_:
{
lean_object* v___x_5600_; 
if (v_isShared_5598_ == 0)
{
v___x_5600_ = v___x_5597_;
goto v_reusejp_5599_;
}
else
{
lean_object* v_reuseFailAlloc_5601_; 
v_reuseFailAlloc_5601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5601_, 0, v_val_5595_);
v___x_5600_ = v_reuseFailAlloc_5601_;
goto v_reusejp_5599_;
}
v_reusejp_5599_:
{
v___y_5563_ = v___y_5591_;
v___y_5564_ = v___y_5592_;
v___y_5565_ = v___x_5600_;
goto v___jp_5562_;
}
}
}
else
{
lean_object* v___x_5594_; 
v___x_5594_ = lean_box(0);
v___y_5563_ = v___y_5591_;
v___y_5564_ = v___y_5592_;
v___y_5565_ = v___x_5594_;
goto v___jp_5562_;
}
}
v___jp_5603_:
{
lean_object* v___x_5605_; 
v___x_5605_ = l_Lean_Syntax_getOptional_x3f(v___x_5555_);
lean_dec(v___x_5555_);
if (!lean_is_scalar(v___x_5605_))
{
lean_object* v_val_5607_; lean_object* v___x_5609_; uint8_t v_isShared_5610_; uint8_t v_isSharedCheck_5614_; 
v_val_5607_ = lean_ctor_get(v___x_5605_, 0);
v_isSharedCheck_5614_ = !lean_is_exclusive(v___x_5605_);
if (v_isSharedCheck_5614_ == 0)
{
v___x_5609_ = v___x_5605_;
v_isShared_5610_ = v_isSharedCheck_5614_;
goto v_resetjp_5608_;
}
else
{
lean_inc(v_val_5607_);
lean_dec(v___x_5605_);
v___x_5609_ = lean_box(0);
v_isShared_5610_ = v_isSharedCheck_5614_;
goto v_resetjp_5608_;
}
v_resetjp_5608_:
{
lean_object* v___x_5612_; 
if (v_isShared_5610_ == 0)
{
v___x_5612_ = v___x_5609_;
goto v_reusejp_5611_;
}
else
{
lean_object* v_reuseFailAlloc_5613_; 
v_reuseFailAlloc_5613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5613_, 0, v_val_5607_);
v___x_5612_ = v_reuseFailAlloc_5613_;
goto v_reusejp_5611_;
}
v_reusejp_5611_:
{
v___y_5591_ = v___y_5604_;
v___y_5592_ = v___x_5612_;
goto v___jp_5590_;
}
}
}
else
{
lean_object* v___x_5606_; 
v___x_5606_ = lean_box(0);
v___y_5591_ = v___y_5604_;
v___y_5592_ = v___x_5606_;
goto v___jp_5590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___boxed(lean_object* v_stx_5625_, lean_object* v_a_5626_, lean_object* v_a_5627_, lean_object* v_a_5628_){
_start:
{
lean_object* v_res_5629_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand(v_stx_5625_, v_a_5626_, v_a_5627_);
v_res_5629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5629_, 0, _res.v0);
}
lean_dec(v_a_5627_);
lean_dec_ref(v_a_5626_);
return v_res_5629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1(){
_start:
{
lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; 
v___x_5635_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_5636_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___closed__1));
v___x_5637_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___closed__1));
v___x_5638_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5635_, v___x_5636_, v___x_5637_, v___x_5638_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___boxed(lean_object* v_a_5641_){
_start:
{
lean_object* v_res_5642_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1();
v_res_5642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5642_, 0, _res.v0);
}
return v_res_5642_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl___redArg___lam__0(lean_object* v_a_5643_){
_start:
{
lean_inc_ref(v_a_5643_);
return v_a_5643_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl___redArg___lam__0___boxed(lean_object* v_a_5644_){
_start:
{
lean_object* v_res_5645_; 
v_res_5645_ = l_Lake_DSL_mkExternLibDecl___redArg___lam__0(v_a_5644_);
lean_dec_ref(v_a_5644_);
return v_res_5645_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl___redArg(lean_object* v_pkgName_5647_, lean_object* v_name_5648_){
_start:
{
lean_object* v___f_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; 
v___f_5649_ = ((lean_object*)(l_Lake_DSL_mkExternLibDecl___redArg___closed__0));
v___x_5650_ = l_Lake_ExternLib_keyword;
v___x_5651_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5651_, 0, v_pkgName_5647_);
lean_ctor_set(v___x_5651_, 1, v_name_5648_);
lean_ctor_set(v___x_5651_, 2, v___x_5650_);
lean_ctor_set(v___x_5651_, 3, v___f_5649_);
return v___x_5651_;
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkExternLibDecl(lean_object* v_pkgName_5652_, lean_object* v_name_5653_, lean_object* v_inst_5654_, lean_object* v_inst_5655_){
_start:
{
lean_object* v___f_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; 
v___f_5656_ = ((lean_object*)(l_Lake_DSL_mkExternLibDecl___redArg___closed__0));
v___x_5657_ = l_Lake_ExternLib_keyword;
v___x_5658_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5658_, 0, v_pkgName_5652_);
lean_ctor_set(v___x_5658_, 1, v_name_5653_);
lean_ctor_set(v___x_5658_, 2, v___x_5657_);
lean_ctor_set(v___x_5658_, 3, v___f_5656_);
return v___x_5658_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0(lean_object* v_____do__lift_5659_, lean_object* v___y_5660_, lean_object* v___y_5661_){
_start:
{
uint8_t v___x_5662_; lean_object* v___x_5663_; lean_object* v___x_5664_; 
v___x_5662_ = 0;
v___x_5663_ = l_Lean_SourceInfo_fromRef(v_____do__lift_5659_, v___x_5662_);
v___x_5664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5664_, 0, v___x_5663_);
lean_ctor_set(v___x_5664_, 1, v___y_5661_);
return v___x_5664_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0___boxed(lean_object* v_____do__lift_5665_, lean_object* v___y_5666_, lean_object* v___y_5667_){
_start:
{
lean_object* v_res_5668_; 
v_res_5668_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0(v_____do__lift_5665_, v___y_5666_, v___y_5667_);
lean_dec_ref(v___y_5666_);
lean_dec(v_____do__lift_5665_);
return v_res_5668_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1(lean_object* v_x_5672_){
_start:
{
lean_object* v___x_5673_; lean_object* v___x_5674_; 
v___x_5673_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1___closed__1));
v___x_5674_ = l_Lean_Name_append(v_x_5672_, v___x_5673_);
return v___x_5674_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__4(void){
_start:
{
lean_object* v___x_5682_; lean_object* v___x_5683_; 
v___x_5682_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__3));
v___x_5683_ = l_String_toRawSubstring_x27(v___x_5682_);
return v___x_5683_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__8(void){
_start:
{
lean_object* v___x_5690_; lean_object* v___x_5691_; 
v___x_5690_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__7));
v___x_5691_ = l_String_toRawSubstring_x27(v___x_5690_);
return v___x_5691_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__12(void){
_start:
{
lean_object* v___x_5698_; lean_object* v___x_5699_; 
v___x_5698_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__11));
v___x_5699_ = l_String_toRawSubstring_x27(v___x_5698_);
return v___x_5699_;
}
}
static lean_object* _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__18(void){
_start:
{
lean_object* v___x_5710_; lean_object* v___x_5711_; 
v___x_5710_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__17));
v___x_5711_ = l_String_toRawSubstring_x27(v___x_5710_);
return v___x_5711_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand(lean_object* v_stx_5721_, lean_object* v_a_5722_, lean_object* v_a_5723_){
_start:
{
lean_object* v___x_5724_; uint8_t v___x_5725_; 
v___x_5724_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1));
lean_inc(v_stx_5721_);
v___x_5725_ = l_Lean_Syntax_isOfKind(v_stx_5721_, v___x_5724_);
if (v___x_5725_ == 0)
{
lean_object* v___x_5726_; lean_object* v___x_5727_; 
v___x_5726_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__2));
v___x_5727_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_5721_, v___x_5726_, v_a_5722_, v_a_5723_);
lean_dec(v_stx_5721_);
return v___x_5727_;
}
else
{
lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; lean_object* v___y_5734_; lean_object* v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v___y_5741_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v___y_5744_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v___y_5747_; lean_object* v___y_5748_; lean_object* v___y_5749_; lean_object* v___y_5750_; lean_object* v___y_5751_; lean_object* v___y_5752_; lean_object* v___y_5753_; lean_object* v___y_5754_; lean_object* v___y_5755_; lean_object* v___y_5756_; lean_object* v___y_5757_; lean_object* v___y_5758_; lean_object* v___y_5759_; lean_object* v___y_5760_; lean_object* v___y_5761_; lean_object* v___y_5762_; lean_object* v___y_5846_; lean_object* v___y_5847_; lean_object* v___y_5848_; lean_object* v___y_5849_; lean_object* v___y_5850_; lean_object* v___y_5851_; lean_object* v___y_5852_; lean_object* v___y_5853_; lean_object* v___y_5854_; lean_object* v___y_5855_; lean_object* v___y_5856_; lean_object* v___y_5857_; lean_object* v___y_5858_; lean_object* v___y_5859_; lean_object* v___y_5860_; lean_object* v___y_5861_; lean_object* v___y_5862_; lean_object* v___y_5863_; lean_object* v___y_5864_; lean_object* v___y_5865_; lean_object* v___y_5866_; lean_object* v___y_5867_; lean_object* v___y_5868_; lean_object* v___y_5869_; lean_object* v___y_5870_; lean_object* v___y_5871_; lean_object* v___y_5872_; lean_object* v___y_5873_; lean_object* v___y_5874_; lean_object* v___y_5875_; lean_object* v___y_5876_; lean_object* v___y_5956_; lean_object* v___y_5957_; lean_object* v___y_5958_; lean_object* v___y_5959_; lean_object* v___y_5960_; lean_object* v___y_5961_; lean_object* v___y_5962_; lean_object* v___y_5963_; lean_object* v___y_5964_; lean_object* v___y_5965_; lean_object* v___y_5966_; lean_object* v___y_5967_; lean_object* v___y_5968_; lean_object* v___y_5969_; lean_object* v___y_5970_; lean_object* v___y_5971_; lean_object* v___y_5972_; lean_object* v___y_5973_; lean_object* v___y_5974_; lean_object* v___y_5975_; lean_object* v___y_5976_; lean_object* v___y_5977_; lean_object* v___y_5978_; lean_object* v___y_5979_; lean_object* v___y_5980_; lean_object* v___y_5981_; lean_object* v_kw_6002_; lean_object* v___y_6004_; lean_object* v___y_6005_; lean_object* v___y_6006_; lean_object* v___y_6007_; lean_object* v___y_6008_; lean_object* v___y_6009_; lean_object* v___y_6010_; lean_object* v___y_6011_; lean_object* v___y_6012_; lean_object* v___y_6013_; lean_object* v___y_6014_; lean_object* v___y_6015_; lean_object* v___y_6016_; lean_object* v___y_6017_; lean_object* v___y_6018_; lean_object* v___y_6019_; lean_object* v___y_6020_; lean_object* v___y_6021_; lean_object* v___y_6022_; lean_object* v___y_6023_; lean_object* v___y_6024_; lean_object* v___y_6025_; lean_object* v___y_6026_; lean_object* v___y_6042_; lean_object* v___y_6043_; lean_object* v___y_6044_; lean_object* v___y_6045_; lean_object* v___y_6046_; lean_object* v___y_6047_; lean_object* v___y_6048_; lean_object* v___y_6049_; lean_object* v___y_6050_; lean_object* v___y_6051_; lean_object* v_wds_x3f_6052_; lean_object* v___y_6053_; lean_object* v___y_6054_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___y_6124_; lean_object* v___y_6125_; lean_object* v___y_6126_; lean_object* v_pkg_x3f_6127_; lean_object* v___y_6128_; lean_object* v___y_6129_; lean_object* v___x_6164_; lean_object* v___y_6166_; lean_object* v___y_6167_; lean_object* v___y_6181_; lean_object* v___x_6192_; 
v___x_5728_ = lean_unsigned_to_nat(0u);
v___x_5729_ = l_Lean_Syntax_getArg(v_stx_5721_, v___x_5728_);
v___x_5730_ = lean_unsigned_to_nat(1u);
v___x_5731_ = l_Lean_Syntax_getArg(v_stx_5721_, v___x_5730_);
v___x_5732_ = lean_unsigned_to_nat(2u);
v_kw_6002_ = l_Lean_Syntax_getArg(v_stx_5721_, v___x_5732_);
v___x_6121_ = lean_unsigned_to_nat(3u);
v___x_6122_ = l_Lean_Syntax_getArg(v_stx_5721_, v___x_6121_);
lean_dec(v_stx_5721_);
v___x_6164_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__23));
v___x_6192_ = l_Lean_Syntax_getOptional_x3f(v___x_5731_);
lean_dec(v___x_5731_);
if (!lean_is_scalar(v___x_6192_))
{
lean_object* v_val_6194_; lean_object* v___x_6196_; uint8_t v_isShared_6197_; uint8_t v_isSharedCheck_6201_; 
v_val_6194_ = lean_ctor_get(v___x_6192_, 0);
v_isSharedCheck_6201_ = !lean_is_exclusive(v___x_6192_);
if (v_isSharedCheck_6201_ == 0)
{
v___x_6196_ = v___x_6192_;
v_isShared_6197_ = v_isSharedCheck_6201_;
goto v_resetjp_6195_;
}
else
{
lean_inc(v_val_6194_);
lean_dec(v___x_6192_);
v___x_6196_ = lean_box(0);
v_isShared_6197_ = v_isSharedCheck_6201_;
goto v_resetjp_6195_;
}
v_resetjp_6195_:
{
lean_object* v___x_6199_; 
if (v_isShared_6197_ == 0)
{
v___x_6199_ = v___x_6196_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6200_; 
v_reuseFailAlloc_6200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6200_, 0, v_val_6194_);
v___x_6199_ = v_reuseFailAlloc_6200_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
v___y_6181_ = v___x_6199_;
goto v___jp_6180_;
}
}
}
else
{
lean_object* v___x_6193_; 
v___x_6193_ = lean_box(0);
v___y_6181_ = v___x_6193_;
goto v___jp_6180_;
}
v___jp_5733_:
{
lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; lean_object* v___x_5811_; lean_object* v___x_5812_; lean_object* v___x_5813_; lean_object* v___x_5814_; lean_object* v___x_5815_; lean_object* v___x_5816_; lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; lean_object* v___x_5830_; lean_object* v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5833_; lean_object* v___x_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; lean_object* v___x_5842_; lean_object* v___x_5843_; lean_object* v___x_5844_; 
lean_inc_ref_n(v___y_5758_, 2);
v___x_5763_ = l_Array_append___redArg(v___y_5758_, v___y_5762_);
lean_dec_ref(v___y_5762_);
lean_inc_n(v___y_5739_, 8);
lean_inc_n(v___y_5760_, 31);
v___x_5764_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5764_, 0, v___y_5760_);
lean_ctor_set(v___x_5764_, 1, v___y_5739_);
lean_ctor_set(v___x_5764_, 2, v___x_5763_);
lean_inc_n(v___y_5749_, 18);
lean_inc(v___y_5736_);
v___x_5765_ = l_Lean_Syntax_node7(v___y_5760_, v___y_5736_, v___x_5764_, v___y_5749_, v___y_5749_, v___y_5749_, v___y_5749_, v___y_5749_, v___y_5749_);
v___x_5766_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__0));
lean_inc_ref_n(v___y_5734_, 3);
lean_inc_ref_n(v___y_5748_, 5);
lean_inc_ref_n(v___y_5744_, 5);
v___x_5767_ = l_Lean_Name_mkStr4(v___y_5744_, v___y_5748_, v___y_5734_, v___x_5766_);
v___x_5768_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__1));
v___x_5769_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5769_, 0, v___y_5760_);
lean_ctor_set(v___x_5769_, 1, v___x_5768_);
v___x_5770_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__10));
v___x_5771_ = l_Lean_Name_mkStr4(v___y_5744_, v___y_5748_, v___y_5734_, v___x_5770_);
v___x_5772_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__11));
v___x_5773_ = lean_box(2);
v___x_5774_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5773_);
lean_ctor_set(v___x_5774_, 1, v___y_5739_);
lean_ctor_set(v___x_5774_, 2, v___x_5772_);
v___x_5775_ = lean_mk_empty_array_with_capacity(v___x_5732_);
lean_inc(v___y_5750_);
v___x_5776_ = lean_array_push(v___x_5775_, v___y_5750_);
v___x_5777_ = lean_array_push(v___x_5776_, v___x_5774_);
lean_inc(v___x_5771_);
v___x_5778_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5778_, 0, v___x_5773_);
lean_ctor_set(v___x_5778_, 1, v___x_5771_);
lean_ctor_set(v___x_5778_, 2, v___x_5777_);
v___x_5779_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__12));
v___x_5780_ = l_Lean_Name_mkStr4(v___y_5744_, v___y_5748_, v___y_5734_, v___x_5779_);
v___x_5781_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__4, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__4_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__4);
v___x_5782_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__5));
lean_inc_n(v___y_5757_, 4);
lean_inc_n(v___y_5755_, 4);
v___x_5783_ = l_Lean_addMacroScope(v___y_5755_, v___x_5782_, v___y_5757_);
v___x_5784_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__6));
lean_inc_n(v___y_5756_, 3);
v___x_5785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5785_, 0, v___x_5784_);
lean_ctor_set(v___x_5785_, 1, v___y_5756_);
lean_inc_n(v___y_5747_, 5);
v___x_5786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5786_, 0, v___x_5785_);
lean_ctor_set(v___x_5786_, 1, v___y_5747_);
v___x_5787_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5787_, 0, v___y_5760_);
lean_ctor_set(v___x_5787_, 1, v___x_5781_);
lean_ctor_set(v___x_5787_, 2, v___x_5783_);
lean_ctor_set(v___x_5787_, 3, v___x_5786_);
lean_inc(v___y_5751_);
lean_inc(v___y_5746_);
v___x_5788_ = l_Lean_Syntax_node2(v___y_5760_, v___y_5746_, v___y_5751_, v___x_5787_);
v___x_5789_ = l_Lean_Syntax_node1(v___y_5760_, v___y_5739_, v___x_5788_);
lean_inc(v___x_5780_);
v___x_5790_ = l_Lean_Syntax_node2(v___y_5760_, v___x_5780_, v___y_5749_, v___x_5789_);
v___x_5791_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__8, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__8_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__8);
v___x_5792_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__10));
v___x_5793_ = l_Lean_addMacroScope(v___y_5755_, v___x_5792_, v___y_5757_);
v___x_5794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5794_, 0, v___x_5792_);
lean_ctor_set(v___x_5794_, 1, v___y_5756_);
v___x_5795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5795_, 0, v___x_5794_);
lean_ctor_set(v___x_5795_, 1, v___y_5747_);
v___x_5796_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5796_, 0, v___y_5760_);
lean_ctor_set(v___x_5796_, 1, v___x_5791_);
lean_ctor_set(v___x_5796_, 2, v___x_5793_);
lean_ctor_set(v___x_5796_, 3, v___x_5795_);
v___x_5797_ = l_Lean_Syntax_node2(v___y_5760_, v___y_5739_, v___y_5754_, v___y_5752_);
v___x_5798_ = l_Lean_Syntax_node2(v___y_5760_, v___y_5761_, v___x_5796_, v___x_5797_);
lean_inc(v___y_5738_);
lean_inc(v___y_5753_);
lean_inc_n(v___y_5740_, 2);
v___x_5799_ = l_Lean_Syntax_node4(v___y_5760_, v___y_5740_, v___y_5753_, v___x_5798_, v___y_5738_, v___y_5749_);
lean_inc_ref(v___x_5769_);
lean_inc(v___x_5767_);
v___x_5800_ = l_Lean_Syntax_node5(v___y_5760_, v___x_5767_, v___x_5769_, v___x_5778_, v___x_5790_, v___x_5799_, v___y_5749_);
lean_inc(v___y_5745_);
v___x_5801_ = l_Lean_Syntax_node2(v___y_5760_, v___y_5745_, v___x_5765_, v___x_5800_);
v___x_5802_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__5));
lean_inc_ref(v___y_5743_);
v___x_5803_ = l_Lean_Name_mkStr4(v___y_5744_, v___y_5748_, v___y_5743_, v___x_5802_);
v___x_5804_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__6));
v___x_5805_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5805_, 0, v___y_5760_);
lean_ctor_set(v___x_5805_, 1, v___x_5804_);
lean_inc_ref(v___y_5737_);
v___x_5806_ = l_Lean_Syntax_SepArray_ofElems(v___y_5737_, v___y_5741_);
lean_dec_ref(v___y_5741_);
v___x_5807_ = l_Array_append___redArg(v___y_5758_, v___x_5806_);
lean_dec_ref(v___x_5806_);
v___x_5808_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5808_, 0, v___y_5760_);
lean_ctor_set(v___x_5808_, 1, v___y_5739_);
lean_ctor_set(v___x_5808_, 2, v___x_5807_);
v___x_5809_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__8));
v___x_5810_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5810_, 0, v___y_5760_);
lean_ctor_set(v___x_5810_, 1, v___x_5809_);
v___x_5811_ = l_Lean_Syntax_node3(v___y_5760_, v___x_5803_, v___x_5805_, v___x_5808_, v___x_5810_);
v___x_5812_ = l_Lean_Syntax_node1(v___y_5760_, v___y_5739_, v___x_5811_);
v___x_5813_ = l_Lean_Syntax_node7(v___y_5760_, v___y_5736_, v___y_5749_, v___x_5812_, v___y_5749_, v___y_5749_, v___y_5749_, v___y_5749_, v___y_5749_);
v___x_5814_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__3);
v___x_5815_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__4));
v___x_5816_ = l_Lean_addMacroScope(v___y_5755_, v___x_5815_, v___y_5757_);
v___x_5817_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5817_, 0, v___y_5760_);
lean_ctor_set(v___x_5817_, 1, v___x_5814_);
lean_ctor_set(v___x_5817_, 2, v___x_5816_);
lean_ctor_set(v___x_5817_, 3, v___y_5747_);
v___x_5818_ = l_Lean_Syntax_node2(v___y_5760_, v___x_5771_, v___x_5817_, v___y_5749_);
v___x_5819_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__6);
v___x_5820_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__7));
v___x_5821_ = l_Lean_addMacroScope(v___y_5755_, v___x_5820_, v___y_5757_);
v___x_5822_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__8));
v___x_5823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5823_, 0, v___x_5822_);
lean_ctor_set(v___x_5823_, 1, v___y_5756_);
v___x_5824_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__9));
v___x_5825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5825_, 0, v___x_5824_);
lean_ctor_set(v___x_5825_, 1, v___y_5747_);
v___x_5826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5826_, 0, v___x_5823_);
lean_ctor_set(v___x_5826_, 1, v___x_5825_);
v___x_5827_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5827_, 0, v___y_5760_);
lean_ctor_set(v___x_5827_, 1, v___x_5819_);
lean_ctor_set(v___x_5827_, 2, v___x_5821_);
lean_ctor_set(v___x_5827_, 3, v___x_5826_);
v___x_5828_ = l_Lean_Syntax_node2(v___y_5760_, v___y_5746_, v___y_5751_, v___x_5827_);
v___x_5829_ = l_Lean_Syntax_node1(v___y_5760_, v___y_5739_, v___x_5828_);
v___x_5830_ = l_Lean_Syntax_node2(v___y_5760_, v___x_5780_, v___y_5749_, v___x_5829_);
v___x_5831_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__10));
v___x_5832_ = l_Lean_Name_mkStr4(v___y_5744_, v___y_5748_, v___y_5743_, v___x_5831_);
v___x_5833_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__11));
v___x_5834_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5834_, 0, v___y_5760_);
lean_ctor_set(v___x_5834_, 1, v___x_5833_);
v___x_5835_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__13);
v___x_5836_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__14));
v___x_5837_ = l_Lean_addMacroScope(v___y_5755_, v___x_5836_, v___y_5757_);
v___x_5838_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5838_, 0, v___y_5760_);
lean_ctor_set(v___x_5838_, 1, v___x_5835_);
lean_ctor_set(v___x_5838_, 2, v___x_5837_);
lean_ctor_set(v___x_5838_, 3, v___y_5747_);
v___x_5839_ = l_Lean_Syntax_node3(v___y_5760_, v___x_5832_, v___y_5750_, v___x_5834_, v___x_5838_);
v___x_5840_ = l_Lean_Syntax_node4(v___y_5760_, v___y_5740_, v___y_5753_, v___x_5839_, v___y_5738_, v___y_5749_);
v___x_5841_ = l_Lean_Syntax_node5(v___y_5760_, v___x_5767_, v___x_5769_, v___x_5818_, v___x_5830_, v___x_5840_, v___y_5749_);
v___x_5842_ = l_Lean_Syntax_node2(v___y_5760_, v___y_5745_, v___x_5813_, v___x_5841_);
v___x_5843_ = l_Lean_Syntax_node4(v___y_5760_, v___y_5739_, v___y_5759_, v___y_5735_, v___x_5801_, v___x_5842_);
v___x_5844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5844_, 0, v___x_5843_);
lean_ctor_set(v___x_5844_, 1, v___y_5742_);
return v___x_5844_;
}
v___jp_5845_:
{
lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; lean_object* v___x_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; lean_object* v___x_5891_; lean_object* v___x_5892_; lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___x_5899_; lean_object* v___x_5900_; lean_object* v___x_5901_; lean_object* v___x_5902_; lean_object* v___x_5903_; lean_object* v___x_5904_; lean_object* v___x_5905_; lean_object* v___x_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; lean_object* v___x_5915_; lean_object* v___x_5916_; lean_object* v___x_5917_; lean_object* v___x_5918_; lean_object* v___x_5919_; lean_object* v___x_5920_; lean_object* v___x_5921_; lean_object* v___x_5922_; lean_object* v___x_5923_; lean_object* v___x_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; lean_object* v___x_5928_; lean_object* v___x_5929_; lean_object* v___x_5930_; lean_object* v___x_5931_; lean_object* v___x_5932_; lean_object* v___x_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; 
lean_inc_ref(v___y_5870_);
v___x_5877_ = l_Array_append___redArg(v___y_5870_, v___y_5876_);
lean_dec_ref(v___y_5876_);
lean_inc_n(v___y_5850_, 4);
lean_inc_n(v___y_5874_, 21);
v___x_5878_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5878_, 0, v___y_5874_);
lean_ctor_set(v___x_5878_, 1, v___y_5850_);
lean_ctor_set(v___x_5878_, 2, v___x_5877_);
lean_inc(v___y_5847_);
lean_inc_n(v___y_5866_, 2);
lean_inc(v___y_5849_);
v___x_5879_ = l_Lean_Syntax_node4(v___y_5874_, v___y_5849_, v___y_5866_, v___y_5875_, v___y_5847_, v___x_5878_);
lean_inc(v___y_5873_);
v___x_5880_ = l_Lean_Syntax_node4(v___y_5874_, v___y_5873_, v___y_5872_, v___y_5863_, v___y_5869_, v___x_5879_);
lean_inc_n(v___y_5855_, 3);
lean_inc(v___y_5865_);
v___x_5881_ = l_Lean_Syntax_node4(v___y_5874_, v___y_5865_, v___y_5855_, v___y_5855_, v___y_5858_, v___x_5880_);
v___x_5882_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__27));
v___x_5883_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__28));
v___x_5884_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5884_, 0, v___y_5874_);
lean_ctor_set(v___x_5884_, 1, v___x_5883_);
v___x_5885_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__30);
v___x_5886_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__31));
lean_inc_n(v___y_5871_, 3);
lean_inc_n(v___y_5867_, 3);
v___x_5887_ = l_Lean_addMacroScope(v___y_5867_, v___x_5886_, v___y_5871_);
v___x_5888_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__32));
lean_inc_n(v___y_5868_, 2);
v___x_5889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5889_, 0, v___x_5888_);
lean_ctor_set(v___x_5889_, 1, v___y_5868_);
lean_inc_n(v___y_5856_, 3);
v___x_5890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5890_, 0, v___x_5889_);
lean_ctor_set(v___x_5890_, 1, v___y_5856_);
v___x_5891_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5891_, 0, v___y_5874_);
lean_ctor_set(v___x_5891_, 1, v___x_5885_);
lean_ctor_set(v___x_5891_, 2, v___x_5887_);
lean_ctor_set(v___x_5891_, 3, v___x_5890_);
v___x_5892_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__35));
lean_inc_ref_n(v___y_5852_, 3);
lean_inc_ref_n(v___y_5857_, 7);
lean_inc_ref_n(v___y_5853_, 10);
v___x_5893_ = l_Lean_Name_mkStr4(v___y_5853_, v___y_5857_, v___y_5852_, v___x_5892_);
v___x_5894_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__21));
v___x_5895_ = l_Lean_Name_mkStr4(v___y_5853_, v___y_5857_, v___y_5852_, v___x_5894_);
v___x_5896_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__22));
v___x_5897_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5897_, 0, v___y_5874_);
lean_ctor_set(v___x_5897_, 1, v___x_5896_);
v___x_5898_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__24));
v___x_5899_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__26);
v___x_5900_ = lean_box(0);
v___x_5901_ = l_Lean_addMacroScope(v___y_5867_, v___x_5900_, v___y_5871_);
v___x_5902_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__28));
lean_inc_ref_n(v___y_5846_, 4);
v___x_5903_ = l_Lean_Name_mkStr3(v___y_5853_, v___y_5857_, v___y_5846_);
v___x_5904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5904_, 0, v___x_5903_);
v___x_5905_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__29));
v___x_5906_ = l_Lean_Name_mkStr3(v___y_5853_, v___x_5905_, v___y_5846_);
v___x_5907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5907_, 0, v___x_5906_);
v___x_5908_ = l_Lean_Name_mkStr2(v___y_5853_, v___x_5905_);
v___x_5909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5909_, 0, v___x_5908_);
v___x_5910_ = l_Lean_Name_mkStr2(v___y_5853_, v___y_5857_);
v___x_5911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5911_, 0, v___x_5910_);
v___x_5912_ = l_Lean_Name_mkStr1(v___y_5853_);
v___x_5913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5913_, 0, v___x_5912_);
v___x_5914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5914_, 0, v___x_5913_);
lean_ctor_set(v___x_5914_, 1, v___y_5856_);
v___x_5915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5915_, 0, v___x_5911_);
lean_ctor_set(v___x_5915_, 1, v___x_5914_);
v___x_5916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5916_, 0, v___x_5909_);
lean_ctor_set(v___x_5916_, 1, v___x_5915_);
v___x_5917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5917_, 0, v___x_5907_);
lean_ctor_set(v___x_5917_, 1, v___x_5916_);
v___x_5918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5918_, 0, v___x_5904_);
lean_ctor_set(v___x_5918_, 1, v___x_5917_);
v___x_5919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5919_, 0, v___x_5902_);
lean_ctor_set(v___x_5919_, 1, v___x_5918_);
v___x_5920_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5920_, 0, v___y_5874_);
lean_ctor_set(v___x_5920_, 1, v___x_5899_);
lean_ctor_set(v___x_5920_, 2, v___x_5901_);
lean_ctor_set(v___x_5920_, 3, v___x_5919_);
v___x_5921_ = l_Lean_Syntax_node1(v___y_5874_, v___x_5898_, v___x_5920_);
v___x_5922_ = l_Lean_Syntax_node2(v___y_5874_, v___x_5895_, v___x_5897_, v___x_5921_);
v___x_5923_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__37));
v___x_5924_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__38));
v___x_5925_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5925_, 0, v___y_5874_);
lean_ctor_set(v___x_5925_, 1, v___x_5924_);
v___x_5926_ = l_Lean_Syntax_node1(v___y_5874_, v___x_5923_, v___x_5925_);
v___x_5927_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__7));
v___x_5928_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5928_, 0, v___y_5874_);
lean_ctor_set(v___x_5928_, 1, v___x_5927_);
lean_inc(v___y_5861_);
v___x_5929_ = l_Lean_Syntax_node1(v___y_5874_, v___y_5850_, v___y_5861_);
lean_inc(v___x_5926_);
v___x_5930_ = l_Lean_Syntax_node3(v___y_5874_, v___y_5850_, v___x_5926_, v___x_5928_, v___x_5929_);
v___x_5931_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__33));
v___x_5932_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5932_, 0, v___y_5874_);
lean_ctor_set(v___x_5932_, 1, v___x_5931_);
v___x_5933_ = l_Lean_Syntax_node3(v___y_5874_, v___x_5893_, v___x_5922_, v___x_5930_, v___x_5932_);
v___x_5934_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__14));
v___x_5935_ = l_Lean_Name_mkStr4(v___y_5853_, v___y_5857_, v___y_5852_, v___x_5934_);
v___x_5936_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5, &l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__5);
v___x_5937_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__6));
v___x_5938_ = l_Lean_addMacroScope(v___y_5867_, v___x_5937_, v___y_5871_);
v___x_5939_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__7));
v___x_5940_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5940_, 0, v___x_5939_);
lean_ctor_set(v___x_5940_, 1, v___y_5868_);
v___x_5941_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_mkConfigDeclDef___closed__9));
v___x_5942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5942_, 0, v___x_5941_);
lean_ctor_set(v___x_5942_, 1, v___y_5856_);
v___x_5943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5943_, 0, v___x_5940_);
lean_ctor_set(v___x_5943_, 1, v___x_5942_);
v___x_5944_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5944_, 0, v___y_5874_);
lean_ctor_set(v___x_5944_, 1, v___x_5936_);
lean_ctor_set(v___x_5944_, 2, v___x_5938_);
lean_ctor_set(v___x_5944_, 3, v___x_5943_);
v___x_5945_ = l_Lean_Syntax_node1(v___y_5874_, v___y_5850_, v___y_5862_);
lean_inc(v___x_5935_);
v___x_5946_ = l_Lean_Syntax_node2(v___y_5874_, v___x_5935_, v___x_5944_, v___x_5945_);
lean_inc(v___y_5859_);
lean_inc(v___y_5860_);
v___x_5947_ = l_Lean_Syntax_node8(v___y_5874_, v___x_5882_, v___y_5855_, v___x_5884_, v___y_5860_, v___y_5859_, v___x_5891_, v___x_5933_, v___y_5866_, v___x_5946_);
v___x_5948_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__39));
v___x_5949_ = l_Lean_Name_mkStr4(v___y_5853_, v___y_5857_, v___y_5846_, v___x_5948_);
v___x_5950_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__40));
v___x_5951_ = l_Lean_Name_mkStr4(v___y_5853_, v___y_5857_, v___y_5846_, v___x_5950_);
if (lean_obj_tag(v___y_5864_) == 1)
{
lean_object* v_val_5952_; lean_object* v___x_5953_; 
v_val_5952_ = lean_ctor_get(v___y_5864_, 0);
lean_inc(v_val_5952_);
lean_dec_ref_known(v___y_5864_, 1);
v___x_5953_ = l_Array_mkArray1___redArg(v_val_5952_);
v___y_5734_ = v___y_5846_;
v___y_5735_ = v___x_5947_;
v___y_5736_ = v___x_5951_;
v___y_5737_ = v___x_5927_;
v___y_5738_ = v___y_5847_;
v___y_5739_ = v___y_5850_;
v___y_5740_ = v___y_5849_;
v___y_5741_ = v___y_5848_;
v___y_5742_ = v___y_5851_;
v___y_5743_ = v___y_5852_;
v___y_5744_ = v___y_5853_;
v___y_5745_ = v___x_5949_;
v___y_5746_ = v___y_5854_;
v___y_5747_ = v___y_5856_;
v___y_5748_ = v___y_5857_;
v___y_5749_ = v___y_5855_;
v___y_5750_ = v___y_5860_;
v___y_5751_ = v___y_5859_;
v___y_5752_ = v___y_5861_;
v___y_5753_ = v___y_5866_;
v___y_5754_ = v___x_5926_;
v___y_5755_ = v___y_5867_;
v___y_5756_ = v___y_5868_;
v___y_5757_ = v___y_5871_;
v___y_5758_ = v___y_5870_;
v___y_5759_ = v___x_5881_;
v___y_5760_ = v___y_5874_;
v___y_5761_ = v___x_5935_;
v___y_5762_ = v___x_5953_;
goto v___jp_5733_;
}
else
{
lean_object* v___x_5954_; 
lean_dec(v___y_5864_);
v___x_5954_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_5734_ = v___y_5846_;
v___y_5735_ = v___x_5947_;
v___y_5736_ = v___x_5951_;
v___y_5737_ = v___x_5927_;
v___y_5738_ = v___y_5847_;
v___y_5739_ = v___y_5850_;
v___y_5740_ = v___y_5849_;
v___y_5741_ = v___y_5848_;
v___y_5742_ = v___y_5851_;
v___y_5743_ = v___y_5852_;
v___y_5744_ = v___y_5853_;
v___y_5745_ = v___x_5949_;
v___y_5746_ = v___y_5854_;
v___y_5747_ = v___y_5856_;
v___y_5748_ = v___y_5857_;
v___y_5749_ = v___y_5855_;
v___y_5750_ = v___y_5860_;
v___y_5751_ = v___y_5859_;
v___y_5752_ = v___y_5861_;
v___y_5753_ = v___y_5866_;
v___y_5754_ = v___x_5926_;
v___y_5755_ = v___y_5867_;
v___y_5756_ = v___y_5868_;
v___y_5757_ = v___y_5871_;
v___y_5758_ = v___y_5870_;
v___y_5759_ = v___x_5881_;
v___y_5760_ = v___y_5874_;
v___y_5761_ = v___x_5935_;
v___y_5762_ = v___x_5954_;
goto v___jp_5733_;
}
}
v___jp_5955_:
{
lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; 
lean_inc_ref(v___y_5976_);
v___x_5982_ = l_Array_append___redArg(v___y_5976_, v___y_5981_);
lean_dec_ref(v___y_5981_);
lean_inc(v___y_5958_);
lean_inc_n(v___y_5979_, 6);
v___x_5983_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5983_, 0, v___y_5979_);
lean_ctor_set(v___x_5983_, 1, v___y_5958_);
lean_ctor_set(v___x_5983_, 2, v___x_5982_);
v___x_5984_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__55));
lean_inc_ref(v___y_5960_);
lean_inc_ref(v___y_5965_);
lean_inc_ref(v___y_5962_);
v___x_5985_ = l_Lean_Name_mkStr4(v___y_5962_, v___y_5965_, v___y_5960_, v___x_5984_);
v___x_5986_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__38));
v___x_5987_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5987_, 0, v___y_5979_);
lean_ctor_set(v___x_5987_, 1, v___x_5986_);
v___x_5988_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__12, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__12_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__12);
v___x_5989_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__13));
lean_inc(v___y_5975_);
lean_inc(v___y_5973_);
v___x_5990_ = l_Lean_addMacroScope(v___y_5973_, v___x_5989_, v___y_5975_);
v___x_5991_ = lean_box(0);
v___x_5992_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__16));
lean_inc(v___y_5964_);
v___x_5993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5993_, 0, v___x_5992_);
lean_ctor_set(v___x_5993_, 1, v___y_5964_);
v___x_5994_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5994_, 0, v___y_5979_);
lean_ctor_set(v___x_5994_, 1, v___x_5988_);
lean_ctor_set(v___x_5994_, 2, v___x_5990_);
lean_ctor_set(v___x_5994_, 3, v___x_5993_);
lean_inc_ref(v___x_5987_);
lean_inc(v___x_5985_);
v___x_5995_ = l_Lean_Syntax_node2(v___y_5979_, v___x_5985_, v___x_5987_, v___x_5994_);
v___x_5996_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__13));
v___x_5997_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5997_, 0, v___y_5979_);
lean_ctor_set(v___x_5997_, 1, v___x_5996_);
lean_inc_n(v___y_5963_, 2);
lean_inc(v___y_5967_);
v___x_5998_ = l_Lean_Syntax_node2(v___y_5979_, v___y_5967_, v___y_5963_, v___y_5963_);
if (lean_obj_tag(v___y_5974_) == 1)
{
lean_object* v_val_5999_; lean_object* v___x_6000_; 
v_val_5999_ = lean_ctor_get(v___y_5974_, 0);
lean_inc(v_val_5999_);
lean_dec_ref_known(v___y_5974_, 1);
v___x_6000_ = l_Array_mkArray1___redArg(v_val_5999_);
v___y_5846_ = v___y_5956_;
v___y_5847_ = v___x_5998_;
v___y_5848_ = v___y_5957_;
v___y_5849_ = v___y_5959_;
v___y_5850_ = v___y_5958_;
v___y_5851_ = v___y_5961_;
v___y_5852_ = v___y_5960_;
v___y_5853_ = v___y_5962_;
v___y_5854_ = v___x_5985_;
v___y_5855_ = v___y_5963_;
v___y_5856_ = v___y_5964_;
v___y_5857_ = v___y_5965_;
v___y_5858_ = v___y_5966_;
v___y_5859_ = v___x_5987_;
v___y_5860_ = v___y_5968_;
v___y_5861_ = v___y_5969_;
v___y_5862_ = v___y_5970_;
v___y_5863_ = v___x_5983_;
v___y_5864_ = v___y_5971_;
v___y_5865_ = v___y_5972_;
v___y_5866_ = v___x_5997_;
v___y_5867_ = v___y_5973_;
v___y_5868_ = v___x_5991_;
v___y_5869_ = v___x_5995_;
v___y_5870_ = v___y_5976_;
v___y_5871_ = v___y_5975_;
v___y_5872_ = v___y_5977_;
v___y_5873_ = v___y_5978_;
v___y_5874_ = v___y_5979_;
v___y_5875_ = v___y_5980_;
v___y_5876_ = v___x_6000_;
goto v___jp_5845_;
}
else
{
lean_object* v___x_6001_; 
lean_dec(v___y_5974_);
v___x_6001_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_5846_ = v___y_5956_;
v___y_5847_ = v___x_5998_;
v___y_5848_ = v___y_5957_;
v___y_5849_ = v___y_5959_;
v___y_5850_ = v___y_5958_;
v___y_5851_ = v___y_5961_;
v___y_5852_ = v___y_5960_;
v___y_5853_ = v___y_5962_;
v___y_5854_ = v___x_5985_;
v___y_5855_ = v___y_5963_;
v___y_5856_ = v___y_5964_;
v___y_5857_ = v___y_5965_;
v___y_5858_ = v___y_5966_;
v___y_5859_ = v___x_5987_;
v___y_5860_ = v___y_5968_;
v___y_5861_ = v___y_5969_;
v___y_5862_ = v___y_5970_;
v___y_5863_ = v___x_5983_;
v___y_5864_ = v___y_5971_;
v___y_5865_ = v___y_5972_;
v___y_5866_ = v___x_5997_;
v___y_5867_ = v___y_5973_;
v___y_5868_ = v___x_5991_;
v___y_5869_ = v___x_5995_;
v___y_5870_ = v___y_5976_;
v___y_5871_ = v___y_5975_;
v___y_5872_ = v___y_5977_;
v___y_5873_ = v___y_5978_;
v___y_5874_ = v___y_5979_;
v___y_5875_ = v___y_5980_;
v___y_5876_ = v___x_6001_;
goto v___jp_5845_;
}
}
v___jp_6003_:
{
uint8_t v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; 
v___x_6027_ = 0;
v___x_6028_ = l_Lean_mkIdentFrom(v___y_6020_, v___y_6026_, v___x_6027_);
lean_inc(v___y_6020_);
v___x_6029_ = l_Lake_Name_quoteFrom(v___y_6020_, v___y_6006_, v___x_6027_);
v___x_6030_ = l_Lake_ExternLib_keyword;
v___x_6031_ = l_Lake_Name_quoteFrom(v_kw_6002_, v___x_6030_, v___x_6027_);
v___x_6032_ = l_Lean_SourceInfo_fromRef(v___y_6013_, v___x_6027_);
lean_dec(v___y_6013_);
v___x_6033_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__16));
lean_inc_ref(v___y_6023_);
lean_inc(v___y_6008_);
lean_inc_n(v___x_6032_, 3);
v___x_6034_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6034_, 0, v___x_6032_);
lean_ctor_set(v___x_6034_, 1, v___y_6008_);
lean_ctor_set(v___x_6034_, 2, v___y_6023_);
lean_inc_ref(v___y_6024_);
v___x_6035_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_6035_, 0, v___x_6032_);
lean_ctor_set(v___x_6035_, 1, v___y_6024_);
v___x_6036_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__66));
lean_inc(v___y_6007_);
v___x_6037_ = l_Lean_Syntax_node1(v___x_6032_, v___y_6007_, v___x_6028_);
if (lean_obj_tag(v___y_6021_) == 1)
{
lean_object* v_val_6038_; lean_object* v___x_6039_; 
v_val_6038_ = lean_ctor_get(v___y_6021_, 0);
lean_inc(v_val_6038_);
lean_dec_ref_known(v___y_6021_, 1);
v___x_6039_ = l_Array_mkArray1___redArg(v_val_6038_);
v___y_5956_ = v___y_6005_;
v___y_5957_ = v___y_6009_;
v___y_5958_ = v___y_6008_;
v___y_5959_ = v___y_6010_;
v___y_5960_ = v___y_6011_;
v___y_5961_ = v___y_6012_;
v___y_5962_ = v___y_6014_;
v___y_5963_ = v___x_6034_;
v___y_5964_ = v___y_6017_;
v___y_5965_ = v___y_6016_;
v___y_5966_ = v___x_6035_;
v___y_5967_ = v___y_6019_;
v___y_5968_ = v___y_6020_;
v___y_5969_ = v___x_6029_;
v___y_5970_ = v___x_6031_;
v___y_5971_ = v___y_6004_;
v___y_5972_ = v___x_6033_;
v___y_5973_ = v___y_6015_;
v___y_5974_ = v___y_6018_;
v___y_5975_ = v___y_6022_;
v___y_5976_ = v___y_6023_;
v___y_5977_ = v___x_6037_;
v___y_5978_ = v___x_6036_;
v___y_5979_ = v___x_6032_;
v___y_5980_ = v___y_6025_;
v___y_5981_ = v___x_6039_;
goto v___jp_5955_;
}
else
{
lean_object* v___x_6040_; 
lean_dec(v___y_6021_);
v___x_6040_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__34));
v___y_5956_ = v___y_6005_;
v___y_5957_ = v___y_6009_;
v___y_5958_ = v___y_6008_;
v___y_5959_ = v___y_6010_;
v___y_5960_ = v___y_6011_;
v___y_5961_ = v___y_6012_;
v___y_5962_ = v___y_6014_;
v___y_5963_ = v___x_6034_;
v___y_5964_ = v___y_6017_;
v___y_5965_ = v___y_6016_;
v___y_5966_ = v___x_6035_;
v___y_5967_ = v___y_6019_;
v___y_5968_ = v___y_6020_;
v___y_5969_ = v___x_6029_;
v___y_5970_ = v___x_6031_;
v___y_5971_ = v___y_6004_;
v___y_5972_ = v___x_6033_;
v___y_5973_ = v___y_6015_;
v___y_5974_ = v___y_6018_;
v___y_5975_ = v___y_6022_;
v___y_5976_ = v___y_6023_;
v___y_5977_ = v___x_6037_;
v___y_5978_ = v___x_6036_;
v___y_5979_ = v___x_6032_;
v___y_5980_ = v___y_6025_;
v___y_5981_ = v___x_6040_;
goto v___jp_5955_;
}
}
v___jp_6041_:
{
lean_object* v_methods_6055_; lean_object* v_quotContext_6056_; lean_object* v_currMacroScope_6057_; lean_object* v_currRecDepth_6058_; lean_object* v_maxRecDepth_6059_; lean_object* v_ref_6060_; lean_object* v_ref_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v_a_6064_; lean_object* v_a_6065_; lean_object* v___x_6066_; lean_object* v___x_6067_; lean_object* v___x_6068_; lean_object* v___x_6069_; lean_object* v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; lean_object* v_a_6076_; lean_object* v_a_6077_; lean_object* v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; lean_object* v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; lean_object* v___x_6098_; lean_object* v___x_6099_; lean_object* v___x_6100_; lean_object* v___x_6101_; lean_object* v___x_6102_; lean_object* v___x_6103_; lean_object* v___x_6104_; uint8_t v___x_6105_; 
v_methods_6055_ = lean_ctor_get(v___y_6053_, 0);
v_quotContext_6056_ = lean_ctor_get(v___y_6053_, 1);
v_currMacroScope_6057_ = lean_ctor_get(v___y_6053_, 2);
v_currRecDepth_6058_ = lean_ctor_get(v___y_6053_, 3);
v_maxRecDepth_6059_ = lean_ctor_get(v___y_6053_, 4);
v_ref_6060_ = lean_ctor_get(v___y_6053_, 5);
v_ref_6061_ = l_Lean_replaceRef(v_kw_6002_, v_ref_6060_);
lean_inc(v_ref_6061_);
lean_inc(v_maxRecDepth_6059_);
lean_inc(v_currRecDepth_6058_);
lean_inc_n(v_currMacroScope_6057_, 3);
lean_inc_n(v_quotContext_6056_, 3);
lean_inc(v_methods_6055_);
v___x_6062_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6062_, 0, v_methods_6055_);
lean_ctor_set(v___x_6062_, 1, v_quotContext_6056_);
lean_ctor_set(v___x_6062_, 2, v_currMacroScope_6057_);
lean_ctor_set(v___x_6062_, 3, v_currRecDepth_6058_);
lean_ctor_set(v___x_6062_, 4, v_maxRecDepth_6059_);
lean_ctor_set(v___x_6062_, 5, v_ref_6061_);
v___x_6063_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0(v_ref_6061_, v___x_6062_, v___y_6054_);
v_a_6064_ = lean_ctor_get(v___x_6063_, 0);
lean_inc_n(v_a_6064_, 5);
v_a_6065_ = lean_ctor_get(v___x_6063_, 1);
lean_inc(v_a_6065_);
lean_dec_ref(v___x_6063_);
v___x_6066_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__54));
v___x_6067_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__41));
lean_inc_ref_n(v___y_6051_, 3);
lean_inc_ref_n(v___y_6048_, 3);
v___x_6068_ = l_Lean_Name_mkStr4(v___y_6048_, v___y_6051_, v___x_6066_, v___x_6067_);
v___x_6069_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__42));
v___x_6070_ = l_Lean_Name_mkStr4(v___y_6048_, v___y_6051_, v___x_6066_, v___x_6069_);
v___x_6071_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__44));
v___x_6072_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__45);
v___x_6073_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6073_, 0, v_a_6064_);
lean_ctor_set(v___x_6073_, 1, v___x_6071_);
lean_ctor_set(v___x_6073_, 2, v___x_6072_);
lean_inc_ref(v___x_6073_);
lean_inc(v___x_6070_);
v___x_6074_ = l_Lean_Syntax_node1(v_a_6064_, v___x_6070_, v___x_6073_);
v___x_6075_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__0(v_ref_6061_, v___x_6062_, v_a_6065_);
lean_dec_ref_known(v___x_6062_, 6);
v_a_6076_ = lean_ctor_get(v___x_6075_, 0);
lean_inc_n(v_a_6076_, 5);
v_a_6077_ = lean_ctor_get(v___x_6075_, 1);
lean_inc(v_a_6077_);
lean_dec_ref(v___x_6075_);
v___x_6078_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__23);
v___x_6079_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__24));
v___x_6080_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__25));
v___x_6081_ = l_Lean_addMacroScope(v_quotContext_6056_, v___x_6080_, v_currMacroScope_6057_);
v___x_6082_ = lean_box(0);
v___x_6083_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_6083_, 0, v_a_6064_);
lean_ctor_set(v___x_6083_, 1, v___x_6078_);
lean_ctor_set(v___x_6083_, 2, v___x_6081_);
lean_ctor_set(v___x_6083_, 3, v___x_6082_);
v___x_6084_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___closed__41));
v___x_6085_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__46));
v___x_6086_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__47));
v___x_6087_ = l_Lean_Name_mkStr4(v___y_6048_, v___y_6051_, v___x_6085_, v___x_6086_);
lean_inc(v___x_6087_);
v___x_6088_ = l_Lean_Syntax_node2(v_a_6064_, v___x_6087_, v___x_6083_, v___x_6073_);
lean_inc(v___x_6068_);
v___x_6089_ = l_Lean_Syntax_node2(v_a_6064_, v___x_6068_, v___x_6074_, v___x_6088_);
v___x_6090_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6090_, 0, v_a_6076_);
lean_ctor_set(v___x_6090_, 1, v___x_6071_);
lean_ctor_set(v___x_6090_, 2, v___x_6072_);
lean_inc_ref(v___x_6090_);
v___x_6091_ = l_Lean_Syntax_node1(v_a_6076_, v___x_6070_, v___x_6090_);
v___x_6092_ = lean_obj_once(&l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__18, &l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__18_once, _init_l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__18);
v___x_6093_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__20));
v___x_6094_ = l_Lean_addMacroScope(v_quotContext_6056_, v___x_6093_, v_currMacroScope_6057_);
v___x_6095_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_6095_, 0, v_a_6076_);
lean_ctor_set(v___x_6095_, 1, v___x_6092_);
lean_ctor_set(v___x_6095_, 2, v___x_6094_);
lean_ctor_set(v___x_6095_, 3, v___x_6082_);
v___x_6096_ = l_Lean_Syntax_node2(v_a_6076_, v___x_6087_, v___x_6095_, v___x_6090_);
v___x_6097_ = l_Lean_Syntax_node2(v_a_6076_, v___x_6068_, v___x_6091_, v___x_6096_);
v___x_6098_ = lean_mk_empty_array_with_capacity(v___x_5732_);
v___x_6099_ = lean_array_push(v___x_6098_, v___x_6089_);
v___x_6100_ = lean_array_push(v___x_6099_, v___x_6097_);
v___x_6101_ = l_Lake_DSL_expandAttrs(v___y_6050_);
v___x_6102_ = l_Array_append___redArg(v___x_6100_, v___x_6101_);
lean_dec_ref(v___x_6101_);
v___x_6103_ = l_Lake_DSL_expandIdentOrStrAsIdent(v___y_6044_);
v___x_6104_ = l_Lean_TSyntax_getId(v___x_6103_);
v___x_6105_ = l_Lean_Name_hasMacroScopes(v___x_6104_);
if (v___x_6105_ == 0)
{
lean_object* v___x_6106_; 
lean_inc(v___x_6104_);
v___x_6106_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1(v___x_6104_);
lean_inc(v_currMacroScope_6057_);
lean_inc(v_quotContext_6056_);
v___y_6004_ = v___y_6042_;
v___y_6005_ = v___y_6043_;
v___y_6006_ = v___x_6104_;
v___y_6007_ = v___x_6084_;
v___y_6008_ = v___x_6071_;
v___y_6009_ = v___x_6102_;
v___y_6010_ = v___y_6047_;
v___y_6011_ = v___x_6066_;
v___y_6012_ = v_a_6077_;
v___y_6013_ = v_ref_6061_;
v___y_6014_ = v___y_6048_;
v___y_6015_ = v_quotContext_6056_;
v___y_6016_ = v___y_6051_;
v___y_6017_ = v___x_6082_;
v___y_6018_ = v_wds_x3f_6052_;
v___y_6019_ = v___y_6045_;
v___y_6020_ = v___x_6103_;
v___y_6021_ = v___y_6046_;
v___y_6022_ = v_currMacroScope_6057_;
v___y_6023_ = v___x_6072_;
v___y_6024_ = v___x_6079_;
v___y_6025_ = v___y_6049_;
v___y_6026_ = v___x_6106_;
goto v___jp_6003_;
}
else
{
lean_object* v_view_6107_; lean_object* v_name_6108_; lean_object* v_imported_6109_; lean_object* v_ctx_6110_; lean_object* v_scopes_6111_; lean_object* v___x_6113_; uint8_t v_isShared_6114_; uint8_t v_isSharedCheck_6120_; 
lean_inc(v___x_6104_);
v_view_6107_ = l_Lean_extractMacroScopes(v___x_6104_);
v_name_6108_ = lean_ctor_get(v_view_6107_, 0);
v_imported_6109_ = lean_ctor_get(v_view_6107_, 1);
v_ctx_6110_ = lean_ctor_get(v_view_6107_, 2);
v_scopes_6111_ = lean_ctor_get(v_view_6107_, 3);
v_isSharedCheck_6120_ = !lean_is_exclusive(v_view_6107_);
if (v_isSharedCheck_6120_ == 0)
{
v___x_6113_ = v_view_6107_;
v_isShared_6114_ = v_isSharedCheck_6120_;
goto v_resetjp_6112_;
}
else
{
lean_inc(v_scopes_6111_);
lean_inc(v_ctx_6110_);
lean_inc(v_imported_6109_);
lean_inc(v_name_6108_);
lean_dec(v_view_6107_);
v___x_6113_ = lean_box(0);
v_isShared_6114_ = v_isSharedCheck_6120_;
goto v_resetjp_6112_;
}
v_resetjp_6112_:
{
lean_object* v___x_6115_; lean_object* v___x_6117_; 
v___x_6115_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___lam__1(v_name_6108_);
if (v_isShared_6114_ == 0)
{
lean_ctor_set(v___x_6113_, 0, v___x_6115_);
v___x_6117_ = v___x_6113_;
goto v_reusejp_6116_;
}
else
{
lean_object* v_reuseFailAlloc_6119_; 
v_reuseFailAlloc_6119_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_6119_, 0, v___x_6115_);
lean_ctor_set(v_reuseFailAlloc_6119_, 1, v_imported_6109_);
lean_ctor_set(v_reuseFailAlloc_6119_, 2, v_ctx_6110_);
lean_ctor_set(v_reuseFailAlloc_6119_, 3, v_scopes_6111_);
v___x_6117_ = v_reuseFailAlloc_6119_;
goto v_reusejp_6116_;
}
v_reusejp_6116_:
{
lean_object* v___x_6118_; 
v___x_6118_ = l_Lean_MacroScopesView_review(v___x_6117_);
lean_inc(v_currMacroScope_6057_);
lean_inc(v_quotContext_6056_);
v___y_6004_ = v___y_6042_;
v___y_6005_ = v___y_6043_;
v___y_6006_ = v___x_6104_;
v___y_6007_ = v___x_6084_;
v___y_6008_ = v___x_6071_;
v___y_6009_ = v___x_6102_;
v___y_6010_ = v___y_6047_;
v___y_6011_ = v___x_6066_;
v___y_6012_ = v_a_6077_;
v___y_6013_ = v_ref_6061_;
v___y_6014_ = v___y_6048_;
v___y_6015_ = v_quotContext_6056_;
v___y_6016_ = v___y_6051_;
v___y_6017_ = v___x_6082_;
v___y_6018_ = v_wds_x3f_6052_;
v___y_6019_ = v___y_6045_;
v___y_6020_ = v___x_6103_;
v___y_6021_ = v___y_6046_;
v___y_6022_ = v_currMacroScope_6057_;
v___y_6023_ = v___x_6072_;
v___y_6024_ = v___x_6079_;
v___y_6025_ = v___y_6049_;
v___y_6026_ = v___x_6118_;
goto v___jp_6003_;
}
}
}
}
v___jp_6123_:
{
lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; uint8_t v___x_6135_; 
v___x_6130_ = l_Lean_Syntax_getArg(v___x_6122_, v___x_5732_);
v___x_6131_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__52));
v___x_6132_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__53));
v___x_6133_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__57));
v___x_6134_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__59));
lean_inc(v___x_6130_);
v___x_6135_ = l_Lean_Syntax_isOfKind(v___x_6130_, v___x_6134_);
if (v___x_6135_ == 0)
{
lean_object* v___x_6136_; lean_object* v___x_6137_; 
lean_dec(v___x_6130_);
lean_dec(v_pkg_x3f_6127_);
lean_dec(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec(v___y_6124_);
lean_dec(v_kw_6002_);
v___x_6136_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6137_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6136_, v___y_6128_, v___y_6129_);
lean_dec(v___x_6122_);
return v___x_6137_;
}
else
{
lean_object* v___x_6138_; lean_object* v___x_6139_; uint8_t v___x_6140_; 
v___x_6138_ = l_Lean_Syntax_getArg(v___x_6130_, v___x_5732_);
v___x_6139_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__62));
lean_inc(v___x_6138_);
v___x_6140_ = l_Lean_Syntax_isOfKind(v___x_6138_, v___x_6139_);
if (v___x_6140_ == 0)
{
lean_object* v___x_6141_; lean_object* v___x_6142_; 
lean_dec(v___x_6138_);
lean_dec(v___x_6130_);
lean_dec(v_pkg_x3f_6127_);
lean_dec(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec(v___y_6124_);
lean_dec(v_kw_6002_);
v___x_6141_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6142_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6141_, v___y_6128_, v___y_6129_);
lean_dec(v___x_6122_);
return v___x_6142_;
}
else
{
lean_object* v___x_6143_; uint8_t v___x_6144_; 
v___x_6143_ = l_Lean_Syntax_getArg(v___x_6138_, v___x_5728_);
v___x_6144_ = l_Lean_Syntax_matchesNull(v___x_6143_, v___x_5728_);
if (v___x_6144_ == 0)
{
lean_object* v___x_6145_; lean_object* v___x_6146_; 
lean_dec(v___x_6138_);
lean_dec(v___x_6130_);
lean_dec(v_pkg_x3f_6127_);
lean_dec(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec(v___y_6124_);
lean_dec(v_kw_6002_);
v___x_6145_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6146_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6145_, v___y_6128_, v___y_6129_);
lean_dec(v___x_6122_);
return v___x_6146_;
}
else
{
lean_object* v___x_6147_; uint8_t v___x_6148_; 
v___x_6147_ = l_Lean_Syntax_getArg(v___x_6138_, v___x_5730_);
lean_dec(v___x_6138_);
v___x_6148_ = l_Lean_Syntax_matchesNull(v___x_6147_, v___x_5728_);
if (v___x_6148_ == 0)
{
lean_object* v___x_6149_; lean_object* v___x_6150_; 
lean_dec(v___x_6130_);
lean_dec(v_pkg_x3f_6127_);
lean_dec(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec(v___y_6124_);
lean_dec(v_kw_6002_);
v___x_6149_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6150_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6149_, v___y_6128_, v___y_6129_);
lean_dec(v___x_6122_);
return v___x_6150_;
}
else
{
lean_object* v___x_6151_; lean_object* v___x_6152_; uint8_t v___x_6153_; 
v___x_6151_ = l_Lean_Syntax_getArg(v___x_6130_, v___x_5730_);
v___x_6152_ = l_Lean_Syntax_getArg(v___x_6130_, v___x_6121_);
lean_dec(v___x_6130_);
v___x_6153_ = l_Lean_Syntax_isNone(v___x_6152_);
if (v___x_6153_ == 0)
{
uint8_t v___x_6154_; 
lean_inc(v___x_6152_);
v___x_6154_ = l_Lean_Syntax_matchesNull(v___x_6152_, v___x_5730_);
if (v___x_6154_ == 0)
{
lean_object* v___x_6155_; lean_object* v___x_6156_; 
lean_dec(v___x_6152_);
lean_dec(v___x_6151_);
lean_dec(v_pkg_x3f_6127_);
lean_dec(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec(v___y_6124_);
lean_dec(v_kw_6002_);
v___x_6155_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6156_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6155_, v___y_6128_, v___y_6129_);
lean_dec(v___x_6122_);
return v___x_6156_;
}
else
{
lean_object* v_wds_x3f_6157_; lean_object* v___x_6158_; uint8_t v___x_6159_; 
v_wds_x3f_6157_ = l_Lean_Syntax_getArg(v___x_6152_, v___x_5728_);
lean_dec(v___x_6152_);
v___x_6158_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___closed__64));
lean_inc(v_wds_x3f_6157_);
v___x_6159_ = l_Lean_Syntax_isOfKind(v_wds_x3f_6157_, v___x_6158_);
if (v___x_6159_ == 0)
{
lean_object* v___x_6160_; lean_object* v___x_6161_; 
lean_dec(v_wds_x3f_6157_);
lean_dec(v___x_6151_);
lean_dec(v_pkg_x3f_6127_);
lean_dec(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec(v___y_6124_);
lean_dec(v_kw_6002_);
v___x_6160_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6161_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6160_, v___y_6128_, v___y_6129_);
lean_dec(v___x_6122_);
return v___x_6161_;
}
else
{
lean_object* v___x_6162_; 
lean_dec(v___x_6122_);
v___x_6162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6162_, 0, v_wds_x3f_6157_);
v___y_6042_ = v___y_6124_;
v___y_6043_ = v___x_6133_;
v___y_6044_ = v___y_6125_;
v___y_6045_ = v___x_6139_;
v___y_6046_ = v_pkg_x3f_6127_;
v___y_6047_ = v___x_6134_;
v___y_6048_ = v___x_6131_;
v___y_6049_ = v___x_6151_;
v___y_6050_ = v___y_6126_;
v___y_6051_ = v___x_6132_;
v_wds_x3f_6052_ = v___x_6162_;
v___y_6053_ = v___y_6128_;
v___y_6054_ = v___y_6129_;
goto v___jp_6041_;
}
}
}
else
{
lean_object* v___x_6163_; 
lean_dec(v___x_6152_);
lean_dec(v___x_6122_);
v___x_6163_ = lean_box(0);
v___y_6042_ = v___y_6124_;
v___y_6043_ = v___x_6133_;
v___y_6044_ = v___y_6125_;
v___y_6045_ = v___x_6139_;
v___y_6046_ = v_pkg_x3f_6127_;
v___y_6047_ = v___x_6134_;
v___y_6048_ = v___x_6131_;
v___y_6049_ = v___x_6151_;
v___y_6050_ = v___y_6126_;
v___y_6051_ = v___x_6132_;
v_wds_x3f_6052_ = v___x_6163_;
v___y_6053_ = v___y_6128_;
v___y_6054_ = v___y_6129_;
goto v___jp_6041_;
}
}
}
}
}
}
v___jp_6165_:
{
uint8_t v___x_6168_; 
lean_inc(v___x_6122_);
v___x_6168_ = l_Lean_Syntax_isOfKind(v___x_6122_, v___x_6164_);
if (v___x_6168_ == 0)
{
lean_object* v___x_6169_; lean_object* v___x_6170_; 
lean_dec(v___y_6167_);
lean_dec(v___y_6166_);
lean_dec(v_kw_6002_);
v___x_6169_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6170_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6169_, v_a_5722_, v_a_5723_);
lean_dec(v___x_6122_);
return v___x_6170_;
}
else
{
lean_object* v_nameStx_6171_; lean_object* v___x_6172_; uint8_t v___x_6173_; 
v_nameStx_6171_ = l_Lean_Syntax_getArg(v___x_6122_, v___x_5728_);
v___x_6172_ = l_Lean_Syntax_getArg(v___x_6122_, v___x_5730_);
v___x_6173_ = l_Lean_Syntax_isNone(v___x_6172_);
if (v___x_6173_ == 0)
{
uint8_t v___x_6174_; 
lean_inc(v___x_6172_);
v___x_6174_ = l_Lean_Syntax_matchesNull(v___x_6172_, v___x_5730_);
if (v___x_6174_ == 0)
{
lean_object* v___x_6175_; lean_object* v___x_6176_; 
lean_dec(v___x_6172_);
lean_dec(v_nameStx_6171_);
lean_dec(v___y_6167_);
lean_dec(v___y_6166_);
lean_dec(v_kw_6002_);
v___x_6175_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__21));
v___x_6176_ = l_Lean_Macro_throwErrorAt___redArg(v___x_6122_, v___x_6175_, v_a_5722_, v_a_5723_);
lean_dec(v___x_6122_);
return v___x_6176_;
}
else
{
lean_object* v_pkg_x3f_6177_; lean_object* v___x_6178_; 
v_pkg_x3f_6177_ = l_Lean_Syntax_getArg(v___x_6172_, v___x_5728_);
lean_dec(v___x_6172_);
v___x_6178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6178_, 0, v_pkg_x3f_6177_);
v___y_6124_ = v___y_6167_;
v___y_6125_ = v_nameStx_6171_;
v___y_6126_ = v___y_6166_;
v_pkg_x3f_6127_ = v___x_6178_;
v___y_6128_ = v_a_5722_;
v___y_6129_ = v_a_5723_;
goto v___jp_6123_;
}
}
else
{
lean_object* v___x_6179_; 
lean_dec(v___x_6172_);
v___x_6179_ = lean_box(0);
v___y_6124_ = v___y_6167_;
v___y_6125_ = v_nameStx_6171_;
v___y_6126_ = v___y_6166_;
v_pkg_x3f_6127_ = v___x_6179_;
v___y_6128_ = v_a_5722_;
v___y_6129_ = v_a_5723_;
goto v___jp_6123_;
}
}
}
v___jp_6180_:
{
lean_object* v___x_6182_; 
v___x_6182_ = l_Lean_Syntax_getOptional_x3f(v___x_5729_);
lean_dec(v___x_5729_);
if (!lean_is_scalar(v___x_6182_))
{
lean_object* v_val_6184_; lean_object* v___x_6186_; uint8_t v_isShared_6187_; uint8_t v_isSharedCheck_6191_; 
v_val_6184_ = lean_ctor_get(v___x_6182_, 0);
v_isSharedCheck_6191_ = !lean_is_exclusive(v___x_6182_);
if (v_isSharedCheck_6191_ == 0)
{
v___x_6186_ = v___x_6182_;
v_isShared_6187_ = v_isSharedCheck_6191_;
goto v_resetjp_6185_;
}
else
{
lean_inc(v_val_6184_);
lean_dec(v___x_6182_);
v___x_6186_ = lean_box(0);
v_isShared_6187_ = v_isSharedCheck_6191_;
goto v_resetjp_6185_;
}
v_resetjp_6185_:
{
lean_object* v___x_6189_; 
if (v_isShared_6187_ == 0)
{
v___x_6189_ = v___x_6186_;
goto v_reusejp_6188_;
}
else
{
lean_object* v_reuseFailAlloc_6190_; 
v_reuseFailAlloc_6190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6190_, 0, v_val_6184_);
v___x_6189_ = v_reuseFailAlloc_6190_;
goto v_reusejp_6188_;
}
v_reusejp_6188_:
{
v___y_6166_ = v___y_6181_;
v___y_6167_ = v___x_6189_;
goto v___jp_6165_;
}
}
}
else
{
lean_object* v___x_6183_; 
v___x_6183_ = lean_box(0);
v___y_6166_ = v___y_6181_;
v___y_6167_ = v___x_6183_;
goto v___jp_6165_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___boxed(lean_object* v_stx_6202_, lean_object* v_a_6203_, lean_object* v_a_6204_){
_start:
{
lean_object* v_res_6205_; 
v_res_6205_ = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand(v_stx_6202_, v_a_6203_, v_a_6204_);
lean_dec_ref(v_a_6203_);
return v_res_6205_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1(){
_start:
{
lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; 
v___x_6211_ = l_Lean_Elab_macroAttribute;
v___x_6212_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___closed__1));
v___x_6213_ = ((lean_object*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___closed__1));
v___x_6214_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_6211_, v___x_6212_, v___x_6213_, v___x_6214_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___boxed(lean_object* v_a_6217_){
_start:
{
lean_object* v_res_6218_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1();
v_res_6218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6218_, 0, _res.v0);
}
return v_res_6218_;
}
}
lean_object* runtime_initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_TargetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_DSL_Targets(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_TargetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_DSL_Targets(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* initialize_Lake_Config_TargetConfig(uint8_t builtin);
lean_object* initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_DSL_Targets(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_TargetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_Targets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_DSL_Targets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_DSL_Targets(builtin);
}
#ifdef __cplusplus
}
#endif
