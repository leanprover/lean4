// Lean compiler output
// Module: Lake.DSL.Package
// Imports: public import Lake.DSL.Syntax import Lake.Config.Package import Lake.DSL.Extensions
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
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkOptionalNode(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lake_PackageConfig_instConfigInfo;
struct lean_results_1 l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_elabCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_withMacroExpansion___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_DSL_expandAttrs(lean_object*);
extern lean_object* l_Lake_DSL_packageDeclName;
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Syntax_mkNumLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_mkCApp(lean_object*, lean_object*);
struct lean_results_1 l_Lake_DSL_mkConfigDeclIdent(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lake_Name_quoteFrom(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lake_nameExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Macro_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_DSL_expandOptSimpleBinder(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_macroAttribute;
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__0 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__0_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__1 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__1_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__2 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__2_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3_value;
static lean_once_cell_t l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__5 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__5_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "def"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__6 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__6_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__7 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__7_value;
static const lean_array_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__8 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__8_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "optDeclSig"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__9 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__9_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__11 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__11_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__12 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__12_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "where"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__13 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__13_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "whereStructInst"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__17 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__17_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value_aux_2),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__17_value),LEAN_SCALAR_PTR_LITERAL(164, 171, 248, 18, 201, 160, 43, 108)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "DSL"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__21 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__21_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__21_value),LEAN_SCALAR_PTR_LITERAL(175, 253, 70, 178, 90, 186, 195, 40)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed configuration syntax"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__23 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__23_value;
static lean_once_cell_t l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "declValWhere"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__25 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__25_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__25_value),LEAN_SCALAR_PTR_LITERAL(151, 133, 86, 223, 245, 102, 246, 81)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValStruct"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__27 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__27_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__27_value),LEAN_SCALAR_PTR_LITERAL(133, 214, 189, 204, 150, 4, 239, 13)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "structVal"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__29 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__29_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__29_value),LEAN_SCALAR_PTR_LITERAL(111, 76, 221, 200, 37, 245, 130, 150)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__31 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__31_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value_aux_2),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__31_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32_value;
static const lean_string_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "whereDecls"};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__33 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__33_value;
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value_aux_2),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__33_value),LEAN_SCALAR_PTR_LITERAL(51, 156, 180, 247, 37, 30, 126, 62)}};
static const lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34 = (const lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34_value;
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__0_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__1_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__2_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "\"Use `__name__` instead.\""};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__3 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__3_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__4_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "since"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__5 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__5_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "\"2025-09-18\""};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__6 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__6_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__7 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__7_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "nameConst"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__8 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__8_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9_value_aux_1),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(97, 173, 245, 76, 54, 29, 98, 170)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "__name__"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__10 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__10_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "packageCommand"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__11 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__11_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12_value_aux_1),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__11_value),LEAN_SCALAR_PTR_LITERAL(125, 54, 253, 85, 92, 174, 10, 50)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ill-formed package declaration"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__13 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__13_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__15 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__15_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__16 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__16_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__17 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__17_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__18 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__18_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "abbrev"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__19 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__19_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "PackageDecl"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__20 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__20_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__21;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__20_value),LEAN_SCALAR_PTR_LITERAL(225, 4, 178, 81, 27, 213, 197, 136)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__22 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__22_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23_value_aux_0),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__20_value),LEAN_SCALAR_PTR_LITERAL(253, 117, 189, 141, 218, 132, 90, 198)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__24 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__24_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__23_value)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__25 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__25_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValSimple"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__26 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__26_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__27 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__27_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__28 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__28_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__29 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__29_value;
static const lean_array_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structInst"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__31 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__31_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__32 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__32_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "structInstField"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__33 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__33_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "structInstLVal"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__34 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__34_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "baseName"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__35 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__35_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__36;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__35_value),LEAN_SCALAR_PTR_LITERAL(110, 15, 203, 48, 91, 80, 65, 181)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__37 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__37_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structInstFieldDef"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__38 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__38_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__39 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__39_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__40 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__40_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "origName"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__41 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__41_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__42;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__41_value),LEAN_SCALAR_PTR_LITERAL(60, 90, 152, 77, 27, 27, 68, 80)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__43 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__43_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "keyName"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__44 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__44_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__45;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__44_value),LEAN_SCALAR_PTR_LITERAL(25, 96, 4, 27, 96, 164, 24, 20)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__46 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__46_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__47 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__47_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__48;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__47_value),LEAN_SCALAR_PTR_LITERAL(207, 146, 87, 28, 198, 178, 209, 199)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__49 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__49_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "optEllipsis"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__50 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__50_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__51 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__51_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "attrInstance"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__52 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__52_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__53 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__53_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__54 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__54_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__55 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__55_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 9, .m_data = "«package»"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__56 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__56_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__57_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__57;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "package"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__58 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__58_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__58_value),LEAN_SCALAR_PTR_LITERAL(79, 155, 211, 46, 225, 213, 150, 92)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__59 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__59_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Name"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__60 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__60_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__61 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__61_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62_value_aux_0),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__60_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62_value_aux_1),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__61_value),LEAN_SCALAR_PTR_LITERAL(35, 98, 18, 79, 25, 208, 83, 100)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PackageConfig"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__63 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__63_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__64_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__64_value_aux_0),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__63_value),LEAN_SCALAR_PTR_LITERAL(14, 50, 33, 106, 4, 142, 225, 217)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__64 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__64_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "pkgConfig"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__65 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__65_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__66_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__66;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__65_value),LEAN_SCALAR_PTR_LITERAL(84, 166, 20, 31, 6, 123, 63, 83)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__67 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__67_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__1_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__1_value),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 152, 205, 91, 21, 95, 180)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__2 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__2_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__2_value),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(20, 230, 244, 102, 183, 225, 161, 156)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__3 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__3_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Package"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__4 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__3_value),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 143, 146, 89, 89, 182, 160, 217)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__5 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__5_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(34, 23, 98, 66, 226, 155, 63, 223)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__6 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__6_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__6_value),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(178, 95, 147, 209, 102, 192, 116, 165)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__7 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__7_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__7_value),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(49, 159, 150, 51, 73, 206, 68, 246)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__8 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__8_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "elabPackageCommand"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__9 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__9_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(91, 182, 15, 92, 163, 165, 162, 240)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__10 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___boxed(lean_object*);
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "postUpdateDecl"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__0 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1_value_aux_1),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 217, 106, 51, 176, 161, 152, 100)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "ill-formed post_update declaration"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "postUpdateHook"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__3 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__3_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__4;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(245, 119, 73, 252, 84, 37, 44, 204)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__5 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__5_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "PostUpdateHookDecl"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__6 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__6_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__7;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__6_value),LEAN_SCALAR_PTR_LITERAL(9, 155, 11, 76, 182, 116, 206, 79)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__8 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__8_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9_value_aux_0),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__6_value),LEAN_SCALAR_PTR_LITERAL(197, 83, 199, 129, 62, 183, 64, 19)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__10 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__10_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__9_value)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__11 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__11_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pkg"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__12 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__12_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__13;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__12_value),LEAN_SCALAR_PTR_LITERAL(72, 34, 106, 28, 91, 254, 136, 225)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__14 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__14_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "fn"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__15 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__15_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__16;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__15_value),LEAN_SCALAR_PTR_LITERAL(187, 167, 219, 45, 179, 169, 243, 14)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__17 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__17_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__18 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__18_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__19 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__19_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__20 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__20_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 13, .m_data = "«post_update»"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__21 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__21_value;
static lean_once_cell_t l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__22;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "post_update"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__23 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__23_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__23_value),LEAN_SCALAR_PTR_LITERAL(27, 22, 136, 29, 51, 248, 173, 13)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__24 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__24_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "declValDo"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__25 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__25_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26_value_aux_1),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__25_value),LEAN_SCALAR_PTR_LITERAL(253, 210, 120, 194, 116, 135, 247, 152)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value_aux_2),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__26_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 47, 248, 145, 185, 135, 188)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value_aux_1),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__27_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value_aux_2),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__28_value),LEAN_SCALAR_PTR_LITERAL(245, 187, 99, 45, 217, 244, 244, 120)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28_value;
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__29 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__29_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value_aux_0),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value_aux_1),((lean_object*)&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value_aux_2),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__29_value),LEAN_SCALAR_PTR_LITERAL(181, 206, 135, 90, 45, 65, 187, 80)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30_value;
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expandPostUpdateDecl"};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__8_value),((lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 35, 84, 82, 64, 76, 215, 87)}};
static const lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(lean_object* v___y_1_){
_start:
{
lean_object* v___x_3_; lean_object* v_env_4_; lean_object* v___x_5_; lean_object* v_mainModule_6_; uint8_t v_tag_7_; 
v___x_3_ = lean_st_ref_get(v___y_1_);
v_env_4_ = lean_ctor_get(v___x_3_, 0);
lean_inc_ref(v_env_4_);
lean_dec(v___x_3_);
v___x_5_ = l_Lean_Environment_header(v_env_4_);
lean_dec_ref(v_env_4_);
v_mainModule_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_mainModule_6_);
lean_dec_ref(v___x_5_);
v_tag_7_ = 0;
struct lean_results_1 _res = {v_mainModule_6_, v_tag_7_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg___boxed(lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v_res_10_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_8_);
v_res_10_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_10_, 0, _res.v0);
}
lean_dec(v___y_8_);
return v_res_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2(lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
return l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_12_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___boxed(lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2(v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(lean_object* v___y_20_, lean_object* v___y_21_){
_start:
{
lean_object* v___y_23_; uint8_t v___y_24_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_20_);
v___y_23_ = _res.v0;
v___y_24_ = _res.v1;
}
if (v___y_24_ == 0)
{
uint8_t v___x_25_; lean_object* v___x_26_; uint8_t v_tag_27_; 
v___x_25_ = 0;
v___x_26_ = l_Lean_SourceInfo_fromRef(v___y_23_, v___x_25_);
lean_dec(v___y_23_);
v_tag_27_ = 0;
struct lean_results_1 _res = {v___x_26_, v_tag_27_};
return _res;
}
else
{
uint8_t v_tag_28_; 
v_tag_28_ = 1;
struct lean_results_1 _res = {v___y_23_, v_tag_28_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0___boxed(lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(v___y_29_, v___y_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
return v_res_32_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_33_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_35_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_35_, 0, v___x_34_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_36_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1);
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
lean_ctor_set(v___x_38_, 2, v___x_37_);
lean_ctor_set(v___x_38_, 3, v___x_37_);
lean_ctor_set(v___x_38_, 4, v___x_36_);
lean_ctor_set(v___x_38_, 5, v___x_36_);
lean_ctor_set(v___x_38_, 6, v___x_36_);
lean_ctor_set(v___x_38_, 7, v___x_36_);
lean_ctor_set(v___x_38_, 8, v___x_36_);
lean_ctor_set(v___x_38_, 9, v___x_36_);
lean_ctor_set(v___x_38_, 10, v___x_36_);
return v___x_38_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_39_ = lean_unsigned_to_nat(32u);
v___x_40_ = lean_mk_empty_array_with_capacity(v___x_39_);
v___x_41_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_41_, 0, v___x_40_);
return v___x_41_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__4(void){
_start:
{
size_t v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_42_ = ((size_t)5ULL);
v___x_43_ = lean_unsigned_to_nat(0u);
v___x_44_ = lean_unsigned_to_nat(32u);
v___x_45_ = lean_mk_empty_array_with_capacity(v___x_44_);
v___x_46_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__3);
v___x_47_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_47_, 0, v___x_46_);
lean_ctor_set(v___x_47_, 1, v___x_45_);
lean_ctor_set(v___x_47_, 2, v___x_43_);
lean_ctor_set(v___x_47_, 3, v___x_43_);
lean_ctor_set_usize(v___x_47_, 4, v___x_42_);
return v___x_47_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_48_ = lean_box(1);
v___x_49_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__4);
v___x_50_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__1);
v___x_51_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_51_, 0, v___x_50_);
lean_ctor_set(v___x_51_, 1, v___x_49_);
lean_ctor_set(v___x_51_, 2, v___x_48_);
return v___x_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg(lean_object* v_msgData_52_, lean_object* v___y_53_){
_start:
{
lean_object* v___x_55_; lean_object* v_env_56_; uint8_t v___x_57_; lean_object* v_env_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v_scopes_61_; lean_object* v___x_62_; lean_object* v_opts_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v_tag_68_; 
v___x_55_ = lean_st_ref_get(v___y_53_);
v_env_56_ = lean_ctor_get(v___x_55_, 0);
lean_inc_ref(v_env_56_);
lean_dec(v___x_55_);
v___x_57_ = 0;
v_env_58_ = l_Lean_Environment_setRecordingDeps(v_env_56_, v___x_57_);
v___x_59_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_60_ = lean_st_ref_get(v___y_53_);
v_scopes_61_ = lean_ctor_get(v___x_60_, 2);
lean_inc(v_scopes_61_);
lean_dec(v___x_60_);
v___x_62_ = l_List_head_x21___redArg(v___x_59_, v_scopes_61_);
lean_dec(v_scopes_61_);
v_opts_63_ = lean_ctor_get(v___x_62_, 1);
lean_inc_ref(v_opts_63_);
lean_dec(v___x_62_);
v___x_64_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__2);
v___x_65_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___closed__5);
v___x_66_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_66_, 0, v_env_58_);
lean_ctor_set(v___x_66_, 1, v___x_64_);
lean_ctor_set(v___x_66_, 2, v___x_65_);
lean_ctor_set(v___x_66_, 3, v_opts_63_);
v___x_67_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v_msgData_52_);
v_tag_68_ = 0;
struct lean_results_1 _res = {v___x_67_, v_tag_68_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msgData_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg(v_msgData_69_, v___y_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v___y_70_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6(lean_object* v_x_80_, lean_object* v_x_81_){
_start:
{
if (!lean_is_scalar(v_x_81_))
{
lean_object* v_head_82_; lean_object* v_tail_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_105_; 
v_head_82_ = lean_ctor_get(v_x_81_, 0);
v_tail_83_ = lean_ctor_get(v_x_81_, 1);
v_isSharedCheck_105_ = !lean_is_exclusive(v_x_81_);
if (v_isSharedCheck_105_ == 0)
{
v___x_85_ = v_x_81_;
v_isShared_86_ = v_isSharedCheck_105_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_tail_83_);
lean_inc(v_head_82_);
lean_dec(v_x_81_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_105_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v_before_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_103_; 
v_before_87_ = lean_ctor_get(v_head_82_, 0);
v_isSharedCheck_103_ = !lean_is_exclusive(v_head_82_);
if (v_isSharedCheck_103_ == 0)
{
lean_object* v_unused_104_; 
v_unused_104_ = lean_ctor_get(v_head_82_, 1);
lean_dec(v_unused_104_);
v___x_89_ = v_head_82_;
v_isShared_90_ = v_isSharedCheck_103_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_before_87_);
lean_dec(v_head_82_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_103_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_91_; lean_object* v___x_93_; 
v___x_91_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__0));
if (v_isShared_90_ == 0)
{
lean_ctor_set_tag(v___x_89_, 8);
lean_ctor_set(v___x_89_, 1, v___x_91_);
lean_ctor_set(v___x_89_, 0, v_x_80_);
v___x_93_ = v___x_89_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_x_80_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v___x_91_);
v___x_93_ = v_reuseFailAlloc_102_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_94_; lean_object* v___x_96_; 
v___x_94_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__3));
if (v_isShared_86_ == 0)
{
lean_ctor_set_tag(v___x_85_, 8);
lean_ctor_set(v___x_85_, 1, v___x_94_);
lean_ctor_set(v___x_85_, 0, v___x_93_);
v___x_96_ = v___x_85_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v___x_94_);
v___x_96_ = v_reuseFailAlloc_101_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = l_Lean_MessageData_ofSyntax(v_before_87_);
v___x_98_ = l_Lean_indentD(v___x_97_);
v___x_99_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_96_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v_x_80_ = v___x_99_;
v_x_81_ = v_tail_83_;
goto _start;
}
}
}
}
}
else
{
return v_x_80_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__5(lean_object* v_opts_106_, lean_object* v_opt_107_){
_start:
{
lean_object* v_name_108_; lean_object* v_defValue_109_; lean_object* v_map_110_; lean_object* v___x_111_; 
v_name_108_ = lean_ctor_get(v_opt_107_, 0);
v_defValue_109_ = lean_ctor_get(v_opt_107_, 1);
v_map_110_ = lean_ctor_get(v_opts_106_, 0);
v___x_111_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_110_, v_name_108_);
if (!lean_is_scalar(v___x_111_))
{
lean_object* v_val_113_; 
v_val_113_ = lean_ctor_get(v___x_111_, 0);
lean_inc(v_val_113_);
lean_dec_ref_known(v___x_111_, 1);
if (lean_obj_tag(v_val_113_) == 1)
{
uint8_t v_v_114_; 
v_v_114_ = lean_ctor_get_uint8(v_val_113_, 0);
lean_dec_ref_known(v_val_113_, 0);
return v_v_114_;
}
else
{
uint8_t v___x_115_; 
lean_dec(v_val_113_);
v___x_115_ = lean_unbox(v_defValue_109_);
return v___x_115_;
}
}
else
{
uint8_t v___x_112_; 
v___x_112_ = lean_unbox(v_defValue_109_);
return v___x_112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__5___boxed(lean_object* v_opts_116_, lean_object* v_opt_117_){
_start:
{
uint8_t v_res_118_; lean_object* v_r_119_; 
v_res_118_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__5(v_opts_116_, v_opt_117_);
lean_dec_ref(v_opt_117_);
lean_dec_ref(v_opts_116_);
v_r_119_ = lean_box(v_res_118_);
return v_r_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg(lean_object* v_msgData_125_, lean_object* v_macroStack_126_, lean_object* v___y_127_){
_start:
{
lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v_scopes_131_; lean_object* v___x_132_; lean_object* v_opts_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_129_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_130_ = lean_st_ref_get(v___y_127_);
v_scopes_131_ = lean_ctor_get(v___x_130_, 2);
lean_inc(v_scopes_131_);
lean_dec(v___x_130_);
v___x_132_ = l_List_head_x21___redArg(v___x_129_, v_scopes_131_);
lean_dec(v_scopes_131_);
v_opts_133_ = lean_ctor_get(v___x_132_, 1);
lean_inc_ref(v_opts_133_);
lean_dec(v___x_132_);
v___x_134_ = l_Lean_Elab_pp_macroStack;
v___x_135_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__5(v_opts_133_, v___x_134_);
lean_dec_ref(v_opts_133_);
if (v___x_135_ == 0)
{
uint8_t v_tag_136_; 
lean_dec(v_macroStack_126_);
v_tag_136_ = 0;
struct lean_results_1 _res = {v_msgData_125_, v_tag_136_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_126_))
{
lean_object* v_head_138_; lean_object* v_after_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_154_; 
v_head_138_ = lean_ctor_get(v_macroStack_126_, 0);
lean_inc(v_head_138_);
v_after_139_ = lean_ctor_get(v_head_138_, 1);
v_isSharedCheck_154_ = !lean_is_exclusive(v_head_138_);
if (v_isSharedCheck_154_ == 0)
{
lean_object* v_unused_155_; 
v_unused_155_ = lean_ctor_get(v_head_138_, 0);
lean_dec(v_unused_155_);
v___x_141_ = v_head_138_;
v_isShared_142_ = v_isSharedCheck_154_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_after_139_);
lean_dec(v_head_138_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_154_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_143_; lean_object* v___x_145_; 
v___x_143_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6___closed__0));
if (v_isShared_142_ == 0)
{
lean_ctor_set_tag(v___x_141_, 8);
lean_ctor_set(v___x_141_, 1, v___x_143_);
lean_ctor_set(v___x_141_, 0, v_msgData_125_);
v___x_145_ = v___x_141_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v_msgData_125_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v___x_143_);
v___x_145_ = v_reuseFailAlloc_153_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v_msgData_150_; lean_object* v___x_151_; uint8_t v_tag_152_; 
v___x_146_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___closed__2));
v___x_147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_145_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = l_Lean_MessageData_ofSyntax(v_after_139_);
v___x_149_ = l_Lean_indentD(v___x_148_);
v_msgData_150_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_150_, 0, v___x_147_);
lean_ctor_set(v_msgData_150_, 1, v___x_149_);
v___x_151_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3_spec__6(v_msgData_150_, v_macroStack_126_);
v_tag_152_ = 0;
struct lean_results_1 _res = {v___x_151_, v_tag_152_};
return _res;
}
}
}
else
{
uint8_t v_tag_137_; 
v_tag_137_ = 0;
struct lean_results_1 _res = {v_msgData_125_, v_tag_137_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_msgData_156_, lean_object* v_macroStack_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg(v_msgData_156_, v_macroStack_157_, v___y_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_158_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg(lean_object* v_msg_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
lean_object* v___y_165_; uint8_t v___y_166_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_162_);
v___y_165_ = _res.v0;
v___y_166_ = _res.v1;
}
if (v___y_166_ == 0)
{
lean_object* v_macroStack_167_; lean_object* v___x_168_; lean_object* v___y_169_; uint8_t v___y_170_; lean_object* v___y_171_; uint8_t v___y_172_; lean_object* v___x_173_; uint8_t v_tag_174_; 
v_macroStack_167_ = lean_ctor_get(v___y_162_, 4);
v___x_168_ = l_Lean_Elab_getBetterRef(v___y_165_, v_macroStack_167_);
lean_dec(v___y_165_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg(v_msg_161_, v___y_163_);
v___y_169_ = _res.v0;
v___y_170_ = _res.v1;
}
lean_inc(v_macroStack_167_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg(v___y_169_, v_macroStack_167_, v___y_163_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_168_);
lean_ctor_set(v___x_173_, 1, v___y_171_);
v_tag_174_ = 1;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
else
{
uint8_t v_tag_175_; 
lean_dec_ref(v_msg_161_);
v_tag_175_ = 1;
struct lean_results_1 _res = {v___y_165_, v_tag_175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg___boxed(lean_object* v_msg_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg(v_msg_176_, v___y_177_, v___y_178_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(lean_object* v_ref_181_, lean_object* v_msg_182_, lean_object* v___y_183_, lean_object* v___y_184_){
_start:
{
lean_object* v___y_186_; uint8_t v___y_187_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_183_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
if (v___y_187_ == 0)
{
lean_object* v_fileName_188_; lean_object* v_fileMap_189_; lean_object* v_currRecDepth_190_; lean_object* v_cmdPos_191_; lean_object* v_macroStack_192_; lean_object* v_quotContext_x3f_193_; lean_object* v_currMacroScope_194_; lean_object* v_snap_x3f_195_; lean_object* v_cancelTk_x3f_196_; uint8_t v_suppressElabErrors_197_; uint8_t v_checkDeprecated_198_; lean_object* v_ref_199_; lean_object* v___x_200_; lean_object* v___y_201_; uint8_t v___y_202_; 
v_fileName_188_ = lean_ctor_get(v___y_183_, 0);
v_fileMap_189_ = lean_ctor_get(v___y_183_, 1);
v_currRecDepth_190_ = lean_ctor_get(v___y_183_, 2);
v_cmdPos_191_ = lean_ctor_get(v___y_183_, 3);
v_macroStack_192_ = lean_ctor_get(v___y_183_, 4);
v_quotContext_x3f_193_ = lean_ctor_get(v___y_183_, 5);
v_currMacroScope_194_ = lean_ctor_get(v___y_183_, 6);
v_snap_x3f_195_ = lean_ctor_get(v___y_183_, 8);
v_cancelTk_x3f_196_ = lean_ctor_get(v___y_183_, 9);
v_suppressElabErrors_197_ = lean_ctor_get_uint8(v___y_183_, sizeof(void*)*10);
v_checkDeprecated_198_ = lean_ctor_get_uint8(v___y_183_, sizeof(void*)*10 + 1);
v_ref_199_ = l_Lean_replaceRef(v_ref_181_, v___y_186_);
lean_dec(v___y_186_);
lean_inc(v_cancelTk_x3f_196_);
lean_inc(v_snap_x3f_195_);
lean_inc(v_currMacroScope_194_);
lean_inc(v_quotContext_x3f_193_);
lean_inc(v_macroStack_192_);
lean_inc(v_cmdPos_191_);
lean_inc(v_currRecDepth_190_);
lean_inc_ref(v_fileMap_189_);
lean_inc_ref(v_fileName_188_);
v___x_200_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_200_, 0, v_fileName_188_);
lean_ctor_set(v___x_200_, 1, v_fileMap_189_);
lean_ctor_set(v___x_200_, 2, v_currRecDepth_190_);
lean_ctor_set(v___x_200_, 3, v_cmdPos_191_);
lean_ctor_set(v___x_200_, 4, v_macroStack_192_);
lean_ctor_set(v___x_200_, 5, v_quotContext_x3f_193_);
lean_ctor_set(v___x_200_, 6, v_currMacroScope_194_);
lean_ctor_set(v___x_200_, 7, v_ref_199_);
lean_ctor_set(v___x_200_, 8, v_snap_x3f_195_);
lean_ctor_set(v___x_200_, 9, v_cancelTk_x3f_196_);
lean_ctor_set_uint8(v___x_200_, sizeof(void*)*10, v_suppressElabErrors_197_);
lean_ctor_set_uint8(v___x_200_, sizeof(void*)*10 + 1, v_checkDeprecated_198_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg(v_msg_182_, v___x_200_, v___y_184_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
lean_dec_ref_known(v___x_200_, 10);
struct lean_results_1 _res = {v___y_201_, v___y_202_};
return _res;
}
else
{
uint8_t v_tag_203_; 
lean_dec_ref(v_msg_182_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___y_186_, v_tag_203_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg___boxed(lean_object* v_ref_204_, lean_object* v_msg_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_res_209_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_ref_204_, v_msg_205_, v___y_206_, v___y_207_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v_ref_204_);
return v_res_209_;
}
}
static lean_object* _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4(void){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l_Array_mkArray0___redArg();
return v___x_215_;
}
}
static lean_object* _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__23));
v___x_244_ = l_Lean_stringToMessageData(v___x_243_);
return v___x_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1(lean_object* v_tyName_272_, lean_object* v_id_273_, lean_object* v_ty_274_, lean_object* v_config_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___y_282_; lean_object* v___y_283_; lean_object* v___y_284_; lean_object* v___y_285_; lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___y_326_; lean_object* v___y_327_; lean_object* v___y_328_; lean_object* v___y_329_; lean_object* v___x_349_; lean_object* v_whereInfo_351_; lean_object* v_fs_352_; lean_object* v_wds_x3f_353_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___x_374_; uint8_t v___x_375_; 
v___x_349_ = l_Lake_PackageConfig_instConfigInfo;
v___x_374_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__22));
lean_inc(v_config_275_);
v___x_375_ = l_Lean_Syntax_isOfKind(v_config_275_, v___x_374_);
if (v___x_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___y_377_; uint8_t v___y_378_; 
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_376_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_376_, v_a_276_, v_a_277_);
v___y_377_ = _res.v0;
v___y_378_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_377_, v___y_378_};
return _res;
}
else
{
lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_379_ = lean_unsigned_to_nat(0u);
v___x_380_ = l_Lean_Syntax_getArg(v_config_275_, v___x_379_);
lean_inc(v___x_380_);
v___x_381_ = l_Lean_Syntax_matchesNull(v___x_380_, v___x_379_);
if (v___x_381_ == 0)
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_380_);
v___x_383_ = l_Lean_Syntax_matchesNull(v___x_380_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___y_385_; uint8_t v___y_386_; 
lean_dec(v___x_380_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_384_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_384_, v_a_276_, v_a_277_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_385_, v___y_386_};
return _res;
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_387_ = l_Lean_Syntax_getArg(v___x_380_, v___x_379_);
lean_dec(v___x_380_);
v___x_388_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__26));
lean_inc(v___x_387_);
v___x_389_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_390_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__28));
lean_inc(v___x_387_);
v___x_391_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
lean_dec(v___x_387_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_392_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_392_, v_a_276_, v_a_277_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_393_, v___y_394_};
return _res;
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_395_ = l_Lean_Syntax_getArg(v___x_387_, v___x_379_);
v___x_396_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__30));
lean_inc(v___x_395_);
v___x_397_ = l_Lean_Syntax_isOfKind(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___y_399_; uint8_t v___y_400_; 
lean_dec(v___x_395_);
lean_dec(v___x_387_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_398_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_398_, v_a_276_, v_a_277_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_399_, v___y_400_};
return _res;
}
else
{
lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; 
v___x_401_ = l_Lean_Syntax_getArg(v___x_395_, v___x_382_);
v___x_402_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32));
lean_inc(v___x_401_);
v___x_403_ = l_Lean_Syntax_isOfKind(v___x_401_, v___x_402_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; lean_object* v___y_405_; uint8_t v___y_406_; 
lean_dec(v___x_401_);
lean_dec(v___x_395_);
lean_dec(v___x_387_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_404_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_404_, v_a_276_, v_a_277_);
v___y_405_ = _res.v0;
v___y_406_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_405_, v___y_406_};
return _res;
}
else
{
lean_object* v_tk_407_; lean_object* v___x_408_; lean_object* v_wds_x3f_410_; lean_object* v___y_411_; lean_object* v___y_412_; lean_object* v___x_416_; uint8_t v___x_417_; 
v_tk_407_ = l_Lean_Syntax_getArg(v___x_395_, v___x_379_);
lean_dec(v___x_395_);
v___x_408_ = l_Lean_Syntax_getArg(v___x_401_, v___x_379_);
lean_dec(v___x_401_);
v___x_416_ = l_Lean_Syntax_getArg(v___x_387_, v___x_382_);
lean_dec(v___x_387_);
v___x_417_ = l_Lean_Syntax_isNone(v___x_416_);
if (v___x_417_ == 0)
{
uint8_t v___x_418_; 
lean_inc(v___x_416_);
v___x_418_ = l_Lean_Syntax_matchesNull(v___x_416_, v___x_382_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___y_420_; uint8_t v___y_421_; 
lean_dec(v___x_416_);
lean_dec(v___x_408_);
lean_dec(v_tk_407_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_419_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_419_, v_a_276_, v_a_277_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_420_, v___y_421_};
return _res;
}
else
{
lean_object* v_wds_x3f_422_; lean_object* v___x_423_; uint8_t v___x_424_; 
v_wds_x3f_422_ = l_Lean_Syntax_getArg(v___x_416_, v___x_379_);
lean_dec(v___x_416_);
v___x_423_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34));
lean_inc(v_wds_x3f_422_);
v___x_424_ = l_Lean_Syntax_isOfKind(v_wds_x3f_422_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___y_426_; uint8_t v___y_427_; 
lean_dec(v_wds_x3f_422_);
lean_dec(v___x_408_);
lean_dec(v_tk_407_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_425_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_425_, v_a_276_, v_a_277_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_426_, v___y_427_};
return _res;
}
else
{
lean_object* v___x_428_; 
lean_dec(v_config_275_);
v___x_428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_428_, 0, v_wds_x3f_422_);
v_wds_x3f_410_ = v___x_428_;
v___y_411_ = v_a_276_;
v___y_412_ = v_a_277_;
goto v___jp_409_;
}
}
}
else
{
lean_object* v___x_429_; 
lean_dec(v___x_416_);
lean_dec(v_config_275_);
v___x_429_ = lean_box(0);
v_wds_x3f_410_ = v___x_429_;
v___y_411_ = v_a_276_;
v___y_412_ = v_a_277_;
goto v___jp_409_;
}
v___jp_409_:
{
lean_object* v_fs_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v_fs_413_ = l_Lean_Syntax_getArgs(v___x_408_);
lean_dec(v___x_408_);
v___x_414_ = l_Lean_Syntax_getHeadInfo(v_tk_407_);
lean_dec(v_tk_407_);
v___x_415_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_413_);
lean_dec_ref(v_fs_413_);
v_whereInfo_351_ = v___x_414_;
v_fs_352_ = v___x_415_;
v_wds_x3f_353_ = v_wds_x3f_410_;
v___y_354_ = v___y_411_;
v___y_355_ = v___y_412_;
goto v___jp_350_;
}
}
}
}
}
else
{
lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; 
v___x_430_ = l_Lean_Syntax_getArg(v___x_387_, v___x_382_);
v___x_431_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__32));
lean_inc(v___x_430_);
v___x_432_ = l_Lean_Syntax_isOfKind(v___x_430_, v___x_431_);
if (v___x_432_ == 0)
{
lean_object* v___x_433_; lean_object* v___y_434_; uint8_t v___y_435_; 
lean_dec(v___x_430_);
lean_dec(v___x_387_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_433_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_433_, v_a_276_, v_a_277_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_434_, v___y_435_};
return _res;
}
else
{
lean_object* v_tk_436_; lean_object* v___x_437_; lean_object* v_wds_x3f_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v_tk_436_ = l_Lean_Syntax_getArg(v___x_387_, v___x_379_);
v___x_437_ = l_Lean_Syntax_getArg(v___x_430_, v___x_379_);
lean_dec(v___x_430_);
v___x_445_ = lean_unsigned_to_nat(2u);
v___x_446_ = l_Lean_Syntax_getArg(v___x_387_, v___x_445_);
lean_dec(v___x_387_);
v___x_447_ = l_Lean_Syntax_isNone(v___x_446_);
if (v___x_447_ == 0)
{
uint8_t v___x_448_; 
lean_inc(v___x_446_);
v___x_448_ = l_Lean_Syntax_matchesNull(v___x_446_, v___x_382_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
lean_dec(v___x_446_);
lean_dec(v___x_437_);
lean_dec(v_tk_436_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_449_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_449_, v_a_276_, v_a_277_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_450_, v___y_451_};
return _res;
}
else
{
lean_object* v_wds_x3f_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_wds_x3f_452_ = l_Lean_Syntax_getArg(v___x_446_, v___x_379_);
lean_dec(v___x_446_);
v___x_453_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34));
lean_inc(v_wds_x3f_452_);
v___x_454_ = l_Lean_Syntax_isOfKind(v_wds_x3f_452_, v___x_453_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
lean_dec(v_wds_x3f_452_);
lean_dec(v___x_437_);
lean_dec(v_tk_436_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
lean_dec(v_tyName_272_);
v___x_455_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__24);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_config_275_, v___x_455_, v_a_276_, v_a_277_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
lean_dec(v_config_275_);
struct lean_results_1 _res = {v___y_456_, v___y_457_};
return _res;
}
else
{
lean_object* v___x_458_; 
lean_dec(v_config_275_);
v___x_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_458_, 0, v_wds_x3f_452_);
v_wds_x3f_439_ = v___x_458_;
v___y_440_ = v_a_276_;
v___y_441_ = v_a_277_;
goto v___jp_438_;
}
}
}
else
{
lean_object* v___x_459_; 
lean_dec(v___x_446_);
lean_dec(v_config_275_);
v___x_459_ = lean_box(0);
v_wds_x3f_439_ = v___x_459_;
v___y_440_ = v_a_276_;
v___y_441_ = v_a_277_;
goto v___jp_438_;
}
v___jp_438_:
{
lean_object* v_fs_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v_fs_442_ = l_Lean_Syntax_getArgs(v___x_437_);
lean_dec(v___x_437_);
v___x_443_ = l_Lean_Syntax_getHeadInfo(v_tk_436_);
lean_dec(v_tk_436_);
v___x_444_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fs_442_);
lean_dec_ref(v_fs_442_);
v_whereInfo_351_ = v___x_443_;
v_fs_352_ = v___x_444_;
v_wds_x3f_353_ = v_wds_x3f_439_;
v___y_354_ = v___y_440_;
v___y_355_ = v___y_441_;
goto v___jp_350_;
}
}
}
}
}
else
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
lean_dec(v___x_380_);
lean_dec(v_config_275_);
v___x_460_ = lean_box(2);
v___x_461_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__8));
v___x_462_ = lean_box(0);
v_whereInfo_351_ = v___x_460_;
v_fs_352_ = v___x_461_;
v_wds_x3f_353_ = v___x_462_;
v___y_354_ = v_a_276_;
v___y_355_ = v_a_277_;
goto v___jp_350_;
}
}
v___jp_279_:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v_tag_319_; 
v___x_286_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__0));
lean_inc_ref_n(v___y_282_, 5);
lean_inc_ref_n(v___y_285_, 6);
lean_inc_ref_n(v___y_283_, 6);
v___x_287_ = l_Lean_Name_mkStr4(v___y_283_, v___y_285_, v___y_282_, v___x_286_);
v___x_288_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__1));
v___x_289_ = l_Lean_Name_mkStr4(v___y_283_, v___y_285_, v___y_282_, v___x_288_);
v___x_290_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3));
v___x_291_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4);
lean_inc_n(v___y_281_, 8);
v___x_292_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_292_, 0, v___y_281_);
lean_ctor_set(v___x_292_, 1, v___x_290_);
lean_ctor_set(v___x_292_, 2, v___x_291_);
lean_inc_ref_n(v___x_292_, 8);
v___x_293_ = l_Lean_Syntax_node7(v___y_281_, v___x_289_, v___x_292_, v___x_292_, v___x_292_, v___x_292_, v___x_292_, v___x_292_, v___x_292_);
v___x_294_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__5));
v___x_295_ = l_Lean_Name_mkStr4(v___y_283_, v___y_285_, v___y_282_, v___x_294_);
v___x_296_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__6));
v___x_297_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_297_, 0, v___y_281_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__7));
v___x_299_ = l_Lean_Name_mkStr4(v___y_283_, v___y_285_, v___y_282_, v___x_298_);
v___x_300_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__8));
lean_inc_n(v___y_280_, 2);
v___x_301_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_301_, 0, v___y_280_);
lean_ctor_set(v___x_301_, 1, v___x_290_);
lean_ctor_set(v___x_301_, 2, v___x_300_);
v___x_302_ = lean_unsigned_to_nat(2u);
v___x_303_ = lean_mk_empty_array_with_capacity(v___x_302_);
v___x_304_ = lean_array_push(v___x_303_, v_id_273_);
v___x_305_ = lean_array_push(v___x_304_, v___x_301_);
v___x_306_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_306_, 0, v___y_280_);
lean_ctor_set(v___x_306_, 1, v___x_299_);
lean_ctor_set(v___x_306_, 2, v___x_305_);
v___x_307_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__9));
v___x_308_ = l_Lean_Name_mkStr4(v___y_283_, v___y_285_, v___y_282_, v___x_307_);
v___x_309_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10));
v___x_310_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__11));
v___x_311_ = l_Lean_Name_mkStr4(v___y_283_, v___y_285_, v___x_309_, v___x_310_);
v___x_312_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__12));
v___x_313_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_313_, 0, v___y_281_);
lean_ctor_set(v___x_313_, 1, v___x_312_);
v___x_314_ = l_Lean_Syntax_node2(v___y_281_, v___x_311_, v___x_313_, v_ty_274_);
v___x_315_ = l_Lean_Syntax_node1(v___y_281_, v___x_290_, v___x_314_);
v___x_316_ = l_Lean_Syntax_node2(v___y_281_, v___x_308_, v___x_292_, v___x_315_);
v___x_317_ = l_Lean_Syntax_node5(v___y_281_, v___x_295_, v___x_297_, v___x_306_, v___x_316_, v___y_284_, v___x_292_);
v___x_318_ = l_Lean_Syntax_node2(v___y_281_, v___x_287_, v___x_293_, v___x_317_);
v_tag_319_ = 0;
struct lean_results_1 _res = {v___x_318_, v_tag_319_};
return _res;
}
v___jp_320_:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___y_338_; uint8_t v___y_339_; 
v___x_330_ = l_Lean_mkOptionalNode(v___y_329_);
v___x_331_ = lean_unsigned_to_nat(3u);
v___x_332_ = lean_mk_empty_array_with_capacity(v___x_331_);
v___x_333_ = lean_array_push(v___x_332_, v___y_325_);
v___x_334_ = lean_array_push(v___x_333_, v___y_322_);
v___x_335_ = lean_array_push(v___x_334_, v___x_330_);
v___x_336_ = lean_box(2);
lean_inc(v___y_328_);
v___x_337_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
lean_ctor_set(v___x_337_, 1, v___y_328_);
lean_ctor_set(v___x_337_, 2, v___x_335_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_323_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
uint8_t v___x_340_; lean_object* v___x_341_; lean_object* v___y_342_; uint8_t v___y_343_; 
v___x_340_ = 0;
v___x_341_ = l_Lean_SourceInfo_fromRef(v___y_338_, v___x_340_);
lean_dec(v___y_338_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_323_);
v___y_342_ = _res.v0;
v___y_343_ = _res.v1;
}
if (v___y_343_ == 0)
{
lean_object* v_quotContext_x3f_344_; 
lean_dec(v___y_342_);
v_quotContext_x3f_344_ = lean_ctor_get(v___y_323_, 5);
if (!lean_is_scalar(v_quotContext_x3f_344_))
{
v___y_280_ = v___x_336_;
v___y_281_ = v___x_341_;
v___y_282_ = v___y_324_;
v___y_283_ = v___y_326_;
v___y_284_ = v___x_337_;
v___y_285_ = v___y_327_;
goto v___jp_279_;
}
else
{
lean_object* v___y_345_; uint8_t v___y_346_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_321_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
lean_dec(v___y_345_);
v___y_280_ = v___x_336_;
v___y_281_ = v___x_341_;
v___y_282_ = v___y_324_;
v___y_283_ = v___y_326_;
v___y_284_ = v___x_337_;
v___y_285_ = v___y_327_;
goto v___jp_279_;
}
}
else
{
uint8_t v_tag_347_; 
lean_dec(v___x_341_);
lean_dec_ref_known(v___x_337_, 3);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
v_tag_347_ = 1;
struct lean_results_1 _res = {v___y_342_, v_tag_347_};
return _res;
}
}
else
{
uint8_t v_tag_348_; 
lean_dec_ref_known(v___x_337_, 3);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
v_tag_348_ = 1;
struct lean_results_1 _res = {v___y_338_, v_tag_348_};
return _res;
}
}
v___jp_350_:
{
lean_object* v_fieldMap_356_; lean_object* v___x_357_; lean_object* v_whereTk_358_; lean_object* v___y_359_; uint8_t v___y_360_; 
v_fieldMap_356_ = lean_ctor_get(v___x_349_, 1);
v___x_357_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__13));
v_whereTk_358_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_whereTk_358_, 0, v_whereInfo_351_);
lean_ctor_set(v_whereTk_358_, 1, v___x_357_);
{
struct lean_results_1 _res = l___private_Lake_DSL_DeclUtil_0__Lake_DSL_mkConfigFields(v_tyName_272_, v_fieldMap_356_, v_fs_352_, v___y_354_, v___y_355_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
lean_dec_ref(v_fs_352_);
if (v___y_360_ == 0)
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_361_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14));
v___x_362_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15));
v___x_363_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16));
v___x_364_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__18));
if (!lean_is_scalar(v_wds_x3f_353_))
{
lean_object* v_val_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_373_; 
v_val_366_ = lean_ctor_get(v_wds_x3f_353_, 0);
v_isSharedCheck_373_ = !lean_is_exclusive(v_wds_x3f_353_);
if (v_isSharedCheck_373_ == 0)
{
v___x_368_ = v_wds_x3f_353_;
v_isShared_369_ = v_isSharedCheck_373_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_val_366_);
lean_dec(v_wds_x3f_353_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_373_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_371_; 
if (v_isShared_369_ == 0)
{
v___x_371_ = v___x_368_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v_val_366_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
v___y_321_ = v___y_355_;
v___y_322_ = v___y_359_;
v___y_323_ = v___y_354_;
v___y_324_ = v___x_363_;
v___y_325_ = v_whereTk_358_;
v___y_326_ = v___x_361_;
v___y_327_ = v___x_362_;
v___y_328_ = v___x_364_;
v___y_329_ = v___x_371_;
goto v___jp_320_;
}
}
}
else
{
lean_object* v___x_365_; 
v___x_365_ = lean_box(0);
v___y_321_ = v___y_355_;
v___y_322_ = v___y_359_;
v___y_323_ = v___y_354_;
v___y_324_ = v___x_363_;
v___y_325_ = v_whereTk_358_;
v___y_326_ = v___x_361_;
v___y_327_ = v___x_362_;
v___y_328_ = v___x_364_;
v___y_329_ = v___x_365_;
goto v___jp_320_;
}
}
else
{
lean_dec_ref_known(v_whereTk_358_, 2);
lean_dec(v_wds_x3f_353_);
lean_dec(v_ty_274_);
lean_dec(v_id_273_);
struct lean_results_1 _res = {v___y_359_, v___y_360_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___boxed(lean_object* v_tyName_463_, lean_object* v_id_464_, lean_object* v_ty_465_, lean_object* v_config_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1(v_tyName_463_, v_id_464_, v_ty_465_, v_config_466_, v_a_467_, v_a_468_);
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
return v_res_470_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14(void){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__13));
v___x_493_ = l_Lean_stringToMessageData(v___x_492_);
return v___x_493_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__21(void){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_502_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__20));
v___x_503_ = l_String_toRawSubstring_x27(v___x_502_);
return v___x_503_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__36(void){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__35));
v___x_526_ = l_String_toRawSubstring_x27(v___x_525_);
return v___x_526_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__42(void){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__41));
v___x_534_ = l_String_toRawSubstring_x27(v___x_533_);
return v___x_534_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__45(void){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__44));
v___x_539_ = l_String_toRawSubstring_x27(v___x_538_);
return v___x_539_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__48(void){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_543_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__47));
v___x_544_ = l_String_toRawSubstring_x27(v___x_543_);
return v___x_544_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__57(void){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__56));
v___x_555_ = l_String_toRawSubstring_x27(v___x_554_);
return v___x_555_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__66(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__65));
v___x_571_ = l_String_toRawSubstring_x27(v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand(lean_object* v_stx_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12));
lean_inc(v_stx_574_);
v___x_648_ = l_Lean_Syntax_isOfKind(v_stx_574_, v___x_647_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___y_650_; uint8_t v___y_651_; 
v___x_649_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_stx_574_, v___x_649_, v_a_575_, v_a_576_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
lean_dec(v_stx_574_);
struct lean_results_1 _res = {v___y_650_, v___y_651_};
return _res;
}
else
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; uint8_t v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_754_; lean_object* v___y_755_; uint8_t v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; lean_object* v___y_775_; lean_object* v_a_776_; lean_object* v___y_786_; lean_object* v___y_787_; uint8_t v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v_a_809_; lean_object* v___y_877_; lean_object* v___y_878_; uint8_t v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v_a_893_; lean_object* v___y_929_; lean_object* v___y_930_; uint8_t v___y_931_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_975_; uint8_t v___y_976_; lean_object* v___y_977_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v_a_981_; lean_object* v_kw_1001_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v_nameStx_x3f_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v___x_652_ = lean_unsigned_to_nat(0u);
v___x_653_ = lean_box(0);
v___x_654_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__15));
v___x_655_ = l_Lean_Syntax_getArg(v_stx_574_, v___x_652_);
v___x_656_ = lean_unsigned_to_nat(1u);
v___x_657_ = l_Lean_Syntax_getArg(v_stx_574_, v___x_656_);
v___x_658_ = lean_unsigned_to_nat(2u);
v_kw_1001_ = l_Lean_Syntax_getArg(v_stx_574_, v___x_658_);
v___x_1068_ = lean_unsigned_to_nat(3u);
v___x_1069_ = l_Lean_Syntax_getArg(v_stx_574_, v___x_1068_);
v___x_1070_ = l_Lean_Syntax_isNone(v___x_1069_);
if (v___x_1070_ == 0)
{
uint8_t v___x_1071_; 
lean_inc(v___x_1069_);
v___x_1071_ = l_Lean_Syntax_matchesNull(v___x_1069_, v___x_656_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1072_; lean_object* v___y_1073_; uint8_t v___y_1074_; 
lean_dec(v___x_1069_);
lean_dec(v_kw_1001_);
lean_dec(v___x_657_);
lean_dec(v___x_655_);
v___x_1072_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__14);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_stx_574_, v___x_1072_, v_a_575_, v_a_576_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
lean_dec(v_stx_574_);
struct lean_results_1 _res = {v___y_1073_, v___y_1074_};
return _res;
}
else
{
lean_object* v_nameStx_x3f_1075_; lean_object* v___x_1076_; 
v_nameStx_x3f_1075_ = l_Lean_Syntax_getArg(v___x_1069_, v___x_652_);
lean_dec(v___x_1069_);
v___x_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1076_, 0, v_nameStx_x3f_1075_);
v_nameStx_x3f_1053_ = v___x_1076_;
v___y_1054_ = v_a_575_;
v___y_1055_ = v_a_576_;
goto v___jp_1052_;
}
}
else
{
lean_object* v___x_1077_; 
lean_dec(v___x_1069_);
v___x_1077_ = lean_box(0);
v_nameStx_x3f_1053_ = v___x_1077_;
v___y_1054_ = v_a_575_;
v___y_1055_ = v_a_576_;
goto v___jp_1052_;
}
v___jp_659_:
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
lean_inc_ref_n(v___y_679_, 3);
v___x_686_ = l_Array_append___redArg(v___y_679_, v___y_685_);
lean_dec_ref(v___y_685_);
lean_inc_n(v___y_676_, 6);
lean_inc_n(v___y_680_, 18);
v___x_687_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_687_, 0, v___y_680_);
lean_ctor_set(v___x_687_, 1, v___y_676_);
lean_ctor_set(v___x_687_, 2, v___x_686_);
v___x_688_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__16));
lean_inc_ref(v___y_684_);
lean_inc_ref_n(v___y_673_, 6);
lean_inc_ref_n(v___y_682_, 7);
v___x_689_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___y_684_, v___x_688_);
v___x_690_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__17));
v___x_691_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_691_, 0, v___y_680_);
lean_ctor_set(v___x_691_, 1, v___x_690_);
lean_inc_ref(v___y_666_);
v___x_692_ = l_Lean_Syntax_SepArray_ofElems(v___y_666_, v___y_681_);
lean_dec_ref(v___y_681_);
v___x_693_ = l_Array_append___redArg(v___y_679_, v___x_692_);
lean_dec_ref(v___x_692_);
v___x_694_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_694_, 0, v___y_680_);
lean_ctor_set(v___x_694_, 1, v___y_676_);
lean_ctor_set(v___x_694_, 2, v___x_693_);
v___x_695_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__18));
v___x_696_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_696_, 0, v___y_680_);
lean_ctor_set(v___x_696_, 1, v___x_695_);
lean_inc(v___x_689_);
v___x_697_ = l_Lean_Syntax_node3(v___y_680_, v___x_689_, v___x_691_, v___x_694_, v___x_696_);
v___x_698_ = l_Lean_Syntax_node1(v___y_680_, v___y_676_, v___x_697_);
v___x_699_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_699_, 0, v___y_680_);
lean_ctor_set(v___x_699_, 1, v___y_676_);
lean_ctor_set(v___x_699_, 2, v___y_679_);
lean_inc_ref_n(v___x_699_, 8);
lean_inc(v___y_677_);
v___x_700_ = l_Lean_Syntax_node7(v___y_680_, v___y_677_, v___x_687_, v___x_698_, v___x_699_, v___x_699_, v___x_699_, v___x_699_, v___x_699_);
v___x_701_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__19));
lean_inc_ref_n(v___y_671_, 3);
v___x_702_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___y_671_, v___x_701_);
v___x_703_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_703_, 0, v___y_680_);
lean_ctor_set(v___x_703_, 1, v___x_701_);
v___x_704_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__7));
v___x_705_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___y_671_, v___x_704_);
v___x_706_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__8));
lean_inc_n(v___y_664_, 2);
v___x_707_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_707_, 0, v___y_664_);
lean_ctor_set(v___x_707_, 1, v___y_676_);
lean_ctor_set(v___x_707_, 2, v___x_706_);
v___x_708_ = lean_mk_empty_array_with_capacity(v___x_658_);
lean_inc(v___y_674_);
lean_inc_ref(v___x_708_);
v___x_709_ = lean_array_push(v___x_708_, v___y_674_);
lean_inc_ref(v___x_707_);
v___x_710_ = lean_array_push(v___x_709_, v___x_707_);
lean_inc(v___x_705_);
v___x_711_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_711_, 0, v___y_664_);
lean_ctor_set(v___x_711_, 1, v___x_705_);
lean_ctor_set(v___x_711_, 2, v___x_710_);
v___x_712_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__9));
v___x_713_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___y_671_, v___x_712_);
v___x_714_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__11));
v___x_715_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___y_684_, v___x_714_);
v___x_716_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__12));
v___x_717_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_717_, 0, v___y_680_);
lean_ctor_set(v___x_717_, 1, v___x_716_);
v___x_718_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__21, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__21_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__21);
v___x_719_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__22));
v___x_720_ = l_Lean_addMacroScope(v___y_661_, v___x_719_, v___y_678_);
v___x_721_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__24));
v___x_722_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__25));
lean_inc(v___y_660_);
v___x_723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v___y_660_);
v___x_724_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_721_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
v___x_725_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_725_, 0, v___y_680_);
lean_ctor_set(v___x_725_, 1, v___x_718_);
lean_ctor_set(v___x_725_, 2, v___x_720_);
lean_ctor_set(v___x_725_, 3, v___x_724_);
v___x_726_ = l_Lean_Syntax_node2(v___y_680_, v___x_715_, v___x_717_, v___x_725_);
v___x_727_ = l_Lean_Syntax_node1(v___y_680_, v___y_676_, v___x_726_);
lean_inc(v___x_713_);
v___x_728_ = l_Lean_Syntax_node2(v___y_680_, v___x_713_, v___x_699_, v___x_727_);
v___x_729_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__26));
v___x_730_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___y_671_, v___x_729_);
lean_inc_ref(v___y_672_);
v___x_731_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_731_, 0, v___y_680_);
lean_ctor_set(v___x_731_, 1, v___y_672_);
v___x_732_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__27));
v___x_733_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__28));
v___x_734_ = l_Lean_Name_mkStr4(v___y_682_, v___y_673_, v___x_732_, v___x_733_);
lean_inc(v___x_734_);
v___x_735_ = l_Lean_Syntax_node2(v___y_680_, v___x_734_, v___x_699_, v___x_699_);
lean_inc(v___x_730_);
v___x_736_ = l_Lean_Syntax_node4(v___y_680_, v___x_730_, v___x_731_, v___y_683_, v___x_735_, v___x_699_);
lean_inc(v___x_702_);
v___x_737_ = l_Lean_Syntax_node4(v___y_680_, v___x_702_, v___x_703_, v___x_711_, v___x_728_, v___x_736_);
lean_inc(v___y_662_);
v___x_738_ = l_Lean_Syntax_node2(v___y_680_, v___y_662_, v___x_700_, v___x_737_);
lean_inc(v___x_738_);
v___x_739_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_739_, 0, v___x_738_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_stx_574_, v___x_738_, v___x_739_, v___y_670_, v___y_665_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
lean_dec(v___y_740_);
v___x_742_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__29));
v___x_743_ = l_Lean_Name_str___override(v___y_663_, v___x_742_);
v___x_744_ = l_Lean_mkIdentFrom(v___y_674_, v___x_743_, v___y_675_);
lean_dec(v___y_674_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(v___y_670_, v___y_665_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_object* v___y_747_; uint8_t v___y_748_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_670_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
lean_dec(v___y_747_);
if (!lean_is_scalar(v___y_669_))
{
lean_dec_ref_known(v___y_669_, 1);
v___y_579_ = v___x_695_;
v___y_580_ = v___x_713_;
v___y_581_ = v___x_690_;
v___y_582_ = v___x_701_;
v___y_583_ = v___y_662_;
v___y_584_ = v___x_689_;
v___y_585_ = v___x_730_;
v___y_586_ = v___x_702_;
v___y_587_ = v___y_664_;
v___y_588_ = v___y_665_;
v___y_589_ = v___y_676_;
v___y_590_ = v___y_677_;
v___y_591_ = v___x_708_;
v___y_592_ = v___x_707_;
v___y_593_ = v___y_667_;
v___y_594_ = v___y_668_;
v___y_595_ = v___y_679_;
v___y_596_ = v___y_670_;
v___y_597_ = v___x_705_;
v___y_598_ = v___y_682_;
v___y_599_ = v___y_745_;
v___y_600_ = v___x_744_;
v___y_601_ = v___x_734_;
v___y_602_ = v___y_672_;
goto v___jp_578_;
}
else
{
lean_object* v___y_749_; uint8_t v___y_750_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_665_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
lean_dec(v___y_749_);
v___y_579_ = v___x_695_;
v___y_580_ = v___x_713_;
v___y_581_ = v___x_690_;
v___y_582_ = v___x_701_;
v___y_583_ = v___y_662_;
v___y_584_ = v___x_689_;
v___y_585_ = v___x_730_;
v___y_586_ = v___x_702_;
v___y_587_ = v___y_664_;
v___y_588_ = v___y_665_;
v___y_589_ = v___y_676_;
v___y_590_ = v___y_677_;
v___y_591_ = v___x_708_;
v___y_592_ = v___x_707_;
v___y_593_ = v___y_667_;
v___y_594_ = v___y_668_;
v___y_595_ = v___y_679_;
v___y_596_ = v___y_670_;
v___y_597_ = v___x_705_;
v___y_598_ = v___y_682_;
v___y_599_ = v___y_745_;
v___y_600_ = v___x_744_;
v___y_601_ = v___x_734_;
v___y_602_ = v___y_672_;
goto v___jp_578_;
}
}
else
{
uint8_t v_tag_751_; 
lean_dec(v___y_745_);
lean_dec(v___x_744_);
lean_dec(v___x_734_);
lean_dec(v___x_730_);
lean_dec(v___x_713_);
lean_dec_ref(v___x_708_);
lean_dec_ref_known(v___x_707_, 3);
lean_dec(v___x_705_);
lean_dec(v___x_702_);
lean_dec(v___x_689_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec(v___y_668_);
lean_dec(v___y_667_);
lean_dec(v___y_664_);
lean_dec(v___y_662_);
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_751_};
return _res;
}
}
else
{
uint8_t v_tag_752_; 
lean_dec(v___x_744_);
lean_dec(v___x_734_);
lean_dec(v___x_730_);
lean_dec(v___x_713_);
lean_dec_ref(v___x_708_);
lean_dec_ref_known(v___x_707_, 3);
lean_dec(v___x_705_);
lean_dec(v___x_702_);
lean_dec(v___x_689_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec(v___y_668_);
lean_dec(v___y_667_);
lean_dec(v___y_664_);
lean_dec(v___y_662_);
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_745_, v_tag_752_};
return _res;
}
}
else
{
lean_dec(v___x_734_);
lean_dec(v___x_730_);
lean_dec(v___x_713_);
lean_dec_ref(v___x_708_);
lean_dec_ref_known(v___x_707_, 3);
lean_dec(v___x_705_);
lean_dec(v___x_702_);
lean_dec(v___x_689_);
lean_dec(v___y_677_);
lean_dec(v___y_674_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec(v___y_668_);
lean_dec(v___y_667_);
lean_dec(v___y_664_);
lean_dec(v___y_663_);
lean_dec(v___y_662_);
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
}
v___jp_753_:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_777_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16));
v___x_778_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__0));
lean_inc_ref_n(v___y_773_, 2);
lean_inc_ref_n(v___y_770_, 2);
v___x_779_ = l_Lean_Name_mkStr4(v___y_770_, v___y_773_, v___x_777_, v___x_778_);
v___x_780_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__1));
v___x_781_ = l_Lean_Name_mkStr4(v___y_770_, v___y_773_, v___x_777_, v___x_780_);
if (lean_obj_tag(v___y_767_) == 1)
{
lean_object* v_val_782_; lean_object* v___x_783_; 
v_val_782_ = lean_ctor_get(v___y_767_, 0);
lean_inc(v_val_782_);
lean_dec_ref_known(v___y_767_, 1);
v___x_783_ = l_Array_mkArray1___redArg(v_val_782_);
v___y_660_ = v___y_754_;
v___y_661_ = v_a_776_;
v___y_662_ = v___x_779_;
v___y_663_ = v___y_755_;
v___y_664_ = v___y_757_;
v___y_665_ = v___y_758_;
v___y_666_ = v___y_760_;
v___y_667_ = v___y_761_;
v___y_668_ = v___y_762_;
v___y_669_ = v___y_764_;
v___y_670_ = v___y_766_;
v___y_671_ = v___x_777_;
v___y_672_ = v___y_772_;
v___y_673_ = v___y_773_;
v___y_674_ = v___y_775_;
v___y_675_ = v___y_756_;
v___y_676_ = v___y_759_;
v___y_677_ = v___x_781_;
v___y_678_ = v___y_763_;
v___y_679_ = v___y_765_;
v___y_680_ = v___y_768_;
v___y_681_ = v___y_769_;
v___y_682_ = v___y_770_;
v___y_683_ = v___y_771_;
v___y_684_ = v___y_774_;
v___y_685_ = v___x_783_;
goto v___jp_659_;
}
else
{
lean_object* v___x_784_; 
lean_dec(v___y_767_);
v___x_784_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
v___y_660_ = v___y_754_;
v___y_661_ = v_a_776_;
v___y_662_ = v___x_779_;
v___y_663_ = v___y_755_;
v___y_664_ = v___y_757_;
v___y_665_ = v___y_758_;
v___y_666_ = v___y_760_;
v___y_667_ = v___y_761_;
v___y_668_ = v___y_762_;
v___y_669_ = v___y_764_;
v___y_670_ = v___y_766_;
v___y_671_ = v___x_777_;
v___y_672_ = v___y_772_;
v___y_673_ = v___y_773_;
v___y_674_ = v___y_775_;
v___y_675_ = v___y_756_;
v___y_676_ = v___y_759_;
v___y_677_ = v___x_781_;
v___y_678_ = v___y_763_;
v___y_679_ = v___y_765_;
v___y_680_ = v___y_768_;
v___y_681_ = v___y_769_;
v___y_682_ = v___y_770_;
v___y_683_ = v___y_771_;
v___y_684_ = v___y_774_;
v___y_685_ = v___x_784_;
goto v___jp_659_;
}
}
v___jp_785_:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___y_867_; uint8_t v___y_868_; 
v___x_810_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__31));
lean_inc_ref_n(v___y_808_, 6);
lean_inc_ref_n(v___y_805_, 6);
lean_inc_ref_n(v___y_804_, 6);
v___x_811_ = l_Lean_Name_mkStr4(v___y_804_, v___y_805_, v___y_808_, v___x_810_);
v___x_812_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__32));
lean_inc_n(v___y_789_, 28);
v___x_813_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_813_, 0, v___y_789_);
lean_ctor_set(v___x_813_, 1, v___x_812_);
lean_inc_ref(v___y_799_);
lean_inc_n(v___y_793_, 6);
v___x_814_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_814_, 0, v___y_789_);
lean_ctor_set(v___x_814_, 1, v___y_793_);
lean_ctor_set(v___x_814_, 2, v___y_799_);
v___x_815_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__31));
v___x_816_ = l_Lean_Name_mkStr4(v___y_804_, v___y_805_, v___y_808_, v___x_815_);
v___x_817_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__33));
v___x_818_ = l_Lean_Name_mkStr4(v___y_804_, v___y_805_, v___y_808_, v___x_817_);
v___x_819_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__34));
v___x_820_ = l_Lean_Name_mkStr4(v___y_804_, v___y_805_, v___y_808_, v___x_819_);
v___x_821_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__36, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__36_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__36);
v___x_822_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__37));
lean_inc_n(v___y_795_, 3);
lean_inc_n(v_a_809_, 3);
v___x_823_ = l_Lean_addMacroScope(v_a_809_, v___x_822_, v___y_795_);
lean_inc_n(v___y_786_, 4);
v___x_824_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_824_, 0, v___y_789_);
lean_ctor_set(v___x_824_, 1, v___x_821_);
lean_ctor_set(v___x_824_, 2, v___x_823_);
lean_ctor_set(v___x_824_, 3, v___y_786_);
lean_inc_ref_n(v___x_814_, 18);
lean_inc_n(v___x_820_, 3);
v___x_825_ = l_Lean_Syntax_node2(v___y_789_, v___x_820_, v___x_824_, v___x_814_);
v___x_826_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__38));
v___x_827_ = l_Lean_Name_mkStr4(v___y_804_, v___y_805_, v___y_808_, v___x_826_);
v___x_828_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__39));
v___x_829_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_829_, 0, v___y_789_);
lean_ctor_set(v___x_829_, 1, v___x_828_);
lean_inc_ref_n(v___x_829_, 3);
lean_inc_n(v___x_827_, 3);
v___x_830_ = l_Lean_Syntax_node3(v___y_789_, v___x_827_, v___x_829_, v___x_814_, v___y_794_);
v___x_831_ = l_Lean_Syntax_node3(v___y_789_, v___y_793_, v___x_814_, v___x_814_, v___x_830_);
lean_inc_n(v___x_818_, 3);
v___x_832_ = l_Lean_Syntax_node2(v___y_789_, v___x_818_, v___x_825_, v___x_831_);
v___x_833_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__40));
v___x_834_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_834_, 0, v___y_789_);
lean_ctor_set(v___x_834_, 1, v___x_833_);
v___x_835_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__42, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__42_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__42);
v___x_836_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__43));
v___x_837_ = l_Lean_addMacroScope(v_a_809_, v___x_836_, v___y_795_);
v___x_838_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_838_, 0, v___y_789_);
lean_ctor_set(v___x_838_, 1, v___x_835_);
lean_ctor_set(v___x_838_, 2, v___x_837_);
lean_ctor_set(v___x_838_, 3, v___y_786_);
v___x_839_ = l_Lean_Syntax_node2(v___y_789_, v___x_820_, v___x_838_, v___x_814_);
v___x_840_ = l_Lean_Syntax_node3(v___y_789_, v___x_827_, v___x_829_, v___x_814_, v___y_806_);
v___x_841_ = l_Lean_Syntax_node3(v___y_789_, v___y_793_, v___x_814_, v___x_814_, v___x_840_);
v___x_842_ = l_Lean_Syntax_node2(v___y_789_, v___x_818_, v___x_839_, v___x_841_);
v___x_843_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__45, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__45_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__45);
v___x_844_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__46));
v___x_845_ = l_Lean_addMacroScope(v_a_809_, v___x_844_, v___y_795_);
v___x_846_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_846_, 0, v___y_789_);
lean_ctor_set(v___x_846_, 1, v___x_843_);
lean_ctor_set(v___x_846_, 2, v___x_845_);
lean_ctor_set(v___x_846_, 3, v___y_786_);
v___x_847_ = l_Lean_Syntax_node2(v___y_789_, v___x_820_, v___x_846_, v___x_814_);
v___x_848_ = l_Lean_Syntax_node3(v___y_789_, v___x_827_, v___x_829_, v___x_814_, v___y_800_);
v___x_849_ = l_Lean_Syntax_node3(v___y_789_, v___y_793_, v___x_814_, v___x_814_, v___x_848_);
v___x_850_ = l_Lean_Syntax_node2(v___y_789_, v___x_818_, v___x_847_, v___x_849_);
v___x_851_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__48, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__48_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__48);
v___x_852_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__49));
v___x_853_ = l_Lean_addMacroScope(v_a_809_, v___x_852_, v___y_795_);
v___x_854_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_854_, 0, v___y_789_);
lean_ctor_set(v___x_854_, 1, v___x_851_);
lean_ctor_set(v___x_854_, 2, v___x_853_);
lean_ctor_set(v___x_854_, 3, v___y_786_);
v___x_855_ = l_Lean_Syntax_node2(v___y_789_, v___x_820_, v___x_854_, v___x_814_);
v___x_856_ = l_Lean_Syntax_node3(v___y_789_, v___x_827_, v___x_829_, v___x_814_, v___y_790_);
v___x_857_ = l_Lean_Syntax_node3(v___y_789_, v___y_793_, v___x_814_, v___x_814_, v___x_856_);
v___x_858_ = l_Lean_Syntax_node2(v___y_789_, v___x_818_, v___x_855_, v___x_857_);
lean_inc_ref_n(v___x_834_, 2);
v___x_859_ = l_Lean_Syntax_node7(v___y_789_, v___y_793_, v___x_832_, v___x_834_, v___x_842_, v___x_834_, v___x_850_, v___x_834_, v___x_858_);
v___x_860_ = l_Lean_Syntax_node1(v___y_789_, v___x_816_, v___x_859_);
v___x_861_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__50));
v___x_862_ = l_Lean_Name_mkStr4(v___y_804_, v___y_805_, v___y_808_, v___x_861_);
v___x_863_ = l_Lean_Syntax_node1(v___y_789_, v___x_862_, v___x_814_);
v___x_864_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__51));
v___x_865_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_865_, 0, v___y_789_);
lean_ctor_set(v___x_865_, 1, v___x_864_);
v___x_866_ = l_Lean_Syntax_node6(v___y_789_, v___x_811_, v___x_813_, v___x_814_, v___x_860_, v___x_863_, v___x_814_, v___x_865_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(v___y_801_, v___y_792_);
v___y_867_ = _res.v0;
v___y_868_ = _res.v1;
}
if (v___y_868_ == 0)
{
lean_object* v___y_869_; uint8_t v___y_870_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_801_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
if (v___y_870_ == 0)
{
if (!lean_is_scalar(v___y_798_))
{
lean_object* v_val_873_; 
v_val_873_ = lean_ctor_get(v___y_798_, 0);
lean_inc(v_val_873_);
v___y_754_ = v___y_786_;
v___y_755_ = v___y_787_;
v___y_756_ = v___y_788_;
v___y_757_ = v___y_791_;
v___y_758_ = v___y_792_;
v___y_759_ = v___y_793_;
v___y_760_ = v___x_833_;
v___y_761_ = v___y_797_;
v___y_762_ = v___y_796_;
v___y_763_ = v___y_869_;
v___y_764_ = v___y_798_;
v___y_765_ = v___y_799_;
v___y_766_ = v___y_801_;
v___y_767_ = v___y_802_;
v___y_768_ = v___y_867_;
v___y_769_ = v___y_803_;
v___y_770_ = v___y_804_;
v___y_771_ = v___x_866_;
v___y_772_ = v___x_828_;
v___y_773_ = v___y_805_;
v___y_774_ = v___y_808_;
v___y_775_ = v___y_807_;
v_a_776_ = v_val_873_;
goto v___jp_753_;
}
else
{
lean_object* v___y_871_; uint8_t v___y_872_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_792_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
v___y_754_ = v___y_786_;
v___y_755_ = v___y_787_;
v___y_756_ = v___y_788_;
v___y_757_ = v___y_791_;
v___y_758_ = v___y_792_;
v___y_759_ = v___y_793_;
v___y_760_ = v___x_833_;
v___y_761_ = v___y_797_;
v___y_762_ = v___y_796_;
v___y_763_ = v___y_869_;
v___y_764_ = v___y_798_;
v___y_765_ = v___y_799_;
v___y_766_ = v___y_801_;
v___y_767_ = v___y_802_;
v___y_768_ = v___y_867_;
v___y_769_ = v___y_803_;
v___y_770_ = v___y_804_;
v___y_771_ = v___x_866_;
v___y_772_ = v___x_828_;
v___y_773_ = v___y_805_;
v___y_774_ = v___y_808_;
v___y_775_ = v___y_807_;
v_a_776_ = v___y_871_;
goto v___jp_753_;
}
}
else
{
uint8_t v_tag_874_; 
lean_dec(v___y_867_);
lean_dec(v___x_866_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_805_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___y_798_);
lean_dec(v___y_797_);
lean_dec(v___y_796_);
lean_dec(v___y_791_);
lean_dec(v___y_787_);
lean_dec(v_stx_574_);
v_tag_874_ = 1;
struct lean_results_1 _res = {v___y_869_, v_tag_874_};
return _res;
}
}
else
{
uint8_t v_tag_875_; 
lean_dec(v___x_866_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_805_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___y_798_);
lean_dec(v___y_797_);
lean_dec(v___y_796_);
lean_dec(v___y_791_);
lean_dec(v___y_787_);
lean_dec(v_stx_574_);
v_tag_875_ = 1;
struct lean_results_1 _res = {v___y_867_, v_tag_875_};
return _res;
}
}
v___jp_876_:
{
lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___y_919_; uint8_t v___y_920_; 
v___x_894_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15));
v___x_895_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10));
v___x_896_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__52));
lean_inc_ref_n(v___y_889_, 3);
v___x_897_ = l_Lean_Name_mkStr4(v___y_889_, v___x_894_, v___x_895_, v___x_896_);
v___x_898_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__53));
v___x_899_ = l_Lean_Name_mkStr4(v___y_889_, v___x_894_, v___x_895_, v___x_898_);
v___x_900_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3));
v___x_901_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4);
lean_inc_n(v___y_878_, 4);
v___x_902_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_902_, 0, v___y_878_);
lean_ctor_set(v___x_902_, 1, v___x_900_);
lean_ctor_set(v___x_902_, 2, v___x_901_);
lean_inc_ref(v___x_902_);
lean_inc(v___x_899_);
v___x_903_ = l_Lean_Syntax_node1(v___y_878_, v___x_899_, v___x_902_);
v___x_904_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__54));
v___x_905_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__55));
v___x_906_ = l_Lean_Name_mkStr4(v___y_889_, v___x_894_, v___x_904_, v___x_905_);
v___x_907_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__57, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__57_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__57);
v___x_908_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__59));
v___x_909_ = l_Lean_addMacroScope(v_a_893_, v___x_908_, v___y_891_);
lean_inc(v___y_877_);
v___x_910_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_910_, 0, v___y_878_);
lean_ctor_set(v___x_910_, 1, v___x_907_);
lean_ctor_set(v___x_910_, 2, v___x_909_);
lean_ctor_set(v___x_910_, 3, v___y_877_);
v___x_911_ = l_Lean_Syntax_node2(v___y_878_, v___x_906_, v___x_910_, v___x_902_);
lean_inc(v___x_897_);
v___x_912_ = l_Lean_Syntax_node2(v___y_878_, v___x_897_, v___x_903_, v___x_911_);
v___x_913_ = lean_mk_empty_array_with_capacity(v___x_656_);
v___x_914_ = lean_array_push(v___x_913_, v___x_912_);
v___x_915_ = l_Lake_DSL_expandAttrs(v___y_883_);
v___x_916_ = l_Array_append___redArg(v___x_914_, v___x_915_);
lean_dec_ref(v___x_915_);
v___x_917_ = l_Lake_DSL_packageDeclName;
v___x_918_ = l_Lean_mkIdentFrom(v___y_890_, v___x_917_, v___y_879_);
lean_dec(v___y_890_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(v___y_887_, v___y_882_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
lean_object* v___y_921_; uint8_t v___y_922_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_887_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
if (!lean_is_scalar(v___y_885_))
{
lean_object* v_val_925_; 
v_val_925_ = lean_ctor_get(v___y_885_, 0);
lean_inc(v_val_925_);
v___y_786_ = v___y_877_;
v___y_787_ = v___x_917_;
v___y_788_ = v___y_879_;
v___y_789_ = v___y_919_;
v___y_790_ = v___y_880_;
v___y_791_ = v___y_881_;
v___y_792_ = v___y_882_;
v___y_793_ = v___x_900_;
v___y_794_ = v___y_884_;
v___y_795_ = v___y_921_;
v___y_796_ = v___x_897_;
v___y_797_ = v___x_899_;
v___y_798_ = v___y_885_;
v___y_799_ = v___x_901_;
v___y_800_ = v___y_886_;
v___y_801_ = v___y_887_;
v___y_802_ = v___y_888_;
v___y_803_ = v___x_916_;
v___y_804_ = v___y_889_;
v___y_805_ = v___x_894_;
v___y_806_ = v___y_892_;
v___y_807_ = v___x_918_;
v___y_808_ = v___x_895_;
v_a_809_ = v_val_925_;
goto v___jp_785_;
}
else
{
lean_object* v___y_923_; uint8_t v___y_924_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_882_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
v___y_786_ = v___y_877_;
v___y_787_ = v___x_917_;
v___y_788_ = v___y_879_;
v___y_789_ = v___y_919_;
v___y_790_ = v___y_880_;
v___y_791_ = v___y_881_;
v___y_792_ = v___y_882_;
v___y_793_ = v___x_900_;
v___y_794_ = v___y_884_;
v___y_795_ = v___y_921_;
v___y_796_ = v___x_897_;
v___y_797_ = v___x_899_;
v___y_798_ = v___y_885_;
v___y_799_ = v___x_901_;
v___y_800_ = v___y_886_;
v___y_801_ = v___y_887_;
v___y_802_ = v___y_888_;
v___y_803_ = v___x_916_;
v___y_804_ = v___y_889_;
v___y_805_ = v___x_894_;
v___y_806_ = v___y_892_;
v___y_807_ = v___x_918_;
v___y_808_ = v___x_895_;
v_a_809_ = v___y_923_;
goto v___jp_785_;
}
}
else
{
uint8_t v_tag_926_; 
lean_dec(v___y_919_);
lean_dec(v___x_918_);
lean_dec_ref(v___x_916_);
lean_dec(v___x_899_);
lean_dec(v___x_897_);
lean_dec(v___y_892_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec(v___y_885_);
lean_dec(v___y_884_);
lean_dec(v___y_881_);
lean_dec(v___y_880_);
lean_dec(v_stx_574_);
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_926_};
return _res;
}
}
else
{
uint8_t v_tag_927_; 
lean_dec(v___x_918_);
lean_dec_ref(v___x_916_);
lean_dec(v___x_899_);
lean_dec(v___x_897_);
lean_dec(v___y_892_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec(v___y_885_);
lean_dec(v___y_884_);
lean_dec(v___y_881_);
lean_dec(v___y_880_);
lean_dec(v_stx_574_);
v_tag_927_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_927_};
return _res;
}
}
v___jp_928_:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___y_955_; uint8_t v___y_956_; 
v___x_942_ = l_Nat_reprFast(v___y_929_);
lean_dec(v___y_929_);
v___x_943_ = lean_box(2);
v___x_944_ = l_Lean_Syntax_mkNumLit(v___x_942_, v___x_943_);
v___x_945_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14));
v___x_946_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__62));
v___x_947_ = lean_mk_empty_array_with_capacity(v___x_658_);
lean_inc(v___y_941_);
lean_inc_ref(v___x_947_);
v___x_948_ = lean_array_push(v___x_947_, v___y_941_);
v___x_949_ = lean_array_push(v___x_948_, v___x_944_);
v___x_950_ = l_Lean_Syntax_mkCApp(v___x_946_, v___x_949_);
v___x_951_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__64));
lean_inc(v___x_950_);
v___x_952_ = lean_array_push(v___x_947_, v___x_950_);
lean_inc(v___y_939_);
v___x_953_ = lean_array_push(v___x_952_, v___y_939_);
v___x_954_ = l_Lean_Syntax_mkCApp(v___x_951_, v___x_953_);
lean_inc(v___y_940_);
lean_inc(v___y_932_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1(v___x_951_, v___y_932_, v___x_954_, v___y_940_, v___y_936_, v___y_933_);
v___y_955_ = _res.v0;
v___y_956_ = _res.v1;
}
if (v___y_956_ == 0)
{
lean_object* v___x_957_; lean_object* v___y_958_; uint8_t v___y_959_; 
lean_inc(v___y_955_);
v___x_957_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_957_, 0, v___y_955_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v___y_940_, v___y_955_, v___x_957_, v___y_936_, v___y_933_);
v___y_958_ = _res.v0;
v___y_959_ = _res.v1;
}
if (v___y_959_ == 0)
{
lean_object* v___y_960_; uint8_t v___y_961_; 
lean_dec(v___y_958_);
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___lam__0(v___y_936_, v___y_933_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
lean_object* v___y_962_; uint8_t v___y_963_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_936_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
if (!lean_is_scalar(v___y_935_))
{
lean_object* v_val_966_; 
v_val_966_ = lean_ctor_get(v___y_935_, 0);
lean_inc(v_val_966_);
v___y_877_ = v___y_930_;
v___y_878_ = v___y_960_;
v___y_879_ = v___y_931_;
v___y_880_ = v___y_932_;
v___y_881_ = v___x_943_;
v___y_882_ = v___y_933_;
v___y_883_ = v___y_934_;
v___y_884_ = v___y_941_;
v___y_885_ = v___y_935_;
v___y_886_ = v___x_950_;
v___y_887_ = v___y_936_;
v___y_888_ = v___y_937_;
v___y_889_ = v___x_945_;
v___y_890_ = v___y_938_;
v___y_891_ = v___y_962_;
v___y_892_ = v___y_939_;
v_a_893_ = v_val_966_;
goto v___jp_876_;
}
else
{
lean_object* v___y_964_; uint8_t v___y_965_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_933_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
v___y_877_ = v___y_930_;
v___y_878_ = v___y_960_;
v___y_879_ = v___y_931_;
v___y_880_ = v___y_932_;
v___y_881_ = v___x_943_;
v___y_882_ = v___y_933_;
v___y_883_ = v___y_934_;
v___y_884_ = v___y_941_;
v___y_885_ = v___y_935_;
v___y_886_ = v___x_950_;
v___y_887_ = v___y_936_;
v___y_888_ = v___y_937_;
v___y_889_ = v___x_945_;
v___y_890_ = v___y_938_;
v___y_891_ = v___y_962_;
v___y_892_ = v___y_939_;
v_a_893_ = v___y_964_;
goto v___jp_876_;
}
}
else
{
uint8_t v_tag_967_; 
lean_dec(v___y_960_);
lean_dec(v___x_950_);
lean_dec(v___y_941_);
lean_dec(v___y_939_);
lean_dec(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec(v___y_934_);
lean_dec(v___y_932_);
lean_dec(v_stx_574_);
v_tag_967_ = 1;
struct lean_results_1 _res = {v___y_962_, v_tag_967_};
return _res;
}
}
else
{
uint8_t v_tag_968_; 
lean_dec(v___x_950_);
lean_dec(v___y_941_);
lean_dec(v___y_939_);
lean_dec(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec(v___y_934_);
lean_dec(v___y_932_);
lean_dec(v_stx_574_);
v_tag_968_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_968_};
return _res;
}
}
else
{
lean_dec(v___x_950_);
lean_dec(v___y_941_);
lean_dec(v___y_939_);
lean_dec(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec(v___y_934_);
lean_dec(v___y_932_);
lean_dec(v_stx_574_);
struct lean_results_1 _res = {v___y_958_, v___y_959_};
return _res;
}
}
else
{
uint8_t v_tag_969_; 
lean_dec(v___x_950_);
lean_dec(v___y_941_);
lean_dec(v___y_940_);
lean_dec(v___y_939_);
lean_dec(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec(v___y_934_);
lean_dec(v___y_932_);
lean_dec(v_stx_574_);
v_tag_969_ = 1;
struct lean_results_1 _res = {v___y_955_, v_tag_969_};
return _res;
}
}
v___jp_970_:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___y_987_; uint8_t v___y_988_; 
v___x_982_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__66, &l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__66_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__66);
v___x_983_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__67));
v___x_984_ = l_Lean_addMacroScope(v_a_981_, v___x_983_, v___y_972_);
v___x_985_ = lean_box(0);
v___x_986_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_986_, 0, v___y_971_);
lean_ctor_set(v___x_986_, 1, v___x_982_);
lean_ctor_set(v___x_986_, 2, v___x_984_);
lean_ctor_set(v___x_986_, 3, v___x_985_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v___y_978_, v___y_974_, v___y_977_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v_env_992_; lean_object* v___x_993_; lean_object* v_asyncMode_994_; lean_object* v___x_995_; lean_object* v_snd_996_; 
v___x_989_ = l_Lean_TSyntax_getId(v___y_987_);
lean_inc(v___y_987_);
v___x_990_ = l_Lake_Name_quoteFrom(v___y_987_, v___x_989_, v___y_976_);
v___x_991_ = lean_st_ref_get(v___y_977_);
v_env_992_ = lean_ctor_get(v___x_991_, 0);
lean_inc_ref(v_env_992_);
lean_dec(v___x_991_);
v___x_993_ = l_Lake_nameExt;
v_asyncMode_994_ = lean_ctor_get(v___x_993_, 2);
v___x_995_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_654_, v___x_993_, v_env_992_, v_asyncMode_994_, v___x_653_, v___y_976_);
lean_dec_ref(v_env_992_);
v_snd_996_ = lean_ctor_get(v___x_995_, 1);
if (lean_obj_tag(v_snd_996_) == 0)
{
lean_object* v_fst_997_; 
v_fst_997_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_fst_997_);
lean_dec(v___x_995_);
lean_inc(v___x_990_);
v___y_929_ = v_fst_997_;
v___y_930_ = v___x_985_;
v___y_931_ = v___y_976_;
v___y_932_ = v___x_986_;
v___y_933_ = v___y_977_;
v___y_934_ = v___y_979_;
v___y_935_ = v___y_973_;
v___y_936_ = v___y_974_;
v___y_937_ = v___y_975_;
v___y_938_ = v___y_987_;
v___y_939_ = v___x_990_;
v___y_940_ = v___y_980_;
v___y_941_ = v___x_990_;
goto v___jp_928_;
}
else
{
lean_object* v_fst_998_; lean_object* v___x_999_; 
lean_inc(v_snd_996_);
v_fst_998_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_fst_998_);
lean_dec(v___x_995_);
lean_inc(v___y_987_);
v___x_999_ = l_Lake_Name_quoteFrom(v___y_987_, v_snd_996_, v___y_976_);
v___y_929_ = v_fst_998_;
v___y_930_ = v___x_985_;
v___y_931_ = v___y_976_;
v___y_932_ = v___x_986_;
v___y_933_ = v___y_977_;
v___y_934_ = v___y_979_;
v___y_935_ = v___y_973_;
v___y_936_ = v___y_974_;
v___y_937_ = v___y_975_;
v___y_938_ = v___y_987_;
v___y_939_ = v___x_990_;
v___y_940_ = v___y_980_;
v___y_941_ = v___x_999_;
goto v___jp_928_;
}
}
else
{
uint8_t v_tag_1000_; 
lean_dec_ref_known(v___x_986_, 4);
lean_dec(v___y_980_);
lean_dec(v___y_979_);
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
lean_dec(v_stx_574_);
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_987_, v_tag_1000_};
return _res;
}
}
v___jp_1002_:
{
lean_object* v___y_1009_; uint8_t v___y_1010_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1003_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
if (v___y_1010_ == 0)
{
lean_object* v_fileName_1011_; lean_object* v_fileMap_1012_; lean_object* v_currRecDepth_1013_; lean_object* v_cmdPos_1014_; lean_object* v_macroStack_1015_; lean_object* v_quotContext_x3f_1016_; lean_object* v_currMacroScope_1017_; lean_object* v_snap_x3f_1018_; lean_object* v_cancelTk_x3f_1019_; uint8_t v_suppressElabErrors_1020_; uint8_t v_checkDeprecated_1021_; lean_object* v_ref_1022_; lean_object* v___x_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; 
v_fileName_1011_ = lean_ctor_get(v___y_1003_, 0);
v_fileMap_1012_ = lean_ctor_get(v___y_1003_, 1);
v_currRecDepth_1013_ = lean_ctor_get(v___y_1003_, 2);
v_cmdPos_1014_ = lean_ctor_get(v___y_1003_, 3);
v_macroStack_1015_ = lean_ctor_get(v___y_1003_, 4);
v_quotContext_x3f_1016_ = lean_ctor_get(v___y_1003_, 5);
v_currMacroScope_1017_ = lean_ctor_get(v___y_1003_, 6);
v_snap_x3f_1018_ = lean_ctor_get(v___y_1003_, 8);
v_cancelTk_x3f_1019_ = lean_ctor_get(v___y_1003_, 9);
v_suppressElabErrors_1020_ = lean_ctor_get_uint8(v___y_1003_, sizeof(void*)*10);
v_checkDeprecated_1021_ = lean_ctor_get_uint8(v___y_1003_, sizeof(void*)*10 + 1);
v_ref_1022_ = l_Lean_replaceRef(v_kw_1001_, v___y_1009_);
lean_dec(v___y_1009_);
lean_dec(v_kw_1001_);
lean_inc(v_cancelTk_x3f_1019_);
lean_inc(v_snap_x3f_1018_);
lean_inc(v_currMacroScope_1017_);
lean_inc(v_quotContext_x3f_1016_);
lean_inc(v_macroStack_1015_);
lean_inc(v_cmdPos_1014_);
lean_inc(v_currRecDepth_1013_);
lean_inc_ref(v_fileMap_1012_);
lean_inc_ref(v_fileName_1011_);
v___x_1023_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1023_, 0, v_fileName_1011_);
lean_ctor_set(v___x_1023_, 1, v_fileMap_1012_);
lean_ctor_set(v___x_1023_, 2, v_currRecDepth_1013_);
lean_ctor_set(v___x_1023_, 3, v_cmdPos_1014_);
lean_ctor_set(v___x_1023_, 4, v_macroStack_1015_);
lean_ctor_set(v___x_1023_, 5, v_quotContext_x3f_1016_);
lean_ctor_set(v___x_1023_, 6, v_currMacroScope_1017_);
lean_ctor_set(v___x_1023_, 7, v_ref_1022_);
lean_ctor_set(v___x_1023_, 8, v_snap_x3f_1018_);
lean_ctor_set(v___x_1023_, 9, v_cancelTk_x3f_1019_);
lean_ctor_set_uint8(v___x_1023_, sizeof(void*)*10, v_suppressElabErrors_1020_);
lean_ctor_set_uint8(v___x_1023_, sizeof(void*)*10 + 1, v_checkDeprecated_1021_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___x_1023_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
uint8_t v___x_1026_; lean_object* v___x_1027_; lean_object* v___y_1028_; uint8_t v___y_1029_; 
v___x_1026_ = 0;
v___x_1027_ = l_Lean_SourceInfo_fromRef(v___y_1024_, v___x_1026_);
lean_dec(v___y_1024_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___x_1023_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
if (v___y_1029_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_1016_))
{
lean_object* v_val_1032_; 
v_val_1032_ = lean_ctor_get(v_quotContext_x3f_1016_, 0);
lean_inc(v_val_1032_);
lean_inc_ref(v_quotContext_x3f_1016_);
v___y_971_ = v___x_1027_;
v___y_972_ = v___y_1028_;
v___y_973_ = v_quotContext_x3f_1016_;
v___y_974_ = v___x_1023_;
v___y_975_ = v___y_1008_;
v___y_976_ = v___x_1026_;
v___y_977_ = v___y_1005_;
v___y_978_ = v___y_1004_;
v___y_979_ = v___y_1006_;
v___y_980_ = v___y_1007_;
v_a_981_ = v_val_1032_;
goto v___jp_970_;
}
else
{
lean_object* v___y_1030_; uint8_t v___y_1031_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__2___redArg(v___y_1005_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
v___y_971_ = v___x_1027_;
v___y_972_ = v___y_1028_;
v___y_973_ = v_quotContext_x3f_1016_;
v___y_974_ = v___x_1023_;
v___y_975_ = v___y_1008_;
v___y_976_ = v___x_1026_;
v___y_977_ = v___y_1005_;
v___y_978_ = v___y_1004_;
v___y_979_ = v___y_1006_;
v___y_980_ = v___y_1007_;
v_a_981_ = v___y_1030_;
goto v___jp_970_;
}
}
else
{
uint8_t v_tag_1033_; 
lean_dec(v___x_1027_);
lean_dec_ref_known(v___x_1023_, 10);
lean_dec(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec(v___y_1004_);
lean_dec(v_stx_574_);
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_1028_, v_tag_1033_};
return _res;
}
}
else
{
uint8_t v_tag_1034_; 
lean_dec_ref_known(v___x_1023_, 10);
lean_dec(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec(v___y_1004_);
lean_dec(v_stx_574_);
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___y_1024_, v_tag_1034_};
return _res;
}
}
else
{
uint8_t v_tag_1035_; 
lean_dec(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec(v___y_1004_);
lean_dec(v_kw_1001_);
lean_dec(v_stx_574_);
v_tag_1035_ = 1;
struct lean_results_1 _res = {v___y_1009_, v_tag_1035_};
return _res;
}
}
v___jp_1036_:
{
lean_object* v___x_1042_; 
v___x_1042_ = l_Lean_Syntax_getOptional_x3f(v___x_655_);
lean_dec(v___x_655_);
if (!lean_is_scalar(v___x_1042_))
{
lean_object* v_val_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1051_; 
v_val_1044_ = lean_ctor_get(v___x_1042_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1042_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1046_ = v___x_1042_;
v_isShared_1047_ = v_isSharedCheck_1051_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_val_1044_);
lean_dec(v___x_1042_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1051_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v___x_1049_; 
if (v_isShared_1047_ == 0)
{
v___x_1049_ = v___x_1046_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_val_1044_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
v___y_1003_ = v___y_1037_;
v___y_1004_ = v___y_1039_;
v___y_1005_ = v___y_1038_;
v___y_1006_ = v___y_1041_;
v___y_1007_ = v___y_1040_;
v___y_1008_ = v___x_1049_;
goto v___jp_1002_;
}
}
}
else
{
lean_object* v___x_1043_; 
v___x_1043_ = lean_box(0);
v___y_1003_ = v___y_1037_;
v___y_1004_ = v___y_1039_;
v___y_1005_ = v___y_1038_;
v___y_1006_ = v___y_1041_;
v___y_1007_ = v___y_1040_;
v___y_1008_ = v___x_1043_;
goto v___jp_1002_;
}
}
v___jp_1052_:
{
lean_object* v___x_1056_; lean_object* v_cfg_1057_; lean_object* v___x_1058_; 
v___x_1056_ = lean_unsigned_to_nat(4u);
v_cfg_1057_ = l_Lean_Syntax_getArg(v_stx_574_, v___x_1056_);
v___x_1058_ = l_Lean_Syntax_getOptional_x3f(v___x_657_);
lean_dec(v___x_657_);
if (!lean_is_scalar(v___x_1058_))
{
lean_object* v_val_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1067_; 
v_val_1060_ = lean_ctor_get(v___x_1058_, 0);
v_isSharedCheck_1067_ = !lean_is_exclusive(v___x_1058_);
if (v_isSharedCheck_1067_ == 0)
{
v___x_1062_ = v___x_1058_;
v_isShared_1063_ = v_isSharedCheck_1067_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_val_1060_);
lean_dec(v___x_1058_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1067_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v___x_1065_; 
if (v_isShared_1063_ == 0)
{
v___x_1065_ = v___x_1062_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_val_1060_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
v___y_1037_ = v___y_1054_;
v___y_1038_ = v___y_1055_;
v___y_1039_ = v_nameStx_x3f_1053_;
v___y_1040_ = v_cfg_1057_;
v___y_1041_ = v___x_1065_;
goto v___jp_1036_;
}
}
}
else
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_box(0);
v___y_1037_ = v___y_1054_;
v___y_1038_ = v___y_1055_;
v___y_1039_ = v_nameStx_x3f_1053_;
v___y_1040_ = v_cfg_1057_;
v___y_1041_ = v___x_1059_;
goto v___jp_1036_;
}
}
}
v___jp_578_:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___y_645_; uint8_t v___y_646_; 
lean_inc_ref(v___y_595_);
lean_inc_n(v___y_589_, 5);
lean_inc_n(v___y_599_, 28);
v___x_603_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_603_, 0, v___y_599_);
lean_ctor_set(v___x_603_, 1, v___y_589_);
lean_ctor_set(v___x_603_, 2, v___y_595_);
lean_inc_ref(v___y_581_);
v___x_604_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_604_, 0, v___y_599_);
lean_ctor_set(v___x_604_, 1, v___y_581_);
lean_inc_ref_n(v___x_603_, 13);
v___x_605_ = l_Lean_Syntax_node1(v___y_599_, v___y_593_, v___x_603_);
v___x_606_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__0));
lean_inc_ref(v___y_598_);
v___x_607_ = l_Lean_Name_mkStr2(v___y_598_, v___x_606_);
v___x_608_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_608_, 0, v___y_599_);
lean_ctor_set(v___x_608_, 1, v___x_606_);
v___x_609_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__2));
v___x_610_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__3));
v___x_611_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_611_, 0, v___y_599_);
lean_ctor_set(v___x_611_, 1, v___x_610_);
v___x_612_ = l_Lean_Syntax_node1(v___y_599_, v___x_609_, v___x_611_);
v___x_613_ = l_Lean_Syntax_node1(v___y_599_, v___y_589_, v___x_612_);
v___x_614_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__4));
v___x_615_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_615_, 0, v___y_599_);
lean_ctor_set(v___x_615_, 1, v___x_614_);
v___x_616_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__5));
v___x_617_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_617_, 0, v___y_599_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
lean_inc_ref(v___y_602_);
v___x_618_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_618_, 0, v___y_599_);
lean_ctor_set(v___x_618_, 1, v___y_602_);
v___x_619_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__6));
v___x_620_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_620_, 0, v___y_599_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v___x_621_ = l_Lean_Syntax_node1(v___y_599_, v___x_609_, v___x_620_);
v___x_622_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__7));
v___x_623_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_623_, 0, v___y_599_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
lean_inc_ref(v___x_618_);
v___x_624_ = l_Lean_Syntax_node5(v___y_599_, v___y_589_, v___x_615_, v___x_617_, v___x_618_, v___x_621_, v___x_623_);
v___x_625_ = l_Lean_Syntax_node5(v___y_599_, v___x_607_, v___x_608_, v___x_603_, v___x_613_, v___x_603_, v___x_624_);
v___x_626_ = l_Lean_Syntax_node2(v___y_599_, v___y_594_, v___x_605_, v___x_625_);
v___x_627_ = l_Lean_Syntax_node1(v___y_599_, v___y_589_, v___x_626_);
lean_inc_ref(v___y_579_);
v___x_628_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_628_, 0, v___y_599_);
lean_ctor_set(v___x_628_, 1, v___y_579_);
v___x_629_ = l_Lean_Syntax_node3(v___y_599_, v___y_584_, v___x_604_, v___x_627_, v___x_628_);
v___x_630_ = l_Lean_Syntax_node1(v___y_599_, v___y_589_, v___x_629_);
v___x_631_ = l_Lean_Syntax_node7(v___y_599_, v___y_590_, v___x_603_, v___x_630_, v___x_603_, v___x_603_, v___x_603_, v___x_603_, v___x_603_);
v___x_632_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_632_, 0, v___y_599_);
lean_ctor_set(v___x_632_, 1, v___y_582_);
v___x_633_ = lean_array_push(v___y_591_, v___y_600_);
v___x_634_ = lean_array_push(v___x_633_, v___y_592_);
v___x_635_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_635_, 0, v___y_587_);
lean_ctor_set(v___x_635_, 1, v___y_597_);
lean_ctor_set(v___x_635_, 2, v___x_634_);
v___x_636_ = l_Lean_Syntax_node2(v___y_599_, v___y_580_, v___x_603_, v___x_603_);
v___x_637_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9));
v___x_638_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__10));
v___x_639_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_639_, 0, v___y_599_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = l_Lean_Syntax_node1(v___y_599_, v___x_637_, v___x_639_);
v___x_641_ = l_Lean_Syntax_node2(v___y_599_, v___y_601_, v___x_603_, v___x_603_);
v___x_642_ = l_Lean_Syntax_node4(v___y_599_, v___y_585_, v___x_618_, v___x_640_, v___x_641_, v___x_603_);
v___x_643_ = l_Lean_Syntax_node4(v___y_599_, v___y_586_, v___x_632_, v___x_635_, v___x_636_, v___x_642_);
v___x_644_ = l_Lean_Syntax_node2(v___y_599_, v___y_583_, v___x_631_, v___x_643_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommand(v___x_644_, v___y_596_, v___y_588_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
lean_dec_ref(v___y_596_);
struct lean_results_1 _res = {v___y_645_, v___y_646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___boxed(lean_object* v_stx_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v_res_1082_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand(v_stx_1078_, v_a_1079_, v_a_1080_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
return v_res_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0(lean_object* v_00_u03b1_1083_, lean_object* v_ref_1084_, lean_object* v_msg_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___redArg(v_ref_1084_, v_msg_1085_, v___y_1086_, v___y_1087_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0___boxed(lean_object* v_00_u03b1_1091_, lean_object* v_ref_1092_, lean_object* v_msg_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v_res_1097_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0(v_00_u03b1_1091_, v_ref_1092_, v_msg_1093_, v___y_1094_, v___y_1095_);
v_res_1097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1097_, 0, _res.v0);
}
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v_ref_1092_);
return v_res_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2(lean_object* v_msgData_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___redArg(v_msgData_1098_, v___y_1100_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__2(v_msgData_1104_, v___y_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
return v_res_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0(lean_object* v_00_u03b1_1109_, lean_object* v_msg_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___redArg(v_msg_1110_, v___y_1111_, v___y_1112_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1116_, lean_object* v_msg_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v_res_1121_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0(v_00_u03b1_1116_, v_msg_1117_, v___y_1118_, v___y_1119_);
v_res_1121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1121_, 0, _res.v0);
}
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
return v_res_1121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3(lean_object* v_msgData_1122_, lean_object* v_macroStack_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___redArg(v_msgData_1122_, v_macroStack_1123_, v___y_1125_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3___boxed(lean_object* v_msgData_1129_, lean_object* v_macroStack_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v_res_1134_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__0_spec__0_spec__3(v_msgData_1129_, v_macroStack_1130_, v___y_1131_, v___y_1132_);
v_res_1134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1134_, 0, _res.v0);
}
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
return v_res_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1(){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v___x_1163_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1164_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__12));
v___x_1165_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___closed__10));
v___x_1166_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1163_, v___x_1164_, v___x_1165_, v___x_1166_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___boxed(lean_object* v_a_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1();
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
return v_res_1170_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__4(void){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1178_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__3));
v___x_1179_ = l_String_toRawSubstring_x27(v___x_1178_);
return v___x_1179_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__7(void){
_start:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1183_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__6));
v___x_1184_ = l_String_toRawSubstring_x27(v___x_1183_);
return v___x_1184_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__13(void){
_start:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1196_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__12));
v___x_1197_ = l_String_toRawSubstring_x27(v___x_1196_);
return v___x_1197_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__16(void){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1201_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__15));
v___x_1202_ = l_String_toRawSubstring_x27(v___x_1201_);
return v___x_1202_;
}
}
static lean_object* _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__22(void){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__21));
v___x_1210_ = l_String_toRawSubstring_x27(v___x_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl(lean_object* v_stx_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v___y_1239_; lean_object* v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___x_1261_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; uint8_t v___x_1281_; 
v___x_1261_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1));
lean_inc(v_stx_1235_);
v___x_1281_ = l_Lean_Syntax_isOfKind(v_stx_1235_, v___x_1261_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1283_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1282_, v_a_1236_, v_a_1237_);
lean_dec(v_stx_1235_);
return v___x_1283_;
}
else
{
lean_object* v___x_1284_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1291_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v___y_1304_; lean_object* v___y_1305_; lean_object* v___y_1306_; uint8_t v___y_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___y_1413_; lean_object* v___y_1414_; lean_object* v___y_1415_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v_wds_x3f_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v___y_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v_wds_x3f_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1576_; lean_object* v_pkg_x3f_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v_attrs_x3f_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v_doc_x3f_1656_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___x_1668_; uint8_t v___x_1669_; 
v___x_1284_ = lean_unsigned_to_nat(0u);
v___x_1668_ = l_Lean_Syntax_getArg(v_stx_1235_, v___x_1284_);
v___x_1669_ = l_Lean_Syntax_isNone(v___x_1668_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1670_; uint8_t v___x_1671_; 
v___x_1670_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1668_);
v___x_1671_ = l_Lean_Syntax_matchesNull(v___x_1668_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_dec(v___x_1668_);
v___x_1672_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1673_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1672_, v_a_1236_, v_a_1237_);
lean_dec(v_stx_1235_);
return v___x_1673_;
}
else
{
lean_object* v_doc_x3f_1674_; lean_object* v___x_1675_; 
v_doc_x3f_1674_ = l_Lean_Syntax_getArg(v___x_1668_, v___x_1284_);
lean_dec(v___x_1668_);
v___x_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1675_, 0, v_doc_x3f_1674_);
v_doc_x3f_1656_ = v___x_1675_;
v___y_1657_ = v_a_1236_;
v___y_1658_ = v_a_1237_;
goto v___jp_1655_;
}
}
else
{
lean_object* v___x_1676_; 
lean_dec(v___x_1668_);
v___x_1676_ = lean_box(0);
v_doc_x3f_1656_ = v___x_1676_;
v___y_1657_ = v_a_1236_;
v___y_1658_ = v_a_1237_;
goto v___jp_1655_;
}
v___jp_1285_:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
lean_inc_ref_n(v___y_1298_, 2);
v___x_1307_ = l_Array_append___redArg(v___y_1298_, v___y_1306_);
lean_dec_ref(v___y_1306_);
lean_inc_n(v___y_1302_, 8);
lean_inc_n(v___y_1304_, 41);
v___x_1308_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1308_, 0, v___y_1304_);
lean_ctor_set(v___x_1308_, 1, v___y_1302_);
lean_ctor_set(v___x_1308_, 2, v___x_1307_);
v___x_1309_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__16));
lean_inc_ref_n(v___y_1296_, 9);
lean_inc_ref_n(v___y_1287_, 13);
lean_inc_ref_n(v___y_1290_, 13);
v___x_1310_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1309_);
v___x_1311_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__17));
v___x_1312_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1312_, 0, v___y_1304_);
lean_ctor_set(v___x_1312_, 1, v___x_1311_);
v___x_1313_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__40));
v___x_1314_ = l_Lean_Syntax_SepArray_ofElems(v___x_1313_, v___y_1305_);
lean_dec_ref(v___y_1305_);
v___x_1315_ = l_Array_append___redArg(v___y_1298_, v___x_1314_);
lean_dec_ref(v___x_1314_);
v___x_1316_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1316_, 0, v___y_1304_);
lean_ctor_set(v___x_1316_, 1, v___y_1302_);
lean_ctor_set(v___x_1316_, 2, v___x_1315_);
v___x_1317_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__18));
v___x_1318_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___y_1304_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v___x_1319_ = l_Lean_Syntax_node3(v___y_1304_, v___x_1310_, v___x_1312_, v___x_1316_, v___x_1318_);
v___x_1320_ = l_Lean_Syntax_node1(v___y_1304_, v___y_1302_, v___x_1319_);
lean_inc_n(v___y_1286_, 21);
v___x_1321_ = l_Lean_Syntax_node7(v___y_1304_, v___y_1303_, v___x_1308_, v___x_1320_, v___y_1286_, v___y_1286_, v___y_1286_, v___y_1286_, v___y_1286_);
v___x_1322_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__5));
lean_inc_ref_n(v___y_1299_, 3);
v___x_1323_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1299_, v___x_1322_);
v___x_1324_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__6));
v___x_1325_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___y_1304_);
lean_ctor_set(v___x_1325_, 1, v___x_1324_);
v___x_1326_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__7));
v___x_1327_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1299_, v___x_1326_);
v___x_1328_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__4, &l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__4_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__4);
v___x_1329_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__5));
lean_inc_n(v___y_1297_, 3);
lean_inc_n(v___y_1295_, 3);
v___x_1330_ = l_Lean_addMacroScope(v___y_1295_, v___x_1329_, v___y_1297_);
lean_inc_n(v___y_1293_, 4);
v___x_1331_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1331_, 0, v___y_1304_);
lean_ctor_set(v___x_1331_, 1, v___x_1328_);
lean_ctor_set(v___x_1331_, 2, v___x_1330_);
lean_ctor_set(v___x_1331_, 3, v___y_1293_);
v___x_1332_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1327_, v___x_1331_, v___y_1286_);
v___x_1333_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__9));
v___x_1334_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1299_, v___x_1333_);
v___x_1335_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__11));
v___x_1336_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1335_);
v___x_1337_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__12));
v___x_1338_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___y_1304_);
lean_ctor_set(v___x_1338_, 1, v___x_1337_);
v___x_1339_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__7, &l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__7_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__7);
v___x_1340_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__8));
v___x_1341_ = l_Lean_addMacroScope(v___y_1295_, v___x_1340_, v___y_1297_);
v___x_1342_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__10));
v___x_1343_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__11));
v___x_1344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
lean_ctor_set(v___x_1344_, 1, v___y_1293_);
v___x_1345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1342_);
lean_ctor_set(v___x_1345_, 1, v___x_1344_);
v___x_1346_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1346_, 0, v___y_1304_);
lean_ctor_set(v___x_1346_, 1, v___x_1339_);
lean_ctor_set(v___x_1346_, 2, v___x_1341_);
lean_ctor_set(v___x_1346_, 3, v___x_1345_);
v___x_1347_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1336_, v___x_1338_, v___x_1346_);
v___x_1348_ = l_Lean_Syntax_node1(v___y_1304_, v___y_1302_, v___x_1347_);
v___x_1349_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1334_, v___y_1286_, v___x_1348_);
v___x_1350_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__39));
v___x_1351_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___y_1304_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
v___x_1352_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__31));
v___x_1353_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1352_);
v___x_1354_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__32));
v___x_1355_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___y_1304_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
v___x_1356_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__31));
v___x_1357_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1356_);
v___x_1358_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__33));
v___x_1359_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1358_);
v___x_1360_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__34));
v___x_1361_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1360_);
v___x_1362_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__13, &l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__13_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__13);
v___x_1363_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__14));
v___x_1364_ = l_Lean_addMacroScope(v___y_1295_, v___x_1363_, v___y_1297_);
v___x_1365_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1365_, 0, v___y_1304_);
lean_ctor_set(v___x_1365_, 1, v___x_1362_);
lean_ctor_set(v___x_1365_, 2, v___x_1364_);
lean_ctor_set(v___x_1365_, 3, v___y_1293_);
lean_inc(v___x_1361_);
v___x_1366_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1361_, v___x_1365_, v___y_1286_);
v___x_1367_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__38));
v___x_1368_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1367_);
v___x_1369_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__9));
v___x_1370_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__10));
v___x_1371_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1371_, 0, v___y_1304_);
lean_ctor_set(v___x_1371_, 1, v___x_1370_);
v___x_1372_ = l_Lean_Syntax_node1(v___y_1304_, v___x_1369_, v___x_1371_);
lean_inc_ref_n(v___x_1351_, 2);
lean_inc(v___x_1368_);
v___x_1373_ = l_Lean_Syntax_node3(v___y_1304_, v___x_1368_, v___x_1351_, v___y_1286_, v___x_1372_);
v___x_1374_ = l_Lean_Syntax_node3(v___y_1304_, v___y_1302_, v___y_1286_, v___y_1286_, v___x_1373_);
lean_inc(v___x_1359_);
v___x_1375_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1359_, v___x_1366_, v___x_1374_);
v___x_1376_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1376_, 0, v___y_1304_);
lean_ctor_set(v___x_1376_, 1, v___x_1313_);
v___x_1377_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__16, &l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__16_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__16);
v___x_1378_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__17));
v___x_1379_ = l_Lean_addMacroScope(v___y_1295_, v___x_1378_, v___y_1297_);
v___x_1380_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1380_, 0, v___y_1304_);
lean_ctor_set(v___x_1380_, 1, v___x_1377_);
lean_ctor_set(v___x_1380_, 2, v___x_1379_);
lean_ctor_set(v___x_1380_, 3, v___y_1293_);
v___x_1381_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1361_, v___x_1380_, v___y_1286_);
v___x_1382_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__18));
v___x_1383_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1382_);
v___x_1384_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___y_1304_);
lean_ctor_set(v___x_1384_, 1, v___x_1382_);
v___x_1385_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__19));
v___x_1386_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1385_);
v___x_1387_ = l_Lean_Syntax_node1(v___y_1304_, v___y_1302_, v___y_1301_);
v___x_1388_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__20));
v___x_1389_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___y_1304_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = l_Lean_Syntax_node4(v___y_1304_, v___x_1386_, v___x_1387_, v___y_1286_, v___x_1389_, v___y_1289_);
v___x_1391_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1383_, v___x_1384_, v___x_1390_);
v___x_1392_ = l_Lean_Syntax_node3(v___y_1304_, v___x_1368_, v___x_1351_, v___y_1286_, v___x_1391_);
v___x_1393_ = l_Lean_Syntax_node3(v___y_1304_, v___y_1302_, v___y_1286_, v___y_1286_, v___x_1392_);
v___x_1394_ = l_Lean_Syntax_node2(v___y_1304_, v___x_1359_, v___x_1381_, v___x_1393_);
v___x_1395_ = l_Lean_Syntax_node3(v___y_1304_, v___y_1302_, v___x_1375_, v___x_1376_, v___x_1394_);
v___x_1396_ = l_Lean_Syntax_node1(v___y_1304_, v___x_1357_, v___x_1395_);
v___x_1397_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__50));
v___x_1398_ = l_Lean_Name_mkStr4(v___y_1290_, v___y_1287_, v___y_1296_, v___x_1397_);
v___x_1399_ = l_Lean_Syntax_node1(v___y_1304_, v___x_1398_, v___y_1286_);
v___x_1400_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__51));
v___x_1401_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1401_, 0, v___y_1304_);
lean_ctor_set(v___x_1401_, 1, v___x_1400_);
v___x_1402_ = l_Lean_Syntax_node6(v___y_1304_, v___x_1353_, v___x_1355_, v___y_1286_, v___x_1396_, v___x_1399_, v___y_1286_, v___x_1401_);
lean_inc(v___y_1292_);
v___x_1403_ = l_Lean_Syntax_node2(v___y_1304_, v___y_1292_, v___y_1286_, v___y_1286_);
if (lean_obj_tag(v___y_1291_) == 1)
{
lean_object* v_val_1404_; lean_object* v___x_1405_; 
v_val_1404_ = lean_ctor_get(v___y_1291_, 0);
lean_inc(v_val_1404_);
lean_dec_ref_known(v___y_1291_, 1);
v___x_1405_ = l_Array_mkArray1___redArg(v_val_1404_);
v___y_1239_ = v___y_1286_;
v___y_1240_ = v___x_1323_;
v___y_1241_ = v___x_1332_;
v___y_1242_ = v___x_1321_;
v___y_1243_ = v___y_1288_;
v___y_1244_ = v___x_1402_;
v___y_1245_ = v___y_1294_;
v___y_1246_ = v___x_1403_;
v___y_1247_ = v___x_1325_;
v___y_1248_ = v___x_1349_;
v___y_1249_ = v___y_1298_;
v___y_1250_ = v___y_1300_;
v___y_1251_ = v___y_1302_;
v___y_1252_ = v___x_1351_;
v___y_1253_ = v___y_1304_;
v___y_1254_ = v___x_1405_;
goto v___jp_1238_;
}
else
{
lean_object* v___x_1406_; 
lean_dec(v___y_1291_);
v___x_1406_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
v___y_1239_ = v___y_1286_;
v___y_1240_ = v___x_1323_;
v___y_1241_ = v___x_1332_;
v___y_1242_ = v___x_1321_;
v___y_1243_ = v___y_1288_;
v___y_1244_ = v___x_1402_;
v___y_1245_ = v___y_1294_;
v___y_1246_ = v___x_1403_;
v___y_1247_ = v___x_1325_;
v___y_1248_ = v___x_1349_;
v___y_1249_ = v___y_1298_;
v___y_1250_ = v___y_1300_;
v___y_1251_ = v___y_1302_;
v___y_1252_ = v___x_1351_;
v___y_1253_ = v___y_1304_;
v___y_1254_ = v___x_1406_;
goto v___jp_1238_;
}
}
v___jp_1407_:
{
lean_object* v_methods_1423_; lean_object* v_quotContext_1424_; lean_object* v_currMacroScope_1425_; lean_object* v_currRecDepth_1426_; lean_object* v_maxRecDepth_1427_; lean_object* v_ref_1428_; lean_object* v_ref_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v_methods_1423_ = lean_ctor_get(v___y_1421_, 0);
v_quotContext_1424_ = lean_ctor_get(v___y_1421_, 1);
v_currMacroScope_1425_ = lean_ctor_get(v___y_1421_, 2);
v_currRecDepth_1426_ = lean_ctor_get(v___y_1421_, 3);
v_maxRecDepth_1427_ = lean_ctor_get(v___y_1421_, 4);
v_ref_1428_ = lean_ctor_get(v___y_1421_, 5);
v_ref_1429_ = l_Lean_replaceRef(v___y_1409_, v_ref_1428_);
lean_dec(v___y_1409_);
lean_inc(v_ref_1429_);
lean_inc(v_maxRecDepth_1427_);
lean_inc(v_currRecDepth_1426_);
lean_inc(v_currMacroScope_1425_);
lean_inc(v_quotContext_1424_);
lean_inc(v_methods_1423_);
v___x_1430_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1430_, 0, v_methods_1423_);
lean_ctor_set(v___x_1430_, 1, v_quotContext_1424_);
lean_ctor_set(v___x_1430_, 2, v_currMacroScope_1425_);
lean_ctor_set(v___x_1430_, 3, v_currRecDepth_1426_);
lean_ctor_set(v___x_1430_, 4, v_maxRecDepth_1427_);
lean_ctor_set(v___x_1430_, 5, v_ref_1429_);
v___x_1431_ = l_Lake_DSL_expandOptSimpleBinder(v___y_1413_, v___x_1430_, v___y_1422_);
lean_dec_ref_known(v___x_1430_, 6);
if (lean_ptr_tag(v___x_1431_) == 0)
{
lean_object* v_a_1432_; lean_object* v_a_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
lean_inc(v_a_1432_);
v_a_1433_ = lean_ctor_get(v___x_1431_, 1);
lean_inc(v_a_1433_);
lean_dec_ref_known(v___x_1431_, 2);
v___x_1434_ = l_Lean_SourceInfo_fromRef(v_ref_1429_, v___y_1408_);
lean_dec(v_ref_1429_);
v___x_1435_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__10));
v___x_1436_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__52));
lean_inc_ref_n(v___y_1411_, 5);
lean_inc_ref_n(v___y_1416_, 5);
v___x_1437_ = l_Lean_Name_mkStr4(v___y_1416_, v___y_1411_, v___x_1435_, v___x_1436_);
v___x_1438_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__53));
v___x_1439_ = l_Lean_Name_mkStr4(v___y_1416_, v___y_1411_, v___x_1435_, v___x_1438_);
v___x_1440_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3));
v___x_1441_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4);
lean_inc_n(v___x_1434_, 5);
v___x_1442_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1434_);
lean_ctor_set(v___x_1442_, 1, v___x_1440_);
lean_ctor_set(v___x_1442_, 2, v___x_1441_);
lean_inc_ref_n(v___x_1442_, 2);
v___x_1443_ = l_Lean_Syntax_node1(v___x_1434_, v___x_1439_, v___x_1442_);
v___x_1444_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__54));
v___x_1445_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__55));
v___x_1446_ = l_Lean_Name_mkStr4(v___y_1416_, v___y_1411_, v___x_1444_, v___x_1445_);
v___x_1447_ = lean_obj_once(&l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__22, &l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__22_once, _init_l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__22);
v___x_1448_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__24));
lean_inc(v_currMacroScope_1425_);
lean_inc(v_quotContext_1424_);
v___x_1449_ = l_Lean_addMacroScope(v_quotContext_1424_, v___x_1448_, v_currMacroScope_1425_);
v___x_1450_ = lean_box(0);
v___x_1451_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1434_);
lean_ctor_set(v___x_1451_, 1, v___x_1447_);
lean_ctor_set(v___x_1451_, 2, v___x_1449_);
lean_ctor_set(v___x_1451_, 3, v___x_1450_);
v___x_1452_ = l_Lean_Syntax_node2(v___x_1434_, v___x_1446_, v___x_1451_, v___x_1442_);
v___x_1453_ = l_Lean_Syntax_node2(v___x_1434_, v___x_1437_, v___x_1443_, v___x_1452_);
v___x_1454_ = lean_mk_empty_array_with_capacity(v___y_1410_);
v___x_1455_ = lean_array_push(v___x_1454_, v___x_1453_);
v___x_1456_ = l_Lake_DSL_expandAttrs(v___y_1419_);
v___x_1457_ = l_Array_append___redArg(v___x_1455_, v___x_1456_);
lean_dec_ref(v___x_1456_);
v___x_1458_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__0));
lean_inc_ref_n(v___y_1412_, 2);
v___x_1459_ = l_Lean_Name_mkStr4(v___y_1416_, v___y_1411_, v___y_1412_, v___x_1458_);
v___x_1460_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__1));
v___x_1461_ = l_Lean_Name_mkStr4(v___y_1416_, v___y_1411_, v___y_1412_, v___x_1460_);
if (lean_obj_tag(v___y_1417_) == 1)
{
lean_object* v_val_1462_; lean_object* v___x_1463_; 
v_val_1462_ = lean_ctor_get(v___y_1417_, 0);
lean_inc(v_val_1462_);
lean_dec_ref_known(v___y_1417_, 1);
v___x_1463_ = l_Array_mkArray1___redArg(v_val_1462_);
lean_inc(v_currMacroScope_1425_);
lean_inc(v_quotContext_1424_);
v___y_1286_ = v___x_1442_;
v___y_1287_ = v___y_1411_;
v___y_1288_ = v___y_1415_;
v___y_1289_ = v___y_1414_;
v___y_1290_ = v___y_1416_;
v___y_1291_ = v_wds_x3f_1420_;
v___y_1292_ = v___y_1418_;
v___y_1293_ = v___x_1450_;
v___y_1294_ = v___x_1459_;
v___y_1295_ = v_quotContext_1424_;
v___y_1296_ = v___x_1435_;
v___y_1297_ = v_currMacroScope_1425_;
v___y_1298_ = v___x_1441_;
v___y_1299_ = v___y_1412_;
v___y_1300_ = v_a_1433_;
v___y_1301_ = v_a_1432_;
v___y_1302_ = v___x_1440_;
v___y_1303_ = v___x_1461_;
v___y_1304_ = v___x_1434_;
v___y_1305_ = v___x_1457_;
v___y_1306_ = v___x_1463_;
goto v___jp_1285_;
}
else
{
lean_object* v___x_1464_; 
lean_dec(v___y_1417_);
v___x_1464_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
lean_inc(v_currMacroScope_1425_);
lean_inc(v_quotContext_1424_);
v___y_1286_ = v___x_1442_;
v___y_1287_ = v___y_1411_;
v___y_1288_ = v___y_1415_;
v___y_1289_ = v___y_1414_;
v___y_1290_ = v___y_1416_;
v___y_1291_ = v_wds_x3f_1420_;
v___y_1292_ = v___y_1418_;
v___y_1293_ = v___x_1450_;
v___y_1294_ = v___x_1459_;
v___y_1295_ = v_quotContext_1424_;
v___y_1296_ = v___x_1435_;
v___y_1297_ = v_currMacroScope_1425_;
v___y_1298_ = v___x_1441_;
v___y_1299_ = v___y_1412_;
v___y_1300_ = v_a_1433_;
v___y_1301_ = v_a_1432_;
v___y_1302_ = v___x_1440_;
v___y_1303_ = v___x_1461_;
v___y_1304_ = v___x_1434_;
v___y_1305_ = v___x_1457_;
v___y_1306_ = v___x_1464_;
goto v___jp_1285_;
}
}
else
{
lean_object* v_a_1465_; lean_object* v_a_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1473_; 
lean_dec(v_ref_1429_);
lean_dec(v_wds_x3f_1420_);
lean_dec(v___y_1419_);
lean_dec(v___y_1417_);
lean_dec(v___y_1414_);
v_a_1465_ = lean_ctor_get(v___x_1431_, 0);
v_a_1466_ = lean_ctor_get(v___x_1431_, 1);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1468_ = v___x_1431_;
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_a_1466_);
lean_inc(v_a_1465_);
lean_dec(v___x_1431_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1471_; 
if (v_isShared_1469_ == 0)
{
v___x_1471_ = v___x_1468_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v_a_1465_);
lean_ctor_set(v_reuseFailAlloc_1472_, 1, v_a_1466_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
}
v___jp_1474_:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_inc_ref_n(v___y_1484_, 2);
v___x_1489_ = l_Array_append___redArg(v___y_1484_, v___y_1488_);
lean_dec_ref(v___y_1488_);
lean_inc_n(v___y_1478_, 2);
lean_inc_n(v___y_1487_, 6);
v___x_1490_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1490_, 0, v___y_1487_);
lean_ctor_set(v___x_1490_, 1, v___y_1478_);
lean_ctor_set(v___x_1490_, 2, v___x_1489_);
v___x_1491_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16));
v___x_1492_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__26));
lean_inc_ref_n(v___y_1481_, 2);
lean_inc_ref_n(v___y_1475_, 2);
v___x_1493_ = l_Lean_Name_mkStr4(v___y_1475_, v___y_1481_, v___x_1491_, v___x_1492_);
v___x_1494_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__39));
v___x_1495_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1495_, 0, v___y_1487_);
lean_ctor_set(v___x_1495_, 1, v___x_1494_);
lean_inc_ref(v___y_1476_);
v___x_1496_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___y_1487_);
lean_ctor_set(v___x_1496_, 1, v___y_1476_);
lean_inc(v___y_1485_);
v___x_1497_ = l_Lean_Syntax_node2(v___y_1487_, v___y_1485_, v___x_1496_, v___y_1477_);
v___x_1498_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__27));
v___x_1499_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__28));
v___x_1500_ = l_Lean_Name_mkStr4(v___y_1475_, v___y_1481_, v___x_1498_, v___x_1499_);
v___x_1501_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1501_, 0, v___y_1487_);
lean_ctor_set(v___x_1501_, 1, v___y_1478_);
lean_ctor_set(v___x_1501_, 2, v___y_1484_);
lean_inc_ref(v___x_1501_);
v___x_1502_ = l_Lean_Syntax_node2(v___y_1487_, v___x_1500_, v___x_1501_, v___x_1501_);
if (lean_obj_tag(v___y_1480_) == 1)
{
lean_object* v_val_1503_; lean_object* v___x_1504_; 
v_val_1503_ = lean_ctor_get(v___y_1480_, 0);
lean_inc(v_val_1503_);
lean_dec_ref_known(v___y_1480_, 1);
v___x_1504_ = l_Array_mkArray1___redArg(v_val_1503_);
v___y_1263_ = v___x_1502_;
v___y_1264_ = v___y_1482_;
v___y_1265_ = v___y_1483_;
v___y_1266_ = v___x_1493_;
v___y_1267_ = v___y_1478_;
v___y_1268_ = v___y_1484_;
v___y_1269_ = v___y_1486_;
v___y_1270_ = v___y_1479_;
v___y_1271_ = v___x_1497_;
v___y_1272_ = v___x_1495_;
v___y_1273_ = v___x_1490_;
v___y_1274_ = v___y_1487_;
v___y_1275_ = v___x_1504_;
goto v___jp_1262_;
}
else
{
lean_object* v___x_1505_; 
lean_dec(v___y_1480_);
v___x_1505_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
v___y_1263_ = v___x_1502_;
v___y_1264_ = v___y_1482_;
v___y_1265_ = v___y_1483_;
v___y_1266_ = v___x_1493_;
v___y_1267_ = v___y_1478_;
v___y_1268_ = v___y_1484_;
v___y_1269_ = v___y_1486_;
v___y_1270_ = v___y_1479_;
v___y_1271_ = v___x_1497_;
v___y_1272_ = v___x_1495_;
v___y_1273_ = v___x_1490_;
v___y_1274_ = v___y_1487_;
v___y_1275_ = v___x_1505_;
goto v___jp_1262_;
}
}
v___jp_1506_:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
lean_inc_ref(v___y_1516_);
v___x_1521_ = l_Array_append___redArg(v___y_1516_, v___y_1520_);
lean_dec_ref(v___y_1520_);
lean_inc(v___y_1511_);
lean_inc(v___y_1519_);
v___x_1522_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1522_, 0, v___y_1519_);
lean_ctor_set(v___x_1522_, 1, v___y_1511_);
lean_ctor_set(v___x_1522_, 2, v___x_1521_);
v___x_1523_ = l_Lean_SourceInfo_fromRef(v___y_1510_, v___x_1281_);
lean_dec(v___y_1510_);
v___x_1524_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__23));
v___x_1525_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1523_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
if (lean_obj_tag(v___y_1518_) == 1)
{
lean_object* v_val_1526_; lean_object* v___x_1527_; 
v_val_1526_ = lean_ctor_get(v___y_1518_, 0);
lean_inc(v_val_1526_);
lean_dec_ref_known(v___y_1518_, 1);
v___x_1527_ = l_Array_mkArray1___redArg(v_val_1526_);
v___y_1475_ = v___y_1507_;
v___y_1476_ = v___y_1508_;
v___y_1477_ = v___y_1509_;
v___y_1478_ = v___y_1511_;
v___y_1479_ = v___y_1512_;
v___y_1480_ = v___y_1513_;
v___y_1481_ = v___y_1514_;
v___y_1482_ = v___y_1515_;
v___y_1483_ = v___x_1525_;
v___y_1484_ = v___y_1516_;
v___y_1485_ = v___y_1517_;
v___y_1486_ = v___x_1522_;
v___y_1487_ = v___y_1519_;
v___y_1488_ = v___x_1527_;
goto v___jp_1474_;
}
else
{
lean_object* v___x_1528_; 
lean_dec(v___y_1518_);
v___x_1528_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
v___y_1475_ = v___y_1507_;
v___y_1476_ = v___y_1508_;
v___y_1477_ = v___y_1509_;
v___y_1478_ = v___y_1511_;
v___y_1479_ = v___y_1512_;
v___y_1480_ = v___y_1513_;
v___y_1481_ = v___y_1514_;
v___y_1482_ = v___y_1515_;
v___y_1483_ = v___x_1525_;
v___y_1484_ = v___y_1516_;
v___y_1485_ = v___y_1517_;
v___y_1486_ = v___x_1522_;
v___y_1487_ = v___y_1519_;
v___y_1488_ = v___x_1528_;
goto v___jp_1474_;
}
}
v___jp_1529_:
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
lean_inc_ref(v___y_1539_);
v___x_1544_ = l_Array_append___redArg(v___y_1539_, v___y_1543_);
lean_dec_ref(v___y_1543_);
lean_inc(v___y_1534_);
lean_inc(v___y_1542_);
v___x_1545_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1545_, 0, v___y_1542_);
lean_ctor_set(v___x_1545_, 1, v___y_1534_);
lean_ctor_set(v___x_1545_, 2, v___x_1544_);
if (lean_obj_tag(v___y_1536_) == 1)
{
lean_object* v_val_1546_; lean_object* v___x_1547_; 
v_val_1546_ = lean_ctor_get(v___y_1536_, 0);
lean_inc(v_val_1546_);
lean_dec_ref_known(v___y_1536_, 1);
v___x_1547_ = l_Array_mkArray1___redArg(v_val_1546_);
v___y_1507_ = v___y_1530_;
v___y_1508_ = v___y_1531_;
v___y_1509_ = v___y_1532_;
v___y_1510_ = v___y_1533_;
v___y_1511_ = v___y_1534_;
v___y_1512_ = v___y_1535_;
v___y_1513_ = v___y_1537_;
v___y_1514_ = v___y_1538_;
v___y_1515_ = v___x_1545_;
v___y_1516_ = v___y_1539_;
v___y_1517_ = v___y_1540_;
v___y_1518_ = v___y_1541_;
v___y_1519_ = v___y_1542_;
v___y_1520_ = v___x_1547_;
goto v___jp_1506_;
}
else
{
lean_object* v___x_1548_; 
lean_dec(v___y_1536_);
v___x_1548_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
v___y_1507_ = v___y_1530_;
v___y_1508_ = v___y_1531_;
v___y_1509_ = v___y_1532_;
v___y_1510_ = v___y_1533_;
v___y_1511_ = v___y_1534_;
v___y_1512_ = v___y_1535_;
v___y_1513_ = v___y_1537_;
v___y_1514_ = v___y_1538_;
v___y_1515_ = v___x_1545_;
v___y_1516_ = v___y_1539_;
v___y_1517_ = v___y_1540_;
v___y_1518_ = v___y_1541_;
v___y_1519_ = v___y_1542_;
v___y_1520_ = v___x_1548_;
goto v___jp_1506_;
}
}
v___jp_1549_:
{
lean_object* v_ref_1562_; uint8_t v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v_ref_1562_ = lean_ctor_get(v___y_1560_, 5);
v___x_1563_ = 0;
v___x_1564_ = l_Lean_SourceInfo_fromRef(v_ref_1562_, v___x_1563_);
v___x_1565_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__3));
v___x_1566_ = lean_obj_once(&l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4, &l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4_once, _init_l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__4);
if (lean_obj_tag(v___y_1557_) == 1)
{
lean_object* v_val_1567_; lean_object* v___x_1568_; 
v_val_1567_ = lean_ctor_get(v___y_1557_, 0);
lean_inc(v_val_1567_);
lean_dec_ref_known(v___y_1557_, 1);
v___x_1568_ = l_Array_mkArray1___redArg(v_val_1567_);
v___y_1530_ = v___y_1552_;
v___y_1531_ = v___y_1551_;
v___y_1532_ = v___y_1553_;
v___y_1533_ = v___y_1554_;
v___y_1534_ = v___x_1565_;
v___y_1535_ = v___y_1561_;
v___y_1536_ = v___y_1558_;
v___y_1537_ = v_wds_x3f_1559_;
v___y_1538_ = v___y_1550_;
v___y_1539_ = v___x_1566_;
v___y_1540_ = v___y_1555_;
v___y_1541_ = v___y_1556_;
v___y_1542_ = v___x_1564_;
v___y_1543_ = v___x_1568_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1569_; 
lean_dec(v___y_1557_);
v___x_1569_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___closed__30));
v___y_1530_ = v___y_1552_;
v___y_1531_ = v___y_1551_;
v___y_1532_ = v___y_1553_;
v___y_1533_ = v___y_1554_;
v___y_1534_ = v___x_1565_;
v___y_1535_ = v___y_1561_;
v___y_1536_ = v___y_1558_;
v___y_1537_ = v_wds_x3f_1559_;
v___y_1538_ = v___y_1550_;
v___y_1539_ = v___x_1566_;
v___y_1540_ = v___y_1555_;
v___y_1541_ = v___y_1556_;
v___y_1542_ = v___x_1564_;
v___y_1543_ = v___x_1569_;
goto v___jp_1529_;
}
}
v___jp_1570_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v___x_1580_ = lean_unsigned_to_nat(4u);
v___x_1581_ = l_Lean_Syntax_getArg(v_stx_1235_, v___x_1580_);
v___x_1582_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__26));
lean_inc(v___x_1581_);
v___x_1583_ = l_Lean_Syntax_isOfKind(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v___x_1584_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14));
v___x_1585_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15));
v___x_1586_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__16));
v___x_1587_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__27));
lean_inc(v___x_1581_);
v___x_1588_ = l_Lean_Syntax_isOfKind(v___x_1581_, v___x_1587_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
lean_dec(v___x_1581_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1589_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1590_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1589_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1590_;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; 
v___x_1591_ = l_Lean_Syntax_getArg(v___x_1581_, v___y_1576_);
v___x_1592_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__28));
lean_inc(v___x_1591_);
v___x_1593_ = l_Lean_Syntax_isOfKind(v___x_1591_, v___x_1592_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; 
lean_dec(v___x_1591_);
lean_dec(v___x_1581_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1594_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1595_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1594_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1595_;
}
else
{
lean_object* v___x_1596_; uint8_t v___x_1597_; 
v___x_1596_ = l_Lean_Syntax_getArg(v___x_1591_, v___x_1284_);
v___x_1597_ = l_Lean_Syntax_matchesNull(v___x_1596_, v___x_1284_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
lean_dec(v___x_1591_);
lean_dec(v___x_1581_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1598_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1599_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1598_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1599_;
}
else
{
lean_object* v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = l_Lean_Syntax_getArg(v___x_1591_, v___y_1572_);
lean_dec(v___x_1591_);
v___x_1601_ = l_Lean_Syntax_matchesNull(v___x_1600_, v___x_1284_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; lean_object* v___x_1603_; 
lean_dec(v___x_1581_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1602_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1603_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1602_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1603_;
}
else
{
lean_object* v___x_1604_; lean_object* v___x_1605_; uint8_t v___x_1606_; 
v___x_1604_ = l_Lean_Syntax_getArg(v___x_1581_, v___y_1572_);
v___x_1605_ = l_Lean_Syntax_getArg(v___x_1581_, v___y_1573_);
lean_dec(v___x_1581_);
v___x_1606_ = l_Lean_Syntax_isNone(v___x_1605_);
if (v___x_1606_ == 0)
{
uint8_t v___x_1607_; 
lean_inc(v___x_1605_);
v___x_1607_ = l_Lean_Syntax_matchesNull(v___x_1605_, v___y_1572_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1609_; 
lean_dec(v___x_1605_);
lean_dec(v___x_1604_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1608_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1609_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1608_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1609_;
}
else
{
lean_object* v_wds_x3f_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
v_wds_x3f_1610_ = l_Lean_Syntax_getArg(v___x_1605_, v___x_1284_);
lean_dec(v___x_1605_);
v___x_1611_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34));
lean_inc(v_wds_x3f_1610_);
v___x_1612_ = l_Lean_Syntax_isOfKind(v_wds_x3f_1610_, v___x_1611_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; lean_object* v___x_1614_; 
lean_dec(v_wds_x3f_1610_);
lean_dec(v___x_1604_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1613_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1614_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1613_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1614_;
}
else
{
lean_object* v___x_1615_; 
lean_dec(v_stx_1235_);
v___x_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1615_, 0, v_wds_x3f_1610_);
v___y_1408_ = v___x_1583_;
v___y_1409_ = v___y_1571_;
v___y_1410_ = v___y_1572_;
v___y_1411_ = v___x_1585_;
v___y_1412_ = v___x_1586_;
v___y_1413_ = v_pkg_x3f_1577_;
v___y_1414_ = v___x_1604_;
v___y_1415_ = v___x_1587_;
v___y_1416_ = v___x_1584_;
v___y_1417_ = v___y_1575_;
v___y_1418_ = v___x_1592_;
v___y_1419_ = v___y_1574_;
v_wds_x3f_1420_ = v___x_1615_;
v___y_1421_ = v___y_1578_;
v___y_1422_ = v___y_1579_;
goto v___jp_1407_;
}
}
}
else
{
lean_object* v___x_1616_; 
lean_dec(v___x_1605_);
lean_dec(v_stx_1235_);
v___x_1616_ = lean_box(0);
v___y_1408_ = v___x_1583_;
v___y_1409_ = v___y_1571_;
v___y_1410_ = v___y_1572_;
v___y_1411_ = v___x_1585_;
v___y_1412_ = v___x_1586_;
v___y_1413_ = v_pkg_x3f_1577_;
v___y_1414_ = v___x_1604_;
v___y_1415_ = v___x_1587_;
v___y_1416_ = v___x_1584_;
v___y_1417_ = v___y_1575_;
v___y_1418_ = v___x_1592_;
v___y_1419_ = v___y_1574_;
v_wds_x3f_1420_ = v___x_1616_;
v___y_1421_ = v___y_1578_;
v___y_1422_ = v___y_1579_;
goto v___jp_1407_;
}
}
}
}
}
}
else
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; uint8_t v___x_1622_; 
v___x_1617_ = l_Lean_Syntax_getArg(v___x_1581_, v___x_1284_);
v___x_1618_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__14));
v___x_1619_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__15));
v___x_1620_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__29));
v___x_1621_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__30));
lean_inc(v___x_1617_);
v___x_1622_ = l_Lean_Syntax_isOfKind(v___x_1617_, v___x_1621_);
if (v___x_1622_ == 0)
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_dec(v___x_1617_);
lean_dec(v___x_1581_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1623_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1624_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1623_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1624_;
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1625_ = l_Lean_Syntax_getArg(v___x_1617_, v___y_1572_);
lean_dec(v___x_1617_);
v___x_1626_ = l_Lean_Syntax_getArg(v___x_1581_, v___y_1572_);
lean_dec(v___x_1581_);
v___x_1627_ = l_Lean_Syntax_isNone(v___x_1626_);
if (v___x_1627_ == 0)
{
uint8_t v___x_1628_; 
lean_inc(v___x_1626_);
v___x_1628_ = l_Lean_Syntax_matchesNull(v___x_1626_, v___y_1572_);
if (v___x_1628_ == 0)
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
lean_dec(v___x_1626_);
lean_dec(v___x_1625_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1629_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1630_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1629_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1630_;
}
else
{
lean_object* v_wds_x3f_1631_; lean_object* v___x_1632_; uint8_t v___x_1633_; 
v_wds_x3f_1631_ = l_Lean_Syntax_getArg(v___x_1626_, v___x_1284_);
lean_dec(v___x_1626_);
v___x_1632_ = ((lean_object*)(l_Lake_DSL_mkConfigDef___at___00__private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand_spec__1___closed__34));
lean_inc(v_wds_x3f_1631_);
v___x_1633_ = l_Lean_Syntax_isOfKind(v_wds_x3f_1631_, v___x_1632_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
lean_dec(v_wds_x3f_1631_);
lean_dec(v___x_1625_);
lean_dec(v_pkg_x3f_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1571_);
v___x_1634_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1635_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1634_, v___y_1578_, v___y_1579_);
lean_dec(v_stx_1235_);
return v___x_1635_;
}
else
{
lean_object* v___x_1636_; 
lean_dec(v_stx_1235_);
v___x_1636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1636_, 0, v_wds_x3f_1631_);
v___y_1550_ = v___x_1619_;
v___y_1551_ = v___x_1620_;
v___y_1552_ = v___x_1618_;
v___y_1553_ = v___x_1625_;
v___y_1554_ = v___y_1571_;
v___y_1555_ = v___x_1621_;
v___y_1556_ = v_pkg_x3f_1577_;
v___y_1557_ = v___y_1575_;
v___y_1558_ = v___y_1574_;
v_wds_x3f_1559_ = v___x_1636_;
v___y_1560_ = v___y_1578_;
v___y_1561_ = v___y_1579_;
goto v___jp_1549_;
}
}
}
else
{
lean_object* v___x_1637_; 
lean_dec(v___x_1626_);
lean_dec(v_stx_1235_);
v___x_1637_ = lean_box(0);
v___y_1550_ = v___x_1619_;
v___y_1551_ = v___x_1620_;
v___y_1552_ = v___x_1618_;
v___y_1553_ = v___x_1625_;
v___y_1554_ = v___y_1571_;
v___y_1555_ = v___x_1621_;
v___y_1556_ = v_pkg_x3f_1577_;
v___y_1557_ = v___y_1575_;
v___y_1558_ = v___y_1574_;
v_wds_x3f_1559_ = v___x_1637_;
v___y_1560_ = v___y_1578_;
v___y_1561_ = v___y_1579_;
goto v___jp_1549_;
}
}
}
}
v___jp_1638_:
{
lean_object* v___x_1644_; lean_object* v_kw_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1644_ = lean_unsigned_to_nat(2u);
v_kw_1645_ = l_Lean_Syntax_getArg(v_stx_1235_, v___x_1644_);
v___x_1646_ = lean_unsigned_to_nat(3u);
v___x_1647_ = l_Lean_Syntax_getArg(v_stx_1235_, v___x_1646_);
v___x_1648_ = l_Lean_Syntax_isNone(v___x_1647_);
if (v___x_1648_ == 0)
{
uint8_t v___x_1649_; 
lean_inc(v___x_1647_);
v___x_1649_ = l_Lean_Syntax_matchesNull(v___x_1647_, v___y_1639_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
lean_dec(v___x_1647_);
lean_dec(v_kw_1645_);
lean_dec(v_attrs_x3f_1641_);
lean_dec(v___y_1640_);
v___x_1650_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1651_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1650_, v___y_1642_, v___y_1643_);
lean_dec(v_stx_1235_);
return v___x_1651_;
}
else
{
lean_object* v_pkg_x3f_1652_; lean_object* v___x_1653_; 
v_pkg_x3f_1652_ = l_Lean_Syntax_getArg(v___x_1647_, v___x_1284_);
lean_dec(v___x_1647_);
v___x_1653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1653_, 0, v_pkg_x3f_1652_);
v___y_1571_ = v_kw_1645_;
v___y_1572_ = v___y_1639_;
v___y_1573_ = v___x_1646_;
v___y_1574_ = v_attrs_x3f_1641_;
v___y_1575_ = v___y_1640_;
v___y_1576_ = v___x_1644_;
v_pkg_x3f_1577_ = v___x_1653_;
v___y_1578_ = v___y_1642_;
v___y_1579_ = v___y_1643_;
goto v___jp_1570_;
}
}
else
{
lean_object* v___x_1654_; 
lean_dec(v___x_1647_);
v___x_1654_ = lean_box(0);
v___y_1571_ = v_kw_1645_;
v___y_1572_ = v___y_1639_;
v___y_1573_ = v___x_1646_;
v___y_1574_ = v_attrs_x3f_1641_;
v___y_1575_ = v___y_1640_;
v___y_1576_ = v___x_1644_;
v_pkg_x3f_1577_ = v___x_1654_;
v___y_1578_ = v___y_1642_;
v___y_1579_ = v___y_1643_;
goto v___jp_1570_;
}
}
v___jp_1655_:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; uint8_t v___x_1661_; 
v___x_1659_ = lean_unsigned_to_nat(1u);
v___x_1660_ = l_Lean_Syntax_getArg(v_stx_1235_, v___x_1659_);
v___x_1661_ = l_Lean_Syntax_isNone(v___x_1660_);
if (v___x_1661_ == 0)
{
uint8_t v___x_1662_; 
lean_inc(v___x_1660_);
v___x_1662_ = l_Lean_Syntax_matchesNull(v___x_1660_, v___x_1659_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
lean_dec(v___x_1660_);
lean_dec(v_doc_x3f_1656_);
v___x_1663_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__2));
v___x_1664_ = l_Lean_Macro_throwErrorAt___redArg(v_stx_1235_, v___x_1663_, v___y_1657_, v___y_1658_);
lean_dec(v_stx_1235_);
return v___x_1664_;
}
else
{
lean_object* v_attrs_x3f_1665_; lean_object* v___x_1666_; 
v_attrs_x3f_1665_ = l_Lean_Syntax_getArg(v___x_1660_, v___x_1284_);
lean_dec(v___x_1660_);
v___x_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1666_, 0, v_attrs_x3f_1665_);
v___y_1639_ = v___x_1659_;
v___y_1640_ = v_doc_x3f_1656_;
v_attrs_x3f_1641_ = v___x_1666_;
v___y_1642_ = v___y_1657_;
v___y_1643_ = v___y_1658_;
goto v___jp_1638_;
}
}
else
{
lean_object* v___x_1667_; 
lean_dec(v___x_1660_);
v___x_1667_ = lean_box(0);
v___y_1639_ = v___x_1659_;
v___y_1640_ = v_doc_x3f_1656_;
v_attrs_x3f_1641_ = v___x_1667_;
v___y_1642_ = v___y_1657_;
v___y_1643_ = v___y_1658_;
goto v___jp_1638_;
}
}
}
v___jp_1238_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
lean_inc_ref(v___y_1249_);
v___x_1255_ = l_Array_append___redArg(v___y_1249_, v___y_1254_);
lean_dec_ref(v___y_1254_);
lean_inc(v___y_1251_);
lean_inc_n(v___y_1253_, 3);
v___x_1256_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1256_, 0, v___y_1253_);
lean_ctor_set(v___x_1256_, 1, v___y_1251_);
lean_ctor_set(v___x_1256_, 2, v___x_1255_);
lean_inc(v___y_1243_);
v___x_1257_ = l_Lean_Syntax_node4(v___y_1253_, v___y_1243_, v___y_1252_, v___y_1244_, v___y_1246_, v___x_1256_);
v___x_1258_ = l_Lean_Syntax_node5(v___y_1253_, v___y_1240_, v___y_1247_, v___y_1241_, v___y_1248_, v___x_1257_, v___y_1239_);
v___x_1259_ = l_Lean_Syntax_node2(v___y_1253_, v___y_1245_, v___y_1242_, v___x_1258_);
v___x_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1259_);
lean_ctor_set(v___x_1260_, 1, v___y_1250_);
return v___x_1260_;
}
v___jp_1262_:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
lean_inc_ref(v___y_1268_);
v___x_1276_ = l_Array_append___redArg(v___y_1268_, v___y_1275_);
lean_dec_ref(v___y_1275_);
lean_inc(v___y_1267_);
lean_inc_n(v___y_1274_, 2);
v___x_1277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1277_, 0, v___y_1274_);
lean_ctor_set(v___x_1277_, 1, v___y_1267_);
lean_ctor_set(v___x_1277_, 2, v___x_1276_);
v___x_1278_ = l_Lean_Syntax_node4(v___y_1274_, v___y_1266_, v___y_1272_, v___y_1271_, v___y_1263_, v___x_1277_);
v___x_1279_ = l_Lean_Syntax_node5(v___y_1274_, v___x_1261_, v___y_1264_, v___y_1269_, v___y_1265_, v___y_1273_, v___x_1278_);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v___y_1270_);
return v___x_1280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___boxed(lean_object* v_stx_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl(v_stx_1677_, v_a_1678_, v_a_1679_);
lean_dec_ref(v_a_1678_);
return v_res_1680_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1(){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1686_ = l_Lean_Elab_macroAttribute;
v___x_1687_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___closed__1));
v___x_1688_ = ((lean_object*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___closed__1));
v___x_1689_ = lean_alloc_closure((void*)(l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1686_, v___x_1687_, v___x_1688_, v___x_1689_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___boxed(lean_object* v_a_1692_){
_start:
{
lean_object* v_res_1693_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1();
v_res_1693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1693_, 0, _res.v0);
}
return v_res_1693_;
}
}
lean_object* runtime_initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Package(uint8_t builtin);
lean_object* runtime_initialize_Lake_DSL_Extensions(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_DSL_Package(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_Extensions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_DSL_Package(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* initialize_Lake_Config_Package(uint8_t builtin);
lean_object* initialize_Lake_DSL_Extensions(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_DSL_Package(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_DSL_Extensions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_DSL_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_DSL_Package(builtin);
}
#ifdef __cplusplus
}
#endif
