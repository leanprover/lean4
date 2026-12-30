// Lean compiler output
// Module: Lake.DSL.CacheService
// Imports: public import Lake.DSL.Syntax public import Lake.Config.Cache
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_elabCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_withMacroExpansion___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lake_DSL_expandAttrs(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
struct lean_results_1 l_Lake_DSL_mkConfigDeclIdent(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_DSL_expandIdentOrStrAsStrLit(lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "DSL"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "cacheServiceCommand"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__2 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__2_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(59, 45, 201, 219, 139, 244, 81, 2)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "ill-formed cache_service declaration"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__4 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__4_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValSimple"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__9 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__9_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 47, 248, 145, 185, 135, 188)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__11 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__11_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__12 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__12_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__11_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__12_value),LEAN_SCALAR_PTR_LITERAL(245, 187, 99, 45, 217, 244, 244, 120)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__14 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__14_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__15 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__15_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__16 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__16_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__17 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__17_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__18 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__18_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__18_value),LEAN_SCALAR_PTR_LITERAL(248, 187, 217, 228, 39, 184, 218, 135)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "def"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__20 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__20_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__21 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__21_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__21_value),LEAN_SCALAR_PTR_LITERAL(243, 92, 136, 33, 216, 98, 92, 25)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22_value;
static const lean_array_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__23 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__23_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "optDeclSig"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__24 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__24_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__24_value),LEAN_SCALAR_PTR_LITERAL(26, 9, 103, 232, 183, 57, 246, 75)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__26 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__26_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__27 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__27_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "CacheService"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__29;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value),LEAN_SCALAR_PTR_LITERAL(28, 12, 24, 204, 101, 230, 51, 208)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__30 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__30_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value),LEAN_SCALAR_PTR_LITERAL(216, 152, 240, 2, 45, 49, 80, 164)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__32 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__32_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__31_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__33 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__33_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__34 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__34_value;
static const lean_array_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__35 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__35_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__36 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__36_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__36_value),LEAN_SCALAR_PTR_LITERAL(157, 246, 223, 221, 242, 35, 238, 117)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__38 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__38_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__38_value),LEAN_SCALAR_PTR_LITERAL(0, 165, 146, 53, 36, 89, 7, 202)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "attrInstance"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__41 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__41_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__41_value),LEAN_SCALAR_PTR_LITERAL(241, 75, 242, 110, 47, 5, 20, 104)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__43 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__43_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__43_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__45 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__45_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__45_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__46 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__46_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__47;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__48 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__48_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__49 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__49_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__48_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__49_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 15, .m_data = "«cache_service»"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__51 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__51_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__52;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "cache_service"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__53 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__53_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__53_value),LEAN_SCALAR_PTR_LITERAL(143, 86, 119, 188, 20, 4, 214, 242)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__54 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__54_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__55 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__55_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__55_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "CacheService.withNameD"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__57 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__57_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__58_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__58;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "withNameD"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__59 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__59_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__60_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value),LEAN_SCALAR_PTR_LITERAL(28, 12, 24, 204, 101, 230, 51, 208)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__60_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__59_value),LEAN_SCALAR_PTR_LITERAL(63, 43, 37, 107, 150, 69, 180, 38)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__60 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__60_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value),LEAN_SCALAR_PTR_LITERAL(216, 152, 240, 2, 45, 49, 80, 164)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__59_value),LEAN_SCALAR_PTR_LITERAL(83, 72, 181, 232, 254, 120, 223, 107)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__61_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__62 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__62_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__62_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__63 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__63_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__64 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__64_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__64_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__66 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__66_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__66_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__68 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__68_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__69 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__69_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__69_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__70 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__70_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__71 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__71_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__72_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__72;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__73_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__73_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__73 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__73_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__73_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__74 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__74_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__75_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__76 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__76_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__77 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__77_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__77_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__78_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__79 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__79_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__80_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__80_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__77_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__80 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__80_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__80_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__81 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__81_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__82_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__82_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__82 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__82_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__82_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__83 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__83_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__84 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__84_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__84_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__85 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__85_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__85_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__86 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__86_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__83_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__86_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__87 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__87_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__81_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__87_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__88 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__88_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__79_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__88_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__89 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__89_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__76_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__89_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__90 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__90_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__74_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__90_value)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__91 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__91_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "CacheServiceName.ofString"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__92 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__92_value;
static lean_once_cell_t l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__93_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__93;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "CacheServiceName"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__94 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__94_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__95_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ofString"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__95 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__95_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__96_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__94_value),LEAN_SCALAR_PTR_LITERAL(140, 66, 71, 95, 7, 209, 111, 51)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__96_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__96_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__95_value),LEAN_SCALAR_PTR_LITERAL(168, 247, 6, 228, 210, 173, 161, 194)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__96 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__96_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__94_value),LEAN_SCALAR_PTR_LITERAL(40, 189, 49, 82, 30, 140, 106, 48)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__95_value),LEAN_SCALAR_PTR_LITERAL(28, 176, 58, 108, 122, 50, 161, 2)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__98_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__97_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__98 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__98_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__99_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__98_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__99 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__99_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__100_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__100 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__100_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__101_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "whereDecls"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__101 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__101_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value_aux_0),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value_aux_1),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value_aux_2),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__101_value),LEAN_SCALAR_PTR_LITERAL(51, 156, 180, 247, 37, 30, 126, 62)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__0 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__1 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__1_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__1_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 152, 205, 91, 21, 95, 180)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__2 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__2_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__2_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(20, 230, 244, 102, 183, 225, 161, 156)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__3 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__3_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__3_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28_value),LEAN_SCALAR_PTR_LITERAL(191, 248, 48, 246, 254, 217, 149, 36)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__4 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__4_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(114, 55, 232, 253, 14, 160, 145, 12)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__5 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__5_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__5_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 51, 108, 110, 232, 224, 18, 38)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__6 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__6_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__6_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(33, 199, 185, 237, 202, 227, 9, 147)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__7 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__7_value;
static const lean_string_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "elabCacheServiceCommand"};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__8 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__8_value;
static const lean_ctor_object l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__7_value),((lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(61, 228, 202, 237, 127, 156, 216, 11)}};
static const lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__9 = (const lean_object*)&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(lean_object* v___y_1_){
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
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg___boxed(lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v_res_10_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(v___y_8_);
v_res_10_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_10_, 0, _res.v0);
}
lean_dec(v___y_8_);
return v_res_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1(lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
return l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(v___y_12_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___boxed(lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1(v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5(lean_object* v_x_27_, lean_object* v_x_28_){
_start:
{
if (!lean_is_scalar(v_x_28_))
{
lean_object* v_head_29_; lean_object* v_tail_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_52_; 
v_head_29_ = lean_ctor_get(v_x_28_, 0);
v_tail_30_ = lean_ctor_get(v_x_28_, 1);
v_isSharedCheck_52_ = !lean_is_exclusive(v_x_28_);
if (v_isSharedCheck_52_ == 0)
{
v___x_32_ = v_x_28_;
v_isShared_33_ = v_isSharedCheck_52_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_tail_30_);
lean_inc(v_head_29_);
lean_dec(v_x_28_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_52_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
lean_object* v_before_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_50_; 
v_before_34_ = lean_ctor_get(v_head_29_, 0);
v_isSharedCheck_50_ = !lean_is_exclusive(v_head_29_);
if (v_isSharedCheck_50_ == 0)
{
lean_object* v_unused_51_; 
v_unused_51_ = lean_ctor_get(v_head_29_, 1);
lean_dec(v_unused_51_);
v___x_36_ = v_head_29_;
v_isShared_37_ = v_isSharedCheck_50_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_before_34_);
lean_dec(v_head_29_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_50_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v___x_38_; lean_object* v___x_40_; 
v___x_38_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__0));
if (v_isShared_37_ == 0)
{
lean_ctor_set_tag(v___x_36_, 8);
lean_ctor_set(v___x_36_, 1, v___x_38_);
lean_ctor_set(v___x_36_, 0, v_x_27_);
v___x_40_ = v___x_36_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_x_27_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v___x_38_);
v___x_40_ = v_reuseFailAlloc_49_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
lean_object* v___x_41_; lean_object* v___x_43_; 
v___x_41_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__3));
if (v_isShared_33_ == 0)
{
lean_ctor_set_tag(v___x_32_, 8);
lean_ctor_set(v___x_32_, 1, v___x_41_);
lean_ctor_set(v___x_32_, 0, v___x_40_);
v___x_43_ = v___x_32_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v___x_40_);
lean_ctor_set(v_reuseFailAlloc_48_, 1, v___x_41_);
v___x_43_ = v_reuseFailAlloc_48_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = l_Lean_MessageData_ofSyntax(v_before_34_);
v___x_45_ = l_Lean_indentD(v___x_44_);
v___x_46_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_43_);
lean_ctor_set(v___x_46_, 1, v___x_45_);
v_x_27_ = v___x_46_;
v_x_28_ = v_tail_30_;
goto _start;
}
}
}
}
}
else
{
return v_x_27_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__4(lean_object* v_opts_53_, lean_object* v_opt_54_){
_start:
{
lean_object* v_name_55_; lean_object* v_defValue_56_; lean_object* v_map_57_; lean_object* v___x_58_; 
v_name_55_ = lean_ctor_get(v_opt_54_, 0);
v_defValue_56_ = lean_ctor_get(v_opt_54_, 1);
v_map_57_ = lean_ctor_get(v_opts_53_, 0);
v___x_58_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_57_, v_name_55_);
if (!lean_is_scalar(v___x_58_))
{
lean_object* v_val_60_; 
v_val_60_ = lean_ctor_get(v___x_58_, 0);
lean_inc(v_val_60_);
lean_dec_ref_known(v___x_58_, 1);
if (lean_obj_tag(v_val_60_) == 1)
{
uint8_t v_v_61_; 
v_v_61_ = lean_ctor_get_uint8(v_val_60_, 0);
lean_dec_ref_known(v_val_60_, 0);
return v_v_61_;
}
else
{
uint8_t v___x_62_; 
lean_dec(v_val_60_);
v___x_62_ = lean_unbox(v_defValue_56_);
return v___x_62_;
}
}
else
{
uint8_t v___x_59_; 
v___x_59_ = lean_unbox(v_defValue_56_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__4___boxed(lean_object* v_opts_63_, lean_object* v_opt_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__4(v_opts_63_, v_opt_64_);
lean_dec_ref(v_opt_64_);
lean_dec_ref(v_opts_63_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg(lean_object* v_msgData_72_, lean_object* v_macroStack_73_, lean_object* v___y_74_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v_scopes_78_; lean_object* v___x_79_; lean_object* v_opts_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_76_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_77_ = lean_st_ref_get(v___y_74_);
v_scopes_78_ = lean_ctor_get(v___x_77_, 2);
lean_inc(v_scopes_78_);
lean_dec(v___x_77_);
v___x_79_ = l_List_head_x21___redArg(v___x_76_, v_scopes_78_);
lean_dec(v_scopes_78_);
v_opts_80_ = lean_ctor_get(v___x_79_, 1);
lean_inc_ref(v_opts_80_);
lean_dec(v___x_79_);
v___x_81_ = l_Lean_Elab_pp_macroStack;
v___x_82_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__4(v_opts_80_, v___x_81_);
lean_dec_ref(v_opts_80_);
if (v___x_82_ == 0)
{
uint8_t v_tag_83_; 
lean_dec(v_macroStack_73_);
v_tag_83_ = 0;
struct lean_results_1 _res = {v_msgData_72_, v_tag_83_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_73_))
{
lean_object* v_head_85_; lean_object* v_after_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_101_; 
v_head_85_ = lean_ctor_get(v_macroStack_73_, 0);
lean_inc(v_head_85_);
v_after_86_ = lean_ctor_get(v_head_85_, 1);
v_isSharedCheck_101_ = !lean_is_exclusive(v_head_85_);
if (v_isSharedCheck_101_ == 0)
{
lean_object* v_unused_102_; 
v_unused_102_ = lean_ctor_get(v_head_85_, 0);
lean_dec(v_unused_102_);
v___x_88_ = v_head_85_;
v_isShared_89_ = v_isSharedCheck_101_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_after_86_);
lean_dec(v_head_85_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_101_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v___x_90_; lean_object* v___x_92_; 
v___x_90_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5___closed__0));
if (v_isShared_89_ == 0)
{
lean_ctor_set_tag(v___x_88_, 8);
lean_ctor_set(v___x_88_, 1, v___x_90_);
lean_ctor_set(v___x_88_, 0, v_msgData_72_);
v___x_92_ = v___x_88_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_msgData_72_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v___x_90_);
v___x_92_ = v_reuseFailAlloc_100_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v_msgData_97_; lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_93_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___closed__2));
v___x_94_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_92_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
v___x_95_ = l_Lean_MessageData_ofSyntax(v_after_86_);
v___x_96_ = l_Lean_indentD(v___x_95_);
v_msgData_97_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_97_, 0, v___x_94_);
lean_ctor_set(v_msgData_97_, 1, v___x_96_);
v___x_98_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3_spec__5(v_msgData_97_, v_macroStack_73_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v___x_98_, v_tag_99_};
return _res;
}
}
}
else
{
uint8_t v_tag_84_; 
v_tag_84_ = 0;
struct lean_results_1 _res = {v_msgData_72_, v_tag_84_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_msgData_103_, lean_object* v_macroStack_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg(v_msgData_103_, v_macroStack_104_, v___y_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_105_);
return v_res_107_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_108_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
return v___x_110_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_111_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1);
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v___x_112_);
lean_ctor_set(v___x_113_, 2, v___x_112_);
lean_ctor_set(v___x_113_, 3, v___x_112_);
lean_ctor_set(v___x_113_, 4, v___x_111_);
lean_ctor_set(v___x_113_, 5, v___x_111_);
lean_ctor_set(v___x_113_, 6, v___x_111_);
lean_ctor_set(v___x_113_, 7, v___x_111_);
lean_ctor_set(v___x_113_, 8, v___x_111_);
lean_ctor_set(v___x_113_, 9, v___x_111_);
lean_ctor_set(v___x_113_, 10, v___x_111_);
return v___x_113_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_114_ = lean_unsigned_to_nat(32u);
v___x_115_ = lean_mk_empty_array_with_capacity(v___x_114_);
v___x_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
return v___x_116_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__4(void){
_start:
{
size_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_117_ = ((size_t)5ULL);
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = lean_unsigned_to_nat(32u);
v___x_120_ = lean_mk_empty_array_with_capacity(v___x_119_);
v___x_121_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__3);
v___x_122_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_122_, 0, v___x_121_);
lean_ctor_set(v___x_122_, 1, v___x_120_);
lean_ctor_set(v___x_122_, 2, v___x_118_);
lean_ctor_set(v___x_122_, 3, v___x_118_);
lean_ctor_set_usize(v___x_122_, 4, v___x_117_);
return v___x_122_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_123_ = lean_box(1);
v___x_124_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__4);
v___x_125_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__1);
v___x_126_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set(v___x_126_, 1, v___x_124_);
lean_ctor_set(v___x_126_, 2, v___x_123_);
return v___x_126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg(lean_object* v_msgData_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v_env_131_; uint8_t v___x_132_; lean_object* v_env_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v_scopes_136_; lean_object* v___x_137_; lean_object* v_opts_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v_tag_143_; 
v___x_130_ = lean_st_ref_get(v___y_128_);
v_env_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc_ref(v_env_131_);
lean_dec(v___x_130_);
v___x_132_ = 0;
v_env_133_ = l_Lean_Environment_setRecordingDeps(v_env_131_, v___x_132_);
v___x_134_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_135_ = lean_st_ref_get(v___y_128_);
v_scopes_136_ = lean_ctor_get(v___x_135_, 2);
lean_inc(v_scopes_136_);
lean_dec(v___x_135_);
v___x_137_ = l_List_head_x21___redArg(v___x_134_, v_scopes_136_);
lean_dec(v_scopes_136_);
v_opts_138_ = lean_ctor_get(v___x_137_, 1);
lean_inc_ref(v_opts_138_);
lean_dec(v___x_137_);
v___x_139_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__2);
v___x_140_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___closed__5);
v___x_141_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_141_, 0, v_env_133_);
lean_ctor_set(v___x_141_, 1, v___x_139_);
lean_ctor_set(v___x_141_, 2, v___x_140_);
lean_ctor_set(v___x_141_, 3, v_opts_138_);
v___x_142_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v_msgData_127_);
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msgData_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg(v_msgData_144_, v___y_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
lean_dec(v___y_145_);
return v_res_147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg(lean_object* v_msg_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v___y_152_; uint8_t v___y_153_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_149_);
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
if (v___y_153_ == 0)
{
lean_object* v_macroStack_154_; lean_object* v___x_155_; lean_object* v___y_156_; uint8_t v___y_157_; lean_object* v___y_158_; uint8_t v___y_159_; lean_object* v___x_160_; uint8_t v_tag_161_; 
v_macroStack_154_ = lean_ctor_get(v___y_149_, 4);
v___x_155_ = l_Lean_Elab_getBetterRef(v___y_152_, v_macroStack_154_);
lean_dec(v___y_152_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg(v_msg_148_, v___y_150_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
lean_inc(v_macroStack_154_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg(v___y_156_, v_macroStack_154_, v___y_150_);
v___y_158_ = _res.v0;
v___y_159_ = _res.v1;
}
v___x_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_155_);
lean_ctor_set(v___x_160_, 1, v___y_158_);
v_tag_161_ = 1;
struct lean_results_1 _res = {v___x_160_, v_tag_161_};
return _res;
}
else
{
uint8_t v_tag_162_; 
lean_dec_ref(v_msg_148_);
v_tag_162_ = 1;
struct lean_results_1 _res = {v___y_152_, v_tag_162_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg___boxed(lean_object* v_msg_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg(v_msg_163_, v___y_164_, v___y_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
return v_res_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(lean_object* v_ref_168_, lean_object* v_msg_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v___y_173_; uint8_t v___y_174_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_170_);
v___y_173_ = _res.v0;
v___y_174_ = _res.v1;
}
if (v___y_174_ == 0)
{
lean_object* v_fileName_175_; lean_object* v_fileMap_176_; lean_object* v_currRecDepth_177_; lean_object* v_cmdPos_178_; lean_object* v_macroStack_179_; lean_object* v_quotContext_x3f_180_; lean_object* v_currMacroScope_181_; lean_object* v_snap_x3f_182_; lean_object* v_cancelTk_x3f_183_; uint8_t v_suppressElabErrors_184_; uint8_t v_checkDeprecated_185_; lean_object* v_ref_186_; lean_object* v___x_187_; lean_object* v___y_188_; uint8_t v___y_189_; 
v_fileName_175_ = lean_ctor_get(v___y_170_, 0);
v_fileMap_176_ = lean_ctor_get(v___y_170_, 1);
v_currRecDepth_177_ = lean_ctor_get(v___y_170_, 2);
v_cmdPos_178_ = lean_ctor_get(v___y_170_, 3);
v_macroStack_179_ = lean_ctor_get(v___y_170_, 4);
v_quotContext_x3f_180_ = lean_ctor_get(v___y_170_, 5);
v_currMacroScope_181_ = lean_ctor_get(v___y_170_, 6);
v_snap_x3f_182_ = lean_ctor_get(v___y_170_, 8);
v_cancelTk_x3f_183_ = lean_ctor_get(v___y_170_, 9);
v_suppressElabErrors_184_ = lean_ctor_get_uint8(v___y_170_, sizeof(void*)*10);
v_checkDeprecated_185_ = lean_ctor_get_uint8(v___y_170_, sizeof(void*)*10 + 1);
v_ref_186_ = l_Lean_replaceRef(v_ref_168_, v___y_173_);
lean_dec(v___y_173_);
lean_inc(v_cancelTk_x3f_183_);
lean_inc(v_snap_x3f_182_);
lean_inc(v_currMacroScope_181_);
lean_inc(v_quotContext_x3f_180_);
lean_inc(v_macroStack_179_);
lean_inc(v_cmdPos_178_);
lean_inc(v_currRecDepth_177_);
lean_inc_ref(v_fileMap_176_);
lean_inc_ref(v_fileName_175_);
v___x_187_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_187_, 0, v_fileName_175_);
lean_ctor_set(v___x_187_, 1, v_fileMap_176_);
lean_ctor_set(v___x_187_, 2, v_currRecDepth_177_);
lean_ctor_set(v___x_187_, 3, v_cmdPos_178_);
lean_ctor_set(v___x_187_, 4, v_macroStack_179_);
lean_ctor_set(v___x_187_, 5, v_quotContext_x3f_180_);
lean_ctor_set(v___x_187_, 6, v_currMacroScope_181_);
lean_ctor_set(v___x_187_, 7, v_ref_186_);
lean_ctor_set(v___x_187_, 8, v_snap_x3f_182_);
lean_ctor_set(v___x_187_, 9, v_cancelTk_x3f_183_);
lean_ctor_set_uint8(v___x_187_, sizeof(void*)*10, v_suppressElabErrors_184_);
lean_ctor_set_uint8(v___x_187_, sizeof(void*)*10 + 1, v_checkDeprecated_185_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg(v_msg_169_, v___x_187_, v___y_171_);
v___y_188_ = _res.v0;
v___y_189_ = _res.v1;
}
lean_dec_ref_known(v___x_187_, 10);
struct lean_results_1 _res = {v___y_188_, v___y_189_};
return _res;
}
else
{
uint8_t v_tag_190_; 
lean_dec_ref(v_msg_169_);
v_tag_190_ = 1;
struct lean_results_1 _res = {v___y_173_, v_tag_190_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg___boxed(lean_object* v_ref_191_, lean_object* v_msg_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
lean_object* v_res_196_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_ref_191_, v_msg_192_, v___y_193_, v___y_194_);
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
lean_dec(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v_ref_191_);
return v_res_196_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__4));
v___x_206_ = l_Lean_stringToMessageData(v___x_205_);
return v___x_206_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__29(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__28));
v___x_252_ = l_String_toRawSubstring_x27(v___x_251_);
return v___x_252_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__47(void){
_start:
{
lean_object* v___x_294_; 
v___x_294_ = l_Array_mkArray0___redArg();
return v___x_294_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__52(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__51));
v___x_304_ = l_String_toRawSubstring_x27(v___x_303_);
return v___x_304_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__58(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__57));
v___x_316_ = l_String_toRawSubstring_x27(v___x_315_);
return v___x_316_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__72(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__71));
v___x_349_ = l_String_toRawSubstring_x27(v___x_348_);
return v___x_349_;
}
}
static lean_object* _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__93(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__92));
v___x_402_ = l_String_toRawSubstring_x27(v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand(lean_object* v_stx_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_429_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3));
lean_inc(v_stx_425_);
v___x_430_ = l_Lean_Syntax_isOfKind(v_stx_425_, v___x_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___y_432_; uint8_t v___y_433_; 
v___x_431_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_431_, v_a_426_, v_a_427_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_432_, v___y_433_};
return _res;
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___y_449_; lean_object* v___y_450_; lean_object* v___y_451_; lean_object* v___y_452_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; uint8_t v___x_464_; 
v___x_434_ = lean_unsigned_to_nat(4u);
v___x_435_ = l_Lean_Syntax_getArg(v_stx_425_, v___x_434_);
v___x_436_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__6));
v___x_437_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__7));
v___x_438_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__10));
lean_inc(v___x_435_);
v___x_464_ = l_Lean_Syntax_isOfKind(v___x_435_, v___x_438_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
lean_dec(v___x_435_);
v___x_465_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_465_, v_a_426_, v_a_427_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_466_, v___y_467_};
return _res;
}
else
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_468_ = lean_unsigned_to_nat(2u);
v___x_469_ = l_Lean_Syntax_getArg(v___x_435_, v___x_468_);
v___x_470_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__13));
lean_inc(v___x_469_);
v___x_471_ = l_Lean_Syntax_isOfKind(v___x_469_, v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; lean_object* v___y_473_; uint8_t v___y_474_; 
lean_dec(v___x_469_);
lean_dec(v___x_435_);
v___x_472_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_472_, v_a_426_, v_a_427_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_473_, v___y_474_};
return _res;
}
else
{
lean_object* v___x_475_; lean_object* v___y_477_; lean_object* v___y_478_; lean_object* v___y_479_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___y_482_; lean_object* v___y_483_; lean_object* v___y_484_; lean_object* v___y_485_; lean_object* v___y_486_; lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v_a_556_; lean_object* v___x_562_; uint8_t v___x_563_; 
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_562_ = l_Lean_Syntax_getArg(v___x_469_, v___x_475_);
v___x_563_ = l_Lean_Syntax_matchesNull(v___x_562_, v___x_475_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
lean_dec(v___x_469_);
lean_dec(v___x_435_);
v___x_564_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_564_, v_a_426_, v_a_427_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
else
{
lean_object* v___x_567_; uint8_t v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v___y_578_; lean_object* v_a_579_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v_defn_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___x_630_; uint8_t v___x_631_; 
v___x_567_ = lean_unsigned_to_nat(1u);
v___x_630_ = l_Lean_Syntax_getArg(v___x_469_, v___x_567_);
lean_dec(v___x_469_);
v___x_631_ = l_Lean_Syntax_matchesNull(v___x_630_, v___x_475_);
if (v___x_631_ == 0)
{
lean_object* v___x_632_; lean_object* v___y_633_; uint8_t v___y_634_; 
lean_dec(v___x_435_);
v___x_632_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_632_, v_a_426_, v_a_427_);
v___y_633_ = _res.v0;
v___y_634_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_633_, v___y_634_};
return _res;
}
else
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v_kw_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v_defn_640_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v___y_648_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v_a_651_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v_wds_x3f_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_635_ = l_Lean_Syntax_getArg(v_stx_425_, v___x_475_);
v___x_636_ = l_Lean_Syntax_getArg(v_stx_425_, v___x_567_);
v_kw_637_ = l_Lean_Syntax_getArg(v_stx_425_, v___x_468_);
v___x_638_ = lean_unsigned_to_nat(3u);
v___x_639_ = l_Lean_Syntax_getArg(v_stx_425_, v___x_638_);
v_defn_640_ = l_Lean_Syntax_getArg(v___x_435_, v___x_567_);
v___x_772_ = l_Lean_Syntax_getArg(v___x_435_, v___x_638_);
lean_dec(v___x_435_);
v___x_773_ = l_Lean_Syntax_isNone(v___x_772_);
if (v___x_773_ == 0)
{
uint8_t v___x_774_; 
lean_inc(v___x_772_);
v___x_774_ = l_Lean_Syntax_matchesNull(v___x_772_, v___x_567_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___y_776_; uint8_t v___y_777_; 
lean_dec(v___x_772_);
lean_dec(v_defn_640_);
lean_dec(v___x_639_);
lean_dec(v_kw_637_);
lean_dec(v___x_636_);
lean_dec(v___x_635_);
v___x_775_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_775_, v_a_426_, v_a_427_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_776_, v___y_777_};
return _res;
}
else
{
lean_object* v_wds_x3f_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v_wds_x3f_778_ = l_Lean_Syntax_getArg(v___x_772_, v___x_475_);
lean_dec(v___x_772_);
v___x_779_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__102));
lean_inc(v_wds_x3f_778_);
v___x_780_ = l_Lean_Syntax_isOfKind(v_wds_x3f_778_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___y_782_; uint8_t v___y_783_; 
lean_dec(v_wds_x3f_778_);
lean_dec(v_defn_640_);
lean_dec(v___x_639_);
lean_dec(v_kw_637_);
lean_dec(v___x_636_);
lean_dec(v___x_635_);
v___x_781_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_stx_425_, v___x_781_, v_a_426_, v_a_427_);
v___y_782_ = _res.v0;
v___y_783_ = _res.v1;
}
lean_dec(v_stx_425_);
struct lean_results_1 _res = {v___y_782_, v___y_783_};
return _res;
}
else
{
lean_object* v___x_784_; 
v___x_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_784_, 0, v_wds_x3f_778_);
v_wds_x3f_759_ = v___x_784_;
v___y_760_ = v_a_426_;
v___y_761_ = v_a_427_;
goto v___jp_758_;
}
}
}
else
{
lean_object* v___x_785_; 
lean_dec(v___x_772_);
v___x_785_ = lean_box(0);
v_wds_x3f_759_ = v___x_785_;
v___y_760_ = v_a_426_;
v___y_761_ = v_a_427_;
goto v___jp_758_;
}
v___jp_641_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_652_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__56));
v___x_653_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__58, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__58_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__58);
v___x_654_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__60));
lean_inc_n(v___y_645_, 2);
lean_inc_n(v_a_651_, 2);
v___x_655_ = l_Lean_addMacroScope(v_a_651_, v___x_654_, v___y_645_);
v___x_656_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__63));
lean_inc_n(v___y_643_, 11);
v___x_657_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_657_, 0, v___y_643_);
lean_ctor_set(v___x_657_, 1, v___x_653_);
lean_ctor_set(v___x_657_, 2, v___x_655_);
lean_ctor_set(v___x_657_, 3, v___x_656_);
v___x_658_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__46));
v___x_659_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__65));
v___x_660_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__67));
v___x_661_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__68));
v___x_662_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_662_, 0, v___y_643_);
lean_ctor_set(v___x_662_, 1, v___x_661_);
v___x_663_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__70));
v___x_664_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__72, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__72_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__72);
v___x_665_ = lean_box(0);
v___x_666_ = l_Lean_addMacroScope(v_a_651_, v___x_665_, v___y_645_);
v___x_667_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__91));
v___x_668_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_668_, 0, v___y_643_);
lean_ctor_set(v___x_668_, 1, v___x_664_);
lean_ctor_set(v___x_668_, 2, v___x_666_);
lean_ctor_set(v___x_668_, 3, v___x_667_);
v___x_669_ = l_Lean_Syntax_node1(v___y_643_, v___x_663_, v___x_668_);
v___x_670_ = l_Lean_Syntax_node2(v___y_643_, v___x_660_, v___x_662_, v___x_669_);
v___x_671_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__93, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__93_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__93);
v___x_672_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__96));
v___x_673_ = l_Lean_addMacroScope(v_a_651_, v___x_672_, v___y_645_);
v___x_674_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__99));
v___x_675_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_675_, 0, v___y_643_);
lean_ctor_set(v___x_675_, 1, v___x_671_);
lean_ctor_set(v___x_675_, 2, v___x_673_);
lean_ctor_set(v___x_675_, 3, v___x_674_);
v___x_676_ = l_Lean_Syntax_node1(v___y_643_, v___x_658_, v___y_649_);
v___x_677_ = l_Lean_Syntax_node2(v___y_643_, v___x_652_, v___x_675_, v___x_676_);
v___x_678_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__100));
v___x_679_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_679_, 0, v___y_643_);
lean_ctor_set(v___x_679_, 1, v___x_678_);
v___x_680_ = l_Lean_Syntax_node3(v___y_643_, v___x_659_, v___x_670_, v___x_677_, v___x_679_);
v___x_681_ = l_Lean_Syntax_node2(v___y_643_, v___x_658_, v_defn_640_, v___x_680_);
v___x_682_ = l_Lean_Syntax_node2(v___y_643_, v___x_652_, v___x_657_, v___x_681_);
v___y_611_ = v___y_642_;
v___y_612_ = v___y_644_;
v___y_613_ = v___y_648_;
v___y_614_ = v___y_650_;
v_defn_615_ = v___x_682_;
v___y_616_ = v___y_646_;
v___y_617_ = v___y_647_;
goto v___jp_610_;
}
v___jp_683_:
{
lean_object* v___y_690_; uint8_t v___y_691_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_688_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
lean_object* v_fileName_692_; lean_object* v_fileMap_693_; lean_object* v_currRecDepth_694_; lean_object* v_cmdPos_695_; lean_object* v_macroStack_696_; lean_object* v_quotContext_x3f_697_; lean_object* v_currMacroScope_698_; lean_object* v_snap_x3f_699_; lean_object* v_cancelTk_x3f_700_; uint8_t v_suppressElabErrors_701_; uint8_t v_checkDeprecated_702_; lean_object* v_ref_703_; lean_object* v___x_704_; lean_object* v___y_705_; uint8_t v___y_706_; 
v_fileName_692_ = lean_ctor_get(v___y_688_, 0);
v_fileMap_693_ = lean_ctor_get(v___y_688_, 1);
v_currRecDepth_694_ = lean_ctor_get(v___y_688_, 2);
v_cmdPos_695_ = lean_ctor_get(v___y_688_, 3);
v_macroStack_696_ = lean_ctor_get(v___y_688_, 4);
v_quotContext_x3f_697_ = lean_ctor_get(v___y_688_, 5);
v_currMacroScope_698_ = lean_ctor_get(v___y_688_, 6);
v_snap_x3f_699_ = lean_ctor_get(v___y_688_, 8);
v_cancelTk_x3f_700_ = lean_ctor_get(v___y_688_, 9);
v_suppressElabErrors_701_ = lean_ctor_get_uint8(v___y_688_, sizeof(void*)*10);
v_checkDeprecated_702_ = lean_ctor_get_uint8(v___y_688_, sizeof(void*)*10 + 1);
v_ref_703_ = l_Lean_replaceRef(v_kw_637_, v___y_690_);
lean_dec(v___y_690_);
lean_dec(v_kw_637_);
lean_inc(v_cancelTk_x3f_700_);
lean_inc(v_snap_x3f_699_);
lean_inc(v_currMacroScope_698_);
lean_inc(v_quotContext_x3f_697_);
lean_inc(v_macroStack_696_);
lean_inc(v_cmdPos_695_);
lean_inc(v_currRecDepth_694_);
lean_inc_ref(v_fileMap_693_);
lean_inc_ref(v_fileName_692_);
v___x_704_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_704_, 0, v_fileName_692_);
lean_ctor_set(v___x_704_, 1, v_fileMap_693_);
lean_ctor_set(v___x_704_, 2, v_currRecDepth_694_);
lean_ctor_set(v___x_704_, 3, v_cmdPos_695_);
lean_ctor_set(v___x_704_, 4, v_macroStack_696_);
lean_ctor_set(v___x_704_, 5, v_quotContext_x3f_697_);
lean_ctor_set(v___x_704_, 6, v_currMacroScope_698_);
lean_ctor_set(v___x_704_, 7, v_ref_703_);
lean_ctor_set(v___x_704_, 8, v_snap_x3f_699_);
lean_ctor_set(v___x_704_, 9, v_cancelTk_x3f_700_);
lean_ctor_set_uint8(v___x_704_, sizeof(void*)*10, v_suppressElabErrors_701_);
lean_ctor_set_uint8(v___x_704_, sizeof(void*)*10 + 1, v_checkDeprecated_702_);
lean_inc(v___y_685_);
{
struct lean_results_1 _res = l_Lake_DSL_mkConfigDeclIdent(v___y_685_, v___x_704_, v___y_686_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
if (lean_obj_tag(v___y_685_) == 1)
{
lean_object* v_val_707_; lean_object* v___x_708_; lean_object* v___y_709_; uint8_t v___y_710_; 
v_val_707_ = lean_ctor_get(v___y_685_, 0);
lean_inc_n(v_val_707_, 2);
lean_dec_ref_known(v___y_685_, 1);
v___x_708_ = l_Lake_DSL_expandIdentOrStrAsStrLit(v_val_707_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___x_704_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
lean_object* v_ref_711_; lean_object* v___x_712_; lean_object* v___y_713_; uint8_t v___y_714_; 
v_ref_711_ = l_Lean_replaceRef(v_val_707_, v___y_709_);
lean_dec(v___y_709_);
lean_dec(v_val_707_);
lean_inc(v_cancelTk_x3f_700_);
lean_inc(v_snap_x3f_699_);
lean_inc(v_currMacroScope_698_);
lean_inc(v_quotContext_x3f_697_);
lean_inc(v_macroStack_696_);
lean_inc(v_cmdPos_695_);
lean_inc(v_currRecDepth_694_);
lean_inc_ref(v_fileMap_693_);
lean_inc_ref(v_fileName_692_);
v___x_712_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_712_, 0, v_fileName_692_);
lean_ctor_set(v___x_712_, 1, v_fileMap_693_);
lean_ctor_set(v___x_712_, 2, v_currRecDepth_694_);
lean_ctor_set(v___x_712_, 3, v_cmdPos_695_);
lean_ctor_set(v___x_712_, 4, v_macroStack_696_);
lean_ctor_set(v___x_712_, 5, v_quotContext_x3f_697_);
lean_ctor_set(v___x_712_, 6, v_currMacroScope_698_);
lean_ctor_set(v___x_712_, 7, v_ref_711_);
lean_ctor_set(v___x_712_, 8, v_snap_x3f_699_);
lean_ctor_set(v___x_712_, 9, v_cancelTk_x3f_700_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*10, v_suppressElabErrors_701_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*10 + 1, v_checkDeprecated_702_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___x_712_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
if (v___y_714_ == 0)
{
uint8_t v___x_715_; lean_object* v___x_716_; lean_object* v___y_717_; uint8_t v___y_718_; 
v___x_715_ = 0;
v___x_716_ = l_Lean_SourceInfo_fromRef(v___y_713_, v___x_715_);
lean_dec(v___y_713_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___x_712_);
v___y_717_ = _res.v0;
v___y_718_ = _res.v1;
}
lean_dec_ref_known(v___x_712_, 10);
if (v___y_718_ == 0)
{
if (!lean_is_scalar(v_quotContext_x3f_697_))
{
lean_object* v_val_721_; 
v_val_721_ = lean_ctor_get(v_quotContext_x3f_697_, 0);
lean_inc(v_val_721_);
v___y_642_ = v___y_705_;
v___y_643_ = v___x_716_;
v___y_644_ = v___y_684_;
v___y_645_ = v___y_717_;
v___y_646_ = v___x_704_;
v___y_647_ = v___y_686_;
v___y_648_ = v___y_689_;
v___y_649_ = v___x_708_;
v___y_650_ = v___y_687_;
v_a_651_ = v_val_721_;
goto v___jp_641_;
}
else
{
lean_object* v___y_719_; uint8_t v___y_720_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(v___y_686_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
v___y_642_ = v___y_705_;
v___y_643_ = v___x_716_;
v___y_644_ = v___y_684_;
v___y_645_ = v___y_717_;
v___y_646_ = v___x_704_;
v___y_647_ = v___y_686_;
v___y_648_ = v___y_689_;
v___y_649_ = v___x_708_;
v___y_650_ = v___y_687_;
v_a_651_ = v___y_719_;
goto v___jp_641_;
}
}
else
{
uint8_t v_tag_722_; 
lean_dec(v___x_716_);
lean_dec(v___x_708_);
lean_dec(v___y_705_);
lean_dec_ref_known(v___x_704_, 10);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_684_);
lean_dec(v_defn_640_);
lean_dec(v_stx_425_);
v_tag_722_ = 1;
struct lean_results_1 _res = {v___y_717_, v_tag_722_};
return _res;
}
}
else
{
uint8_t v_tag_723_; 
lean_dec_ref_known(v___x_712_, 10);
lean_dec(v___x_708_);
lean_dec(v___y_705_);
lean_dec_ref_known(v___x_704_, 10);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_684_);
lean_dec(v_defn_640_);
lean_dec(v_stx_425_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_713_, v_tag_723_};
return _res;
}
}
else
{
uint8_t v_tag_724_; 
lean_dec(v___x_708_);
lean_dec(v_val_707_);
lean_dec(v___y_705_);
lean_dec_ref_known(v___x_704_, 10);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_684_);
lean_dec(v_defn_640_);
lean_dec(v_stx_425_);
v_tag_724_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_724_};
return _res;
}
}
else
{
lean_dec(v___y_685_);
v___y_611_ = v___y_705_;
v___y_612_ = v___y_684_;
v___y_613_ = v___y_689_;
v___y_614_ = v___y_687_;
v_defn_615_ = v_defn_640_;
v___y_616_ = v___x_704_;
v___y_617_ = v___y_686_;
goto v___jp_610_;
}
}
else
{
uint8_t v_tag_725_; 
lean_dec_ref_known(v___x_704_, 10);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_685_);
lean_dec(v___y_684_);
lean_dec(v_defn_640_);
lean_dec(v_stx_425_);
v_tag_725_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_725_};
return _res;
}
}
else
{
uint8_t v_tag_726_; 
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_685_);
lean_dec(v___y_684_);
lean_dec(v_defn_640_);
lean_dec(v_kw_637_);
lean_dec(v_stx_425_);
v_tag_726_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_726_};
return _res;
}
}
v___jp_727_:
{
lean_object* v___x_733_; 
v___x_733_ = l_Lean_Syntax_getOptional_x3f(v___x_635_);
lean_dec(v___x_635_);
if (!lean_is_scalar(v___x_733_))
{
lean_object* v_val_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_742_; 
v_val_735_ = lean_ctor_get(v___x_733_, 0);
v_isSharedCheck_742_ = !lean_is_exclusive(v___x_733_);
if (v_isSharedCheck_742_ == 0)
{
v___x_737_ = v___x_733_;
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_val_735_);
lean_dec(v___x_733_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_740_; 
if (v_isShared_738_ == 0)
{
v___x_740_ = v___x_737_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_val_735_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
v___y_684_ = v___y_732_;
v___y_685_ = v___y_728_;
v___y_686_ = v___y_729_;
v___y_687_ = v___y_730_;
v___y_688_ = v___y_731_;
v___y_689_ = v___x_740_;
goto v___jp_683_;
}
}
}
else
{
lean_object* v___x_734_; 
v___x_734_ = lean_box(0);
v___y_684_ = v___y_732_;
v___y_685_ = v___y_728_;
v___y_686_ = v___y_729_;
v___y_687_ = v___y_730_;
v___y_688_ = v___y_731_;
v___y_689_ = v___x_734_;
goto v___jp_683_;
}
}
v___jp_743_:
{
lean_object* v___x_748_; 
v___x_748_ = l_Lean_Syntax_getOptional_x3f(v___x_636_);
lean_dec(v___x_636_);
if (!lean_is_scalar(v___x_748_))
{
lean_object* v_val_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_757_; 
v_val_750_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_757_ == 0)
{
v___x_752_ = v___x_748_;
v_isShared_753_ = v_isSharedCheck_757_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_val_750_);
lean_dec(v___x_748_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_757_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_755_; 
if (v_isShared_753_ == 0)
{
v___x_755_ = v___x_752_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_val_750_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
v___y_728_ = v___y_747_;
v___y_729_ = v___y_744_;
v___y_730_ = v___y_745_;
v___y_731_ = v___y_746_;
v___y_732_ = v___x_755_;
goto v___jp_727_;
}
}
}
else
{
lean_object* v___x_749_; 
v___x_749_ = lean_box(0);
v___y_728_ = v___y_747_;
v___y_729_ = v___y_744_;
v___y_730_ = v___y_745_;
v___y_731_ = v___y_746_;
v___y_732_ = v___x_749_;
goto v___jp_727_;
}
}
v___jp_758_:
{
lean_object* v___x_762_; 
v___x_762_ = l_Lean_Syntax_getOptional_x3f(v___x_639_);
lean_dec(v___x_639_);
if (!lean_is_scalar(v___x_762_))
{
lean_object* v_val_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_771_; 
v_val_764_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_771_ == 0)
{
v___x_766_ = v___x_762_;
v_isShared_767_ = v_isSharedCheck_771_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_val_764_);
lean_dec(v___x_762_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_771_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_769_; 
if (v_isShared_767_ == 0)
{
v___x_769_ = v___x_766_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_val_764_);
v___x_769_ = v_reuseFailAlloc_770_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
v___y_744_ = v___y_761_;
v___y_745_ = v_wds_x3f_759_;
v___y_746_ = v___y_760_;
v___y_747_ = v___x_769_;
goto v___jp_743_;
}
}
}
else
{
lean_object* v___x_763_; 
v___x_763_ = lean_box(0);
v___y_744_ = v___y_761_;
v___y_745_ = v_wds_x3f_759_;
v___y_746_ = v___y_760_;
v___y_747_ = v___x_763_;
goto v___jp_743_;
}
}
}
v___jp_568_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___y_599_; uint8_t v___y_600_; 
v___x_580_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__40));
v___x_581_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__42));
v___x_582_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__44));
v___x_583_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__46));
v___x_584_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__47, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__47_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__47);
lean_inc_n(v___y_572_, 4);
v___x_585_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_585_, 0, v___y_572_);
lean_ctor_set(v___x_585_, 1, v___x_583_);
lean_ctor_set(v___x_585_, 2, v___x_584_);
lean_inc_ref(v___x_585_);
v___x_586_ = l_Lean_Syntax_node1(v___y_572_, v___x_582_, v___x_585_);
v___x_587_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__50));
v___x_588_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__52, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__52_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__52);
v___x_589_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__54));
v___x_590_ = l_Lean_addMacroScope(v_a_579_, v___x_589_, v___y_578_);
v___x_591_ = lean_box(0);
v___x_592_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_592_, 0, v___y_572_);
lean_ctor_set(v___x_592_, 1, v___x_588_);
lean_ctor_set(v___x_592_, 2, v___x_590_);
lean_ctor_set(v___x_592_, 3, v___x_591_);
v___x_593_ = l_Lean_Syntax_node2(v___y_572_, v___x_587_, v___x_592_, v___x_585_);
v___x_594_ = l_Lean_Syntax_node2(v___y_572_, v___x_581_, v___x_586_, v___x_593_);
v___x_595_ = lean_mk_empty_array_with_capacity(v___x_567_);
v___x_596_ = lean_array_push(v___x_595_, v___x_594_);
v___x_597_ = l_Lake_DSL_expandAttrs(v___y_571_);
v___x_598_ = l_Array_append___redArg(v___x_596_, v___x_597_);
lean_dec_ref(v___x_597_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_576_);
v___y_599_ = _res.v0;
v___y_600_ = _res.v1;
}
if (v___y_600_ == 0)
{
lean_object* v___x_601_; lean_object* v___y_602_; uint8_t v___y_603_; 
v___x_601_ = l_Lean_SourceInfo_fromRef(v___y_599_, v___y_569_);
lean_dec(v___y_599_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_576_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
lean_object* v_quotContext_x3f_604_; 
v_quotContext_x3f_604_ = lean_ctor_get(v___y_576_, 5);
if (!lean_is_scalar(v_quotContext_x3f_604_))
{
lean_object* v_val_607_; 
v_val_607_ = lean_ctor_get(v_quotContext_x3f_604_, 0);
lean_inc(v_val_607_);
v___y_543_ = v___x_584_;
v___y_544_ = v___y_570_;
v___y_545_ = v___x_598_;
v___y_546_ = v___x_583_;
v___y_547_ = v___x_580_;
v___y_548_ = v___y_574_;
v___y_549_ = v___x_591_;
v___y_550_ = v___y_575_;
v___y_551_ = v___y_602_;
v___y_552_ = v___y_573_;
v___y_553_ = v___y_576_;
v___y_554_ = v___x_601_;
v___y_555_ = v___y_577_;
v_a_556_ = v_val_607_;
goto v___jp_542_;
}
else
{
lean_object* v___y_605_; uint8_t v___y_606_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(v___y_575_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
v___y_543_ = v___x_584_;
v___y_544_ = v___y_570_;
v___y_545_ = v___x_598_;
v___y_546_ = v___x_583_;
v___y_547_ = v___x_580_;
v___y_548_ = v___y_574_;
v___y_549_ = v___x_591_;
v___y_550_ = v___y_575_;
v___y_551_ = v___y_602_;
v___y_552_ = v___y_573_;
v___y_553_ = v___y_576_;
v___y_554_ = v___x_601_;
v___y_555_ = v___y_577_;
v_a_556_ = v___y_605_;
goto v___jp_542_;
}
}
else
{
uint8_t v_tag_608_; 
lean_dec(v___x_601_);
lean_dec_ref(v___x_598_);
lean_dec(v___y_577_);
lean_dec_ref(v___y_576_);
lean_dec(v___y_574_);
lean_dec(v___y_573_);
lean_dec(v___y_570_);
lean_dec(v_stx_425_);
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_602_, v_tag_608_};
return _res;
}
}
else
{
uint8_t v_tag_609_; 
lean_dec_ref(v___x_598_);
lean_dec(v___y_577_);
lean_dec_ref(v___y_576_);
lean_dec(v___y_574_);
lean_dec(v___y_573_);
lean_dec(v___y_570_);
lean_dec(v_stx_425_);
v_tag_609_ = 1;
struct lean_results_1 _res = {v___y_599_, v_tag_609_};
return _res;
}
}
v___jp_610_:
{
lean_object* v___y_618_; uint8_t v___y_619_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_616_);
v___y_618_ = _res.v0;
v___y_619_ = _res.v1;
}
if (v___y_619_ == 0)
{
uint8_t v___x_620_; lean_object* v___x_621_; lean_object* v___y_622_; uint8_t v___y_623_; 
v___x_620_ = 0;
v___x_621_ = l_Lean_SourceInfo_fromRef(v___y_618_, v___x_620_);
lean_dec(v___y_618_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_616_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
if (v___y_623_ == 0)
{
lean_object* v_quotContext_x3f_624_; 
v_quotContext_x3f_624_ = lean_ctor_get(v___y_616_, 5);
if (!lean_is_scalar(v_quotContext_x3f_624_))
{
lean_object* v_val_627_; 
v_val_627_ = lean_ctor_get(v_quotContext_x3f_624_, 0);
lean_inc(v_val_627_);
v___y_569_ = v___x_620_;
v___y_570_ = v___y_611_;
v___y_571_ = v___y_612_;
v___y_572_ = v___x_621_;
v___y_573_ = v___y_613_;
v___y_574_ = v___y_614_;
v___y_575_ = v___y_617_;
v___y_576_ = v___y_616_;
v___y_577_ = v_defn_615_;
v___y_578_ = v___y_622_;
v_a_579_ = v_val_627_;
goto v___jp_568_;
}
else
{
lean_object* v___y_625_; uint8_t v___y_626_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__1___redArg(v___y_617_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
v___y_569_ = v___x_620_;
v___y_570_ = v___y_611_;
v___y_571_ = v___y_612_;
v___y_572_ = v___x_621_;
v___y_573_ = v___y_613_;
v___y_574_ = v___y_614_;
v___y_575_ = v___y_617_;
v___y_576_ = v___y_616_;
v___y_577_ = v_defn_615_;
v___y_578_ = v___y_622_;
v_a_579_ = v___y_625_;
goto v___jp_568_;
}
}
else
{
uint8_t v_tag_628_; 
lean_dec(v___x_621_);
lean_dec_ref(v___y_616_);
lean_dec(v_defn_615_);
lean_dec(v___y_614_);
lean_dec(v___y_613_);
lean_dec(v___y_612_);
lean_dec(v___y_611_);
lean_dec(v_stx_425_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_622_, v_tag_628_};
return _res;
}
}
else
{
uint8_t v_tag_629_; 
lean_dec_ref(v___y_616_);
lean_dec(v_defn_615_);
lean_dec(v___y_614_);
lean_dec(v___y_613_);
lean_dec(v___y_612_);
lean_dec(v___y_611_);
lean_dec(v_stx_425_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_618_, v_tag_629_};
return _res;
}
}
}
v___jp_476_:
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
lean_inc_ref_n(v___y_478_, 3);
v___x_493_ = l_Array_append___redArg(v___y_478_, v___y_492_);
lean_dec_ref(v___y_492_);
lean_inc_n(v___y_481_, 6);
lean_inc_n(v___y_490_, 16);
v___x_494_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_494_, 0, v___y_490_);
lean_ctor_set(v___x_494_, 1, v___y_481_);
lean_ctor_set(v___x_494_, 2, v___x_493_);
v___x_495_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__14));
lean_inc_ref_n(v___y_482_, 2);
v___x_496_ = l_Lean_Name_mkStr4(v___x_436_, v___x_437_, v___y_482_, v___x_495_);
v___x_497_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__15));
v___x_498_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_498_, 0, v___y_490_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
v___x_499_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__16));
v___x_500_ = l_Lean_Syntax_SepArray_ofElems(v___x_499_, v___y_480_);
lean_dec_ref(v___y_480_);
v___x_501_ = l_Array_append___redArg(v___y_478_, v___x_500_);
lean_dec_ref(v___x_500_);
v___x_502_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_502_, 0, v___y_490_);
lean_ctor_set(v___x_502_, 1, v___y_481_);
lean_ctor_set(v___x_502_, 2, v___x_501_);
v___x_503_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__17));
v___x_504_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_504_, 0, v___y_490_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v___x_505_ = l_Lean_Syntax_node3(v___y_490_, v___x_496_, v___x_498_, v___x_502_, v___x_504_);
v___x_506_ = l_Lean_Syntax_node1(v___y_490_, v___y_481_, v___x_505_);
v___x_507_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_507_, 0, v___y_490_);
lean_ctor_set(v___x_507_, 1, v___y_481_);
lean_ctor_set(v___x_507_, 2, v___y_478_);
lean_inc_ref_n(v___x_507_, 8);
lean_inc(v___y_488_);
v___x_508_ = l_Lean_Syntax_node7(v___y_490_, v___y_488_, v___x_494_, v___x_506_, v___x_507_, v___x_507_, v___x_507_, v___x_507_, v___x_507_);
v___x_509_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__19));
v___x_510_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__20));
v___x_511_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_511_, 0, v___y_490_);
lean_ctor_set(v___x_511_, 1, v___x_510_);
v___x_512_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__22));
v___x_513_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__23));
v___x_514_ = lean_box(2);
v___x_515_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
lean_ctor_set(v___x_515_, 1, v___y_481_);
lean_ctor_set(v___x_515_, 2, v___x_513_);
v___x_516_ = lean_mk_empty_array_with_capacity(v___x_468_);
v___x_517_ = lean_array_push(v___x_516_, v___y_479_);
v___x_518_ = lean_array_push(v___x_517_, v___x_515_);
v___x_519_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_519_, 0, v___x_514_);
lean_ctor_set(v___x_519_, 1, v___x_512_);
lean_ctor_set(v___x_519_, 2, v___x_518_);
v___x_520_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__25));
v___x_521_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__26));
v___x_522_ = l_Lean_Name_mkStr4(v___x_436_, v___x_437_, v___y_482_, v___x_521_);
v___x_523_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__27));
v___x_524_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_524_, 0, v___y_490_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = lean_obj_once(&l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__29, &l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__29_once, _init_l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__29);
v___x_526_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__30));
v___x_527_ = l_Lean_addMacroScope(v___y_477_, v___x_526_, v___y_487_);
v___x_528_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__32));
v___x_529_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__33));
lean_inc(v___y_484_);
v___x_530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
lean_ctor_set(v___x_530_, 1, v___y_484_);
v___x_531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_531_, 0, v___x_528_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
v___x_532_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_532_, 0, v___y_490_);
lean_ctor_set(v___x_532_, 1, v___x_525_);
lean_ctor_set(v___x_532_, 2, v___x_527_);
lean_ctor_set(v___x_532_, 3, v___x_531_);
v___x_533_ = l_Lean_Syntax_node2(v___y_490_, v___x_522_, v___x_524_, v___x_532_);
v___x_534_ = l_Lean_Syntax_node1(v___y_490_, v___y_481_, v___x_533_);
v___x_535_ = l_Lean_Syntax_node2(v___y_490_, v___x_520_, v___x_507_, v___x_534_);
v___x_536_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__34));
v___x_537_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_537_, 0, v___y_490_);
lean_ctor_set(v___x_537_, 1, v___x_536_);
v___x_538_ = l_Lean_Syntax_node2(v___y_490_, v___x_470_, v___x_507_, v___x_507_);
if (lean_obj_tag(v___y_483_) == 1)
{
lean_object* v_val_539_; lean_object* v___x_540_; 
v_val_539_ = lean_ctor_get(v___y_483_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v___y_483_, 1);
v___x_540_ = l_Array_mkArray1___redArg(v_val_539_);
v___y_440_ = v___x_511_;
v___y_441_ = v___x_537_;
v___y_442_ = v___y_478_;
v___y_443_ = v___x_535_;
v___y_444_ = v___y_481_;
v___y_445_ = v___x_507_;
v___y_446_ = v___x_538_;
v___y_447_ = v___x_519_;
v___y_448_ = v___x_508_;
v___y_449_ = v___y_485_;
v___y_450_ = v___y_486_;
v___y_451_ = v___x_509_;
v___y_452_ = v___y_489_;
v___y_453_ = v___y_490_;
v___y_454_ = v___y_491_;
v___y_455_ = v___x_540_;
goto v___jp_439_;
}
else
{
lean_object* v___x_541_; 
lean_dec(v___y_483_);
v___x_541_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__35));
v___y_440_ = v___x_511_;
v___y_441_ = v___x_537_;
v___y_442_ = v___y_478_;
v___y_443_ = v___x_535_;
v___y_444_ = v___y_481_;
v___y_445_ = v___x_507_;
v___y_446_ = v___x_538_;
v___y_447_ = v___x_519_;
v___y_448_ = v___x_508_;
v___y_449_ = v___y_485_;
v___y_450_ = v___y_486_;
v___y_451_ = v___x_509_;
v___y_452_ = v___y_489_;
v___y_453_ = v___y_490_;
v___y_454_ = v___y_491_;
v___y_455_ = v___x_541_;
goto v___jp_439_;
}
}
v___jp_542_:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__37));
v___x_558_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__39));
if (lean_obj_tag(v___y_552_) == 1)
{
lean_object* v_val_559_; lean_object* v___x_560_; 
v_val_559_ = lean_ctor_get(v___y_552_, 0);
lean_inc(v_val_559_);
lean_dec_ref_known(v___y_552_, 1);
v___x_560_ = l_Array_mkArray1___redArg(v_val_559_);
v___y_477_ = v_a_556_;
v___y_478_ = v___y_543_;
v___y_479_ = v___y_544_;
v___y_480_ = v___y_545_;
v___y_481_ = v___y_546_;
v___y_482_ = v___y_547_;
v___y_483_ = v___y_548_;
v___y_484_ = v___y_549_;
v___y_485_ = v___y_550_;
v___y_486_ = v___x_557_;
v___y_487_ = v___y_551_;
v___y_488_ = v___x_558_;
v___y_489_ = v___y_553_;
v___y_490_ = v___y_554_;
v___y_491_ = v___y_555_;
v___y_492_ = v___x_560_;
goto v___jp_476_;
}
else
{
lean_object* v___x_561_; 
lean_dec(v___y_552_);
v___x_561_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__35));
v___y_477_ = v_a_556_;
v___y_478_ = v___y_543_;
v___y_479_ = v___y_544_;
v___y_480_ = v___y_545_;
v___y_481_ = v___y_546_;
v___y_482_ = v___y_547_;
v___y_483_ = v___y_548_;
v___y_484_ = v___y_549_;
v___y_485_ = v___y_550_;
v___y_486_ = v___x_557_;
v___y_487_ = v___y_551_;
v___y_488_ = v___x_558_;
v___y_489_ = v___y_553_;
v___y_490_ = v___y_554_;
v___y_491_ = v___y_555_;
v___y_492_ = v___x_561_;
goto v___jp_476_;
}
}
}
}
v___jp_439_:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___y_462_; uint8_t v___y_463_; 
lean_inc_ref(v___y_442_);
v___x_456_ = l_Array_append___redArg(v___y_442_, v___y_455_);
lean_dec_ref(v___y_455_);
lean_inc(v___y_444_);
lean_inc_n(v___y_453_, 3);
v___x_457_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_457_, 0, v___y_453_);
lean_ctor_set(v___x_457_, 1, v___y_444_);
lean_ctor_set(v___x_457_, 2, v___x_456_);
v___x_458_ = l_Lean_Syntax_node4(v___y_453_, v___x_438_, v___y_441_, v___y_454_, v___y_446_, v___x_457_);
lean_inc(v___y_451_);
v___x_459_ = l_Lean_Syntax_node5(v___y_453_, v___y_451_, v___y_440_, v___y_447_, v___y_443_, v___x_458_, v___y_445_);
lean_inc(v___y_450_);
v___x_460_ = l_Lean_Syntax_node2(v___y_453_, v___y_450_, v___y_448_, v___x_459_);
lean_inc(v___x_460_);
v___x_461_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCommand___boxed), 4, 1);
lean_closure_set(v___x_461_, 0, v___x_460_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withMacroExpansion___redArg(v_stx_425_, v___x_460_, v___x_461_, v___y_452_, v___y_449_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
lean_dec_ref(v___y_452_);
struct lean_results_1 _res = {v___y_462_, v___y_463_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___boxed(lean_object* v_stx_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_){
_start:
{
lean_object* v_res_790_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand(v_stx_786_, v_a_787_, v_a_788_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec(v_a_788_);
lean_dec_ref(v_a_787_);
return v_res_790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0(lean_object* v_00_u03b1_791_, lean_object* v_ref_792_, lean_object* v_msg_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___redArg(v_ref_792_, v_msg_793_, v___y_794_, v___y_795_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0___boxed(lean_object* v_00_u03b1_799_, lean_object* v_ref_800_, lean_object* v_msg_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
lean_object* v_res_805_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0(v_00_u03b1_799_, v_ref_800_, v_msg_801_, v___y_802_, v___y_803_);
v_res_805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_805_, 0, _res.v0);
}
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v_ref_800_);
return v_res_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2(lean_object* v_msgData_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___redArg(v_msgData_806_, v___y_808_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
lean_object* v_res_816_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__2(v_msgData_812_, v___y_813_, v___y_814_);
v_res_816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_816_, 0, _res.v0);
}
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
return v_res_816_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0(lean_object* v_00_u03b1_817_, lean_object* v_msg_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___redArg(v_msg_818_, v___y_819_, v___y_820_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0___boxed(lean_object* v_00_u03b1_824_, lean_object* v_msg_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0(v_00_u03b1_824_, v_msg_825_, v___y_826_, v___y_827_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
return v_res_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3(lean_object* v_msgData_830_, lean_object* v_macroStack_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___redArg(v_msgData_830_, v_macroStack_831_, v___y_833_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3___boxed(lean_object* v_msgData_837_, lean_object* v_macroStack_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v_res_842_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand_spec__0_spec__0_spec__3(v_msgData_837_, v_macroStack_838_, v___y_839_, v___y_840_);
v_res_842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_842_, 0, _res.v0);
}
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
return v_res_842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1(){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_870_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_871_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___closed__3));
v___x_872_ = ((lean_object*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___closed__9));
v___x_873_ = lean_alloc_closure((void*)(l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_870_, v___x_871_, v___x_872_, v___x_873_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___boxed(lean_object* v_a_876_){
_start:
{
lean_object* v_res_877_; 
{
struct lean_results_1 _res = l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1();
v_res_877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_877_, 0, _res.v0);
}
return v_res_877_;
}
}
lean_object* runtime_initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Cache(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_DSL_CacheService(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Cache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_DSL_CacheService(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* initialize_Lake_Config_Cache(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_DSL_CacheService(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Cache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_CacheService(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_DSL_CacheService(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_DSL_CacheService(builtin);
}
#ifdef __cplusplus
}
#endif
