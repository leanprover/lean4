// Lean compiler output
// Module: Lean.Elab.ElabRules
// Imports: public import Lean.Elab.MacroArgUtil public import Lean.Elab.AuxDef public import Lean.Elab.Do.Basic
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
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray2___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Syntax_mkNumLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabSyntax(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_evalOptPrio___boxed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_expandMacroArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Array_mkArray5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_expandNoKindMacroRulesAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_resolveSyntaxKind(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_checkRuleAltKind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Lean_Parser_Command_visibility_ofAttrKind(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_adaptRulesExpander(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "attrInstance"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(241, 75, 242, 110, 47, 5, 20, 104)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__5_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRulesAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elab_rules"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__2_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__3_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabRules"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__4 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__5;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__4_value),LEAN_SCALAR_PTR_LITERAL(187, 124, 47, 85, 21, 141, 50, 117)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__6 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__6_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__7 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__7_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Elab.Do.DoElab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__8 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__9;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__10 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__10_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "DoElab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__11 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__11_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__12 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__12_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__13 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__13_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__14 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__14_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "stx"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__15 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__16;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__15_value),LEAN_SCALAR_PTR_LITERAL(89, 124, 230, 186, 154, 11, 21, 78)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__17 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__17_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__18 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__18_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "match"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__19 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__19_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "matchDiscr"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__20 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__20_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "with"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__21 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__21_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__22 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__22_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchAlt"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__23 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__23_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "|"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__24 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__24_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__25 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__25_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__26 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__26_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "noErrorIfUnused"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__27 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__27_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "no_error_if_unused%"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__28 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__28_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "throwUnsupportedSyntax"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__29 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__29_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__30;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__29_value),LEAN_SCALAR_PTR_LITERAL(225, 251, 194, 35, 13, 152, 147, 184)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__31 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__31_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__32 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__32_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__33 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "aux_def"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__34 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__34_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__35_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__35_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__32_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__35_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__35_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__35_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__34_value),LEAN_SCALAR_PTR_LITERAL(83, 33, 36, 212, 17, 187, 86, 94)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__35 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__35_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__36;
static const lean_array_object l_Lean_Elab_Command_elabElabRulesAux___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__37 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__37_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.Term.TermElab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__38 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__38_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__39;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "TermElab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__40 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__40_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expectedType\?"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__41 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__41_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__42;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__41_value),LEAN_SCALAR_PTR_LITERAL(47, 72, 75, 114, 68, 52, 233, 214)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__43 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__43_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__44 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__44_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Elab.Term.withExpectedType"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__45 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__45_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__46;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "withExpectedType"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__47 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__47_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.Tactic.Tactic"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__48 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__48_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__49;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__50 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__50_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cont"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__51 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__51_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__52;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__51_value),LEAN_SCALAR_PTR_LITERAL(53, 231, 177, 147, 174, 255, 200, 174)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__53 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__53_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Elab.Command.CommandElab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__54 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__54_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__55;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "CommandElab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__56 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__56_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__57 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__57_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__57_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__58 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__58_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doElem"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__59 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__59_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__59_value),LEAN_SCALAR_PTR_LITERAL(224, 169, 39, 82, 97, 101, 60, 174)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__60 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__60_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "syntax category `"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__61 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__61_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__62_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__62;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "` does not support expected type specification"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__63 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__63_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__64_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__64;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doElem_elab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__65 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__65_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__65_value),LEAN_SCALAR_PTR_LITERAL(211, 179, 163, 70, 253, 44, 85, 125)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__66 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__66_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term_elab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__67 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__67_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__67_value),LEAN_SCALAR_PTR_LITERAL(226, 9, 43, 122, 104, 86, 206, 223)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__68 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__68_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__69 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__69_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__69_value),LEAN_SCALAR_PTR_LITERAL(29, 69, 134, 125, 237, 175, 69, 70)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__70 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__70_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__71 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__71_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__71_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__72 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__72_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "conv"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__73 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__73_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__73_value),LEAN_SCALAR_PTR_LITERAL(232, 67, 39, 189, 45, 247, 54, 81)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__74 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__74_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "unsupported syntax category `"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__75 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__75_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__76_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__76;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__77 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__77_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__78_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__78;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "command_elab"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__79 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__79_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRulesAux___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__79_value),LEAN_SCALAR_PTR_LITERAL(7, 200, 102, 28, 219, 237, 42, 33)}};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__80 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__80_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRulesAux___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "invalid elab_rules command, specify category using `elab_rules : <cat> ...`"};
static const lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__81 = (const lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__81_value;
static lean_once_cell_t l_Lean_Elab_Command_elabElabRulesAux___closed__82_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabElabRulesAux___closed__82;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRulesAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__0___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabElabRules___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "<="};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__1___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRules___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__1___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRules___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "kind"};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__1___closed__2_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRules___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRules___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___boxed(lean_object**);
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 70, 226, 250, 127, 121, 118, 247)}};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__22_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(66, 184, 196, 169, 25, 125, 40, 35)}};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__4 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__4_value;
static const lean_string_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__5 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__5_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___closed__6 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___lam__2___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRules___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Command_elabElabRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_elabElabRules___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Command_elabElabRules___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___closed__0_value;
static const lean_closure_object l_Lean_Elab_Command_elabElabRules___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_elabElabRules___lam__2___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___closed__0_value)} };
static const lean_object* l_Lean_Elab_Command_elabElabRules___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRules(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "elabElabRules"};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__32_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 97, 52, 186, 206, 196, 221, 235)}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(74) << 1) | 1)),((lean_object*)(((size_t)(37) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(81) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__0_value),((lean_object*)(((size_t)(37) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__1_value),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(74) << 1) | 1)),((lean_object*)(((size_t)(41) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(74) << 1) | 1)),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__3_value),((lean_object*)(((size_t)(41) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__4_value),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__4_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__6_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__11 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__11_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__11_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__16_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__19_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__20_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__21 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__21_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "quot"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`("};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elab"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElab___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 177, 45, 203, 60, 20, 245, 118)}};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__3_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namedPrio"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__4 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElab___closed__4_value),LEAN_SCALAR_PTR_LITERAL(171, 32, 2, 102, 118, 75, 64, 185)}};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__5 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__5_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "priority"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__6 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__6_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namedName"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__7 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElab___closed__7_value),LEAN_SCALAR_PTR_LITERAL(73, 173, 122, 11, 5, 195, 101, 245)}};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__8 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__8_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__9 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__9_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "precedence"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__10 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__11_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElab___closed__10_value),LEAN_SCALAR_PTR_LITERAL(69, 243, 176, 51, 48, 112, 202, 160)}};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__11 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__11_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "syntax"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__12 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__13_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElab___closed__12_value),LEAN_SCALAR_PTR_LITERAL(39, 60, 146, 133, 142, 21, 8, 39)}};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__13 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__13_value;
static const lean_string_object l_Lean_Elab_Command_elabElab___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabTail"};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__14 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__15_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabElab___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElab___closed__15_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabElab___closed__14_value),LEAN_SCALAR_PTR_LITERAL(131, 240, 225, 71, 37, 75, 83, 37)}};
static const lean_object* l_Lean_Elab_Command_elabElab___closed__15 = (const lean_object*)&l_Lean_Elab_Command_elabElab___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabElab"};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__32_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 235, 135, 254, 44, 234, 233, 9)}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(84) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(84) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(84) << 1) | 1)),((lean_object*)(((size_t)(12) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__3_value),((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__4_value),((lean_object*)(((size_t)(12) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(lean_object* v_val_1_, uint8_t v_canonical_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___y_5_; uint8_t v___y_6_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_3_);
v___y_5_ = _res.v0;
v___y_6_ = _res.v1;
}
if (v___y_6_ == 0)
{
lean_object* v___x_7_; uint8_t v_tag_8_; 
v___x_7_ = l_Lean_mkIdentFrom(v___y_5_, v_val_1_, v_canonical_2_);
lean_dec(v___y_5_);
v_tag_8_ = 0;
struct lean_results_1 _res = {v___x_7_, v_tag_8_};
return _res;
}
else
{
uint8_t v_tag_9_; 
lean_dec(v_val_1_);
v_tag_9_ = 1;
struct lean_results_1 _res = {v___y_5_, v_tag_9_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg___boxed(lean_object* v_val_10_, lean_object* v_canonical_11_, lean_object* v___y_12_, lean_object* v___y_13_){
_start:
{
uint8_t v_canonical_boxed_14_; lean_object* v_res_15_; 
v_canonical_boxed_14_ = lean_unbox(v_canonical_11_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(v_val_10_, v_canonical_boxed_14_, v___y_12_);
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
lean_dec_ref(v___y_12_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0(lean_object* v_val_16_, uint8_t v_canonical_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
return l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(v_val_16_, v_canonical_17_, v___y_18_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___boxed(lean_object* v_val_23_, lean_object* v_canonical_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
uint8_t v_canonical_boxed_28_; lean_object* v_res_29_; 
v_canonical_boxed_28_ = lean_unbox(v_canonical_24_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0(v_val_23_, v_canonical_boxed_28_, v___y_25_, v___y_26_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(lean_object* v___y_30_){
_start:
{
lean_object* v___x_32_; lean_object* v_env_33_; lean_object* v___x_34_; lean_object* v_mainModule_35_; uint8_t v_tag_36_; 
v___x_32_ = lean_st_ref_get(v___y_30_);
v_env_33_ = lean_ctor_get(v___x_32_, 0);
lean_inc_ref(v_env_33_);
lean_dec(v___x_32_);
v___x_34_ = l_Lean_Environment_header(v_env_33_);
lean_dec_ref(v_env_33_);
v_mainModule_35_ = lean_ctor_get(v___x_34_, 0);
lean_inc(v_mainModule_35_);
lean_dec_ref(v___x_34_);
v_tag_36_ = 0;
struct lean_results_1 _res = {v_mainModule_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg___boxed(lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v___y_37_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1(lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
return l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_41_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___boxed(lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1(v___y_45_, v___y_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v___y_46_);
lean_dec_ref(v___y_45_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRulesAux___lam__0(lean_object* v_k_68_, lean_object* v_attrKind_69_, lean_object* v_attrs_x3f_70_, lean_object* v_kind_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
uint8_t v___x_75_; lean_object* v___y_76_; uint8_t v___y_77_; 
v___x_75_ = 0;
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(v_k_68_, v___x_75_, v___y_72_);
v___y_76_ = _res.v0;
v___y_77_ = _res.v1;
}
if (v___y_77_ == 0)
{
lean_object* v___y_78_; uint8_t v___y_79_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_72_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
if (v___y_79_ == 0)
{
lean_object* v___x_80_; lean_object* v___y_97_; uint8_t v___y_98_; 
v___x_80_ = l_Lean_SourceInfo_fromRef(v___y_78_, v___x_75_);
lean_dec(v___y_78_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_72_);
v___y_97_ = _res.v0;
v___y_98_ = _res.v1;
}
if (v___y_98_ == 0)
{
lean_object* v_quotContext_x3f_99_; 
lean_dec(v___y_97_);
v_quotContext_x3f_99_ = lean_ctor_get(v___y_72_, 5);
if (!lean_is_scalar(v_quotContext_x3f_99_))
{
goto v___jp_81_;
}
else
{
lean_object* v___y_100_; uint8_t v___y_101_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_73_);
v___y_100_ = _res.v0;
v___y_101_ = _res.v1;
}
lean_dec(v___y_100_);
goto v___jp_81_;
}
}
else
{
uint8_t v_tag_102_; 
lean_dec(v___x_80_);
lean_dec(v___y_76_);
lean_dec(v_kind_71_);
lean_dec(v_attrKind_69_);
v_tag_102_ = 1;
struct lean_results_1 _res = {v___y_97_, v_tag_102_};
return _res;
}
v___jp_81_:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_82_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4));
v___x_83_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7));
v___x_84_ = l_Lean_mkIdent(v_kind_71_);
v___x_85_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
lean_inc_n(v___x_80_, 2);
v___x_86_ = l_Lean_Syntax_node1(v___x_80_, v___x_85_, v___y_76_);
v___x_87_ = l_Lean_Syntax_node2(v___x_80_, v___x_83_, v___x_84_, v___x_86_);
v___x_88_ = l_Lean_Syntax_node2(v___x_80_, v___x_82_, v_attrKind_69_, v___x_87_);
if (!lean_is_scalar(v_attrs_x3f_70_))
{
lean_object* v_val_93_; lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v_tag_96_; 
v_val_93_ = lean_ctor_get(v_attrs_x3f_70_, 0);
v___x_94_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_val_93_);
v___x_95_ = lean_array_push(v___x_94_, v___x_88_);
v_tag_96_ = 0;
struct lean_results_1 _res = {v___x_95_, v_tag_96_};
return _res;
}
else
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v_tag_92_; 
v___x_89_ = lean_unsigned_to_nat(1u);
v___x_90_ = lean_mk_empty_array_with_capacity(v___x_89_);
v___x_91_ = lean_array_push(v___x_90_, v___x_88_);
v_tag_92_ = 0;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
}
}
else
{
uint8_t v_tag_103_; 
lean_dec(v___y_76_);
lean_dec(v_kind_71_);
lean_dec(v_attrKind_69_);
v_tag_103_ = 1;
struct lean_results_1 _res = {v___y_78_, v_tag_103_};
return _res;
}
}
else
{
uint8_t v_tag_104_; 
lean_dec(v_kind_71_);
lean_dec(v_attrKind_69_);
v_tag_104_ = 1;
struct lean_results_1 _res = {v___y_76_, v_tag_104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___boxed(lean_object* v_k_105_, lean_object* v_attrKind_106_, lean_object* v_attrs_x3f_107_, lean_object* v_kind_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_105_, v_attrKind_106_, v_attrs_x3f_107_, v_kind_108_, v___y_109_, v___y_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v_attrs_x3f_107_);
return v_res_112_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_113_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0);
v___x_115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
return v___x_115_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_116_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1);
v___x_117_ = lean_unsigned_to_nat(0u);
v___x_118_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v___x_117_);
lean_ctor_set(v___x_118_, 2, v___x_117_);
lean_ctor_set(v___x_118_, 3, v___x_117_);
lean_ctor_set(v___x_118_, 4, v___x_116_);
lean_ctor_set(v___x_118_, 5, v___x_116_);
lean_ctor_set(v___x_118_, 6, v___x_116_);
lean_ctor_set(v___x_118_, 7, v___x_116_);
lean_ctor_set(v___x_118_, 8, v___x_116_);
lean_ctor_set(v___x_118_, 9, v___x_116_);
lean_ctor_set(v___x_118_, 10, v___x_116_);
return v___x_118_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_119_ = lean_unsigned_to_nat(32u);
v___x_120_ = lean_mk_empty_array_with_capacity(v___x_119_);
v___x_121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
return v___x_121_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_122_ = ((size_t)5ULL);
v___x_123_ = lean_unsigned_to_nat(0u);
v___x_124_ = lean_unsigned_to_nat(32u);
v___x_125_ = lean_mk_empty_array_with_capacity(v___x_124_);
v___x_126_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3);
v___x_127_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v___x_125_);
lean_ctor_set(v___x_127_, 2, v___x_123_);
lean_ctor_set(v___x_127_, 3, v___x_123_);
lean_ctor_set_usize(v___x_127_, 4, v___x_122_);
return v___x_127_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_128_ = lean_box(1);
v___x_129_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4);
v___x_130_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1);
v___x_131_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_131_, 0, v___x_130_);
lean_ctor_set(v___x_131_, 1, v___x_129_);
lean_ctor_set(v___x_131_, 2, v___x_128_);
return v___x_131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(lean_object* v_msgData_132_, lean_object* v___y_133_){
_start:
{
lean_object* v___x_135_; lean_object* v_env_136_; uint8_t v___x_137_; lean_object* v_env_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v_scopes_141_; lean_object* v___x_142_; lean_object* v_opts_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v_tag_148_; 
v___x_135_ = lean_st_ref_get(v___y_133_);
v_env_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc_ref(v_env_136_);
lean_dec(v___x_135_);
v___x_137_ = 0;
v_env_138_ = l_Lean_Environment_setRecordingDeps(v_env_136_, v___x_137_);
v___x_139_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_140_ = lean_st_ref_get(v___y_133_);
v_scopes_141_ = lean_ctor_get(v___x_140_, 2);
lean_inc(v_scopes_141_);
lean_dec(v___x_140_);
v___x_142_ = l_List_head_x21___redArg(v___x_139_, v_scopes_141_);
lean_dec(v_scopes_141_);
v_opts_143_ = lean_ctor_get(v___x_142_, 1);
lean_inc_ref(v_opts_143_);
lean_dec(v___x_142_);
v___x_144_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2);
v___x_145_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5);
v___x_146_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_146_, 0, v_env_138_);
lean_ctor_set(v___x_146_, 1, v___x_144_);
lean_ctor_set(v___x_146_, 2, v___x_145_);
lean_ctor_set(v___x_146_, 3, v_opts_143_);
v___x_147_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
lean_ctor_set(v___x_147_, 1, v_msgData_132_);
v_tag_148_ = 0;
struct lean_results_1 _res = {v___x_147_, v_tag_148_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___boxed(lean_object* v_msgData_149_, lean_object* v___y_150_, lean_object* v___y_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msgData_149_, v___y_150_);
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
lean_dec(v___y_150_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7(lean_object* v_x_160_, lean_object* v_x_161_){
_start:
{
if (!lean_is_scalar(v_x_161_))
{
lean_object* v_head_162_; lean_object* v_tail_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_185_; 
v_head_162_ = lean_ctor_get(v_x_161_, 0);
v_tail_163_ = lean_ctor_get(v_x_161_, 1);
v_isSharedCheck_185_ = !lean_is_exclusive(v_x_161_);
if (v_isSharedCheck_185_ == 0)
{
v___x_165_ = v_x_161_;
v_isShared_166_ = v_isSharedCheck_185_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_tail_163_);
lean_inc(v_head_162_);
lean_dec(v_x_161_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_185_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v_before_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_183_; 
v_before_167_ = lean_ctor_get(v_head_162_, 0);
v_isSharedCheck_183_ = !lean_is_exclusive(v_head_162_);
if (v_isSharedCheck_183_ == 0)
{
lean_object* v_unused_184_; 
v_unused_184_ = lean_ctor_get(v_head_162_, 1);
lean_dec(v_unused_184_);
v___x_169_ = v_head_162_;
v_isShared_170_ = v_isSharedCheck_183_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_before_167_);
lean_dec(v_head_162_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_183_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_171_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0));
if (v_isShared_170_ == 0)
{
lean_ctor_set_tag(v___x_169_, 8);
lean_ctor_set(v___x_169_, 1, v___x_171_);
lean_ctor_set(v___x_169_, 0, v_x_160_);
v___x_173_ = v___x_169_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_x_160_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v___x_171_);
v___x_173_ = v_reuseFailAlloc_182_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3));
if (v_isShared_166_ == 0)
{
lean_ctor_set_tag(v___x_165_, 8);
lean_ctor_set(v___x_165_, 1, v___x_174_);
lean_ctor_set(v___x_165_, 0, v___x_173_);
v___x_176_ = v___x_165_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_173_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v___x_174_);
v___x_176_ = v_reuseFailAlloc_181_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_177_ = l_Lean_MessageData_ofSyntax(v_before_167_);
v___x_178_ = l_Lean_indentD(v___x_177_);
v___x_179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_176_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
v_x_160_ = v___x_179_;
v_x_161_ = v_tail_163_;
goto _start;
}
}
}
}
}
else
{
return v_x_160_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(lean_object* v_opts_186_, lean_object* v_opt_187_){
_start:
{
lean_object* v_name_188_; lean_object* v_defValue_189_; lean_object* v_map_190_; lean_object* v___x_191_; 
v_name_188_ = lean_ctor_get(v_opt_187_, 0);
v_defValue_189_ = lean_ctor_get(v_opt_187_, 1);
v_map_190_ = lean_ctor_get(v_opts_186_, 0);
v___x_191_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_190_, v_name_188_);
if (!lean_is_scalar(v___x_191_))
{
lean_object* v_val_193_; 
v_val_193_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v___x_191_, 1);
if (lean_obj_tag(v_val_193_) == 1)
{
uint8_t v_v_194_; 
v_v_194_ = lean_ctor_get_uint8(v_val_193_, 0);
lean_dec_ref_known(v_val_193_, 0);
return v_v_194_;
}
else
{
uint8_t v___x_195_; 
lean_dec(v_val_193_);
v___x_195_ = lean_unbox(v_defValue_189_);
return v___x_195_;
}
}
else
{
uint8_t v___x_192_; 
v___x_192_ = lean_unbox(v_defValue_189_);
return v___x_192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6___boxed(lean_object* v_opts_196_, lean_object* v_opt_197_){
_start:
{
uint8_t v_res_198_; lean_object* v_r_199_; 
v_res_198_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(v_opts_196_, v_opt_197_);
lean_dec_ref(v_opt_197_);
lean_dec_ref(v_opts_196_);
v_r_199_ = lean_box(v_res_198_);
return v_r_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(lean_object* v_msgData_205_, lean_object* v_macroStack_206_, lean_object* v___y_207_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v_scopes_211_; lean_object* v___x_212_; lean_object* v_opts_213_; lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_209_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_210_ = lean_st_ref_get(v___y_207_);
v_scopes_211_ = lean_ctor_get(v___x_210_, 2);
lean_inc(v_scopes_211_);
lean_dec(v___x_210_);
v___x_212_ = l_List_head_x21___redArg(v___x_209_, v_scopes_211_);
lean_dec(v_scopes_211_);
v_opts_213_ = lean_ctor_get(v___x_212_, 1);
lean_inc_ref(v_opts_213_);
lean_dec(v___x_212_);
v___x_214_ = l_Lean_Elab_pp_macroStack;
v___x_215_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(v_opts_213_, v___x_214_);
lean_dec_ref(v_opts_213_);
if (v___x_215_ == 0)
{
uint8_t v_tag_216_; 
lean_dec(v_macroStack_206_);
v_tag_216_ = 0;
struct lean_results_1 _res = {v_msgData_205_, v_tag_216_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_206_))
{
lean_object* v_head_218_; lean_object* v_after_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_234_; 
v_head_218_ = lean_ctor_get(v_macroStack_206_, 0);
lean_inc(v_head_218_);
v_after_219_ = lean_ctor_get(v_head_218_, 1);
v_isSharedCheck_234_ = !lean_is_exclusive(v_head_218_);
if (v_isSharedCheck_234_ == 0)
{
lean_object* v_unused_235_; 
v_unused_235_ = lean_ctor_get(v_head_218_, 0);
lean_dec(v_unused_235_);
v___x_221_ = v_head_218_;
v_isShared_222_ = v_isSharedCheck_234_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_after_219_);
lean_dec(v_head_218_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_234_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v___x_225_; 
v___x_223_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0));
if (v_isShared_222_ == 0)
{
lean_ctor_set_tag(v___x_221_, 8);
lean_ctor_set(v___x_221_, 1, v___x_223_);
lean_ctor_set(v___x_221_, 0, v_msgData_205_);
v___x_225_ = v___x_221_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_msgData_205_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v___x_223_);
v___x_225_ = v_reuseFailAlloc_233_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v_msgData_230_; lean_object* v___x_231_; uint8_t v_tag_232_; 
v___x_226_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2));
v___x_227_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_225_);
lean_ctor_set(v___x_227_, 1, v___x_226_);
v___x_228_ = l_Lean_MessageData_ofSyntax(v_after_219_);
v___x_229_ = l_Lean_indentD(v___x_228_);
v_msgData_230_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_230_, 0, v___x_227_);
lean_ctor_set(v_msgData_230_, 1, v___x_229_);
v___x_231_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7(v_msgData_230_, v_macroStack_206_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
}
else
{
uint8_t v_tag_217_; 
v_tag_217_ = 0;
struct lean_results_1 _res = {v_msgData_205_, v_tag_217_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___boxed(lean_object* v_msgData_236_, lean_object* v_macroStack_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(v_msgData_236_, v_macroStack_237_, v___y_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v___y_238_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(lean_object* v_msg_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v___y_245_; uint8_t v___y_246_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_242_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
lean_object* v_macroStack_247_; lean_object* v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; lean_object* v___y_251_; uint8_t v___y_252_; lean_object* v___x_253_; uint8_t v_tag_254_; 
v_macroStack_247_ = lean_ctor_get(v___y_242_, 4);
v___x_248_ = l_Lean_Elab_getBetterRef(v___y_245_, v_macroStack_247_);
lean_dec(v___y_245_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msg_241_, v___y_243_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
lean_inc(v_macroStack_247_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(v___y_249_, v_macroStack_247_, v___y_243_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_248_);
lean_ctor_set(v___x_253_, 1, v___y_251_);
v_tag_254_ = 1;
struct lean_results_1 _res = {v___x_253_, v_tag_254_};
return _res;
}
else
{
uint8_t v_tag_255_; 
lean_dec_ref(v_msg_241_);
v_tag_255_ = 1;
struct lean_results_1 _res = {v___y_245_, v_tag_255_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg___boxed(lean_object* v_msg_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v_msg_256_, v___y_257_, v___y_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(lean_object* v_ref_261_, lean_object* v_msg_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v___y_266_; uint8_t v___y_267_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_263_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v_fileName_268_; lean_object* v_fileMap_269_; lean_object* v_currRecDepth_270_; lean_object* v_cmdPos_271_; lean_object* v_macroStack_272_; lean_object* v_quotContext_x3f_273_; lean_object* v_currMacroScope_274_; lean_object* v_snap_x3f_275_; lean_object* v_cancelTk_x3f_276_; uint8_t v_suppressElabErrors_277_; uint8_t v_checkDeprecated_278_; lean_object* v_ref_279_; lean_object* v___x_280_; lean_object* v___y_281_; uint8_t v___y_282_; 
v_fileName_268_ = lean_ctor_get(v___y_263_, 0);
v_fileMap_269_ = lean_ctor_get(v___y_263_, 1);
v_currRecDepth_270_ = lean_ctor_get(v___y_263_, 2);
v_cmdPos_271_ = lean_ctor_get(v___y_263_, 3);
v_macroStack_272_ = lean_ctor_get(v___y_263_, 4);
v_quotContext_x3f_273_ = lean_ctor_get(v___y_263_, 5);
v_currMacroScope_274_ = lean_ctor_get(v___y_263_, 6);
v_snap_x3f_275_ = lean_ctor_get(v___y_263_, 8);
v_cancelTk_x3f_276_ = lean_ctor_get(v___y_263_, 9);
v_suppressElabErrors_277_ = lean_ctor_get_uint8(v___y_263_, sizeof(void*)*10);
v_checkDeprecated_278_ = lean_ctor_get_uint8(v___y_263_, sizeof(void*)*10 + 1);
v_ref_279_ = l_Lean_replaceRef(v_ref_261_, v___y_266_);
lean_dec(v___y_266_);
lean_inc(v_cancelTk_x3f_276_);
lean_inc(v_snap_x3f_275_);
lean_inc(v_currMacroScope_274_);
lean_inc(v_quotContext_x3f_273_);
lean_inc(v_macroStack_272_);
lean_inc(v_cmdPos_271_);
lean_inc(v_currRecDepth_270_);
lean_inc_ref(v_fileMap_269_);
lean_inc_ref(v_fileName_268_);
v___x_280_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_280_, 0, v_fileName_268_);
lean_ctor_set(v___x_280_, 1, v_fileMap_269_);
lean_ctor_set(v___x_280_, 2, v_currRecDepth_270_);
lean_ctor_set(v___x_280_, 3, v_cmdPos_271_);
lean_ctor_set(v___x_280_, 4, v_macroStack_272_);
lean_ctor_set(v___x_280_, 5, v_quotContext_x3f_273_);
lean_ctor_set(v___x_280_, 6, v_currMacroScope_274_);
lean_ctor_set(v___x_280_, 7, v_ref_279_);
lean_ctor_set(v___x_280_, 8, v_snap_x3f_275_);
lean_ctor_set(v___x_280_, 9, v_cancelTk_x3f_276_);
lean_ctor_set_uint8(v___x_280_, sizeof(void*)*10, v_suppressElabErrors_277_);
lean_ctor_set_uint8(v___x_280_, sizeof(void*)*10 + 1, v_checkDeprecated_278_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v_msg_262_, v___x_280_, v___y_264_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
lean_dec_ref_known(v___x_280_, 10);
struct lean_results_1 _res = {v___y_281_, v___y_282_};
return _res;
}
else
{
uint8_t v_tag_283_; 
lean_dec_ref(v_msg_262_);
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg___boxed(lean_object* v_ref_284_, lean_object* v_msg_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_ref_284_, v_msg_285_, v___y_286_, v___y_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v_ref_284_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(lean_object* v_k_291_, size_t v_sz_292_, size_t v_i_293_, lean_object* v_bs_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
uint8_t v___x_298_; 
v___x_298_ = lean_usize_dec_lt(v_i_293_, v_sz_292_);
if (v___x_298_ == 0)
{
uint8_t v_tag_299_; 
lean_dec(v_k_291_);
v_tag_299_ = 0;
struct lean_results_1 _res = {v_bs_294_, v_tag_299_};
return _res;
}
else
{
lean_object* v___x_300_; lean_object* v_v_301_; lean_object* v___x_302_; lean_object* v_bs_x27_303_; lean_object* v___y_304_; uint8_t v___y_305_; 
v___x_300_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0));
v_v_301_ = lean_array_uget(v_bs_294_, v_i_293_);
v___x_302_ = lean_unsigned_to_nat(0u);
v_bs_x27_303_ = lean_array_uset(v_bs_294_, v_i_293_, v___x_302_);
lean_inc(v_k_291_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_checkRuleAltKind(v___x_300_, v_k_291_, v_v_301_, v___y_295_, v___y_296_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
size_t v___x_306_; size_t v___x_307_; lean_object* v___x_308_; 
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_add(v_i_293_, v___x_306_);
v___x_308_ = lean_array_uset(v_bs_x27_303_, v_i_293_, v___y_304_);
v_i_293_ = v___x_307_;
v_bs_294_ = v___x_308_;
goto _start;
}
else
{
uint8_t v_tag_311_; 
lean_dec_ref(v_bs_x27_303_);
lean_dec(v_k_291_);
v_tag_311_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_311_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___boxed(lean_object* v_k_312_, lean_object* v_sz_313_, lean_object* v_i_314_, lean_object* v_bs_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
size_t v_sz_boxed_319_; size_t v_i_boxed_320_; lean_object* v_res_321_; 
v_sz_boxed_319_ = lean_unbox_usize(v_sz_313_);
lean_dec(v_sz_313_);
v_i_boxed_320_ = lean_unbox_usize(v_i_314_);
lean_dec(v_i_314_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(v_k_312_, v_sz_boxed_319_, v_i_boxed_320_, v_bs_315_, v___y_316_, v___y_317_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
return v_res_321_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5(void){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__4));
v___x_328_ = l_String_toRawSubstring_x27(v___x_327_);
return v___x_328_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__9(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__8));
v___x_334_ = l_String_toRawSubstring_x27(v___x_333_);
return v___x_334_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16(void){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__15));
v___x_342_ = l_String_toRawSubstring_x27(v___x_341_);
return v___x_342_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_358_ = l_String_toRawSubstring_x27(v___x_357_);
return v___x_358_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36(void){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Array_mkArray0___redArg();
return v___x_369_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__39(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__38));
v___x_374_ = l_String_toRawSubstring_x27(v___x_373_);
return v___x_374_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__42(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__41));
v___x_378_ = l_String_toRawSubstring_x27(v___x_377_);
return v___x_378_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__46(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__45));
v___x_384_ = l_String_toRawSubstring_x27(v___x_383_);
return v___x_384_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__49(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__48));
v___x_388_ = l_String_toRawSubstring_x27(v___x_387_);
return v___x_388_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__52(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__51));
v___x_392_ = l_String_toRawSubstring_x27(v___x_391_);
return v___x_392_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__55(void){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_396_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__54));
v___x_397_ = l_String_toRawSubstring_x27(v___x_396_);
return v___x_397_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__62(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__61));
v___x_407_ = l_Lean_stringToMessageData(v___x_406_);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__64(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__63));
v___x_410_ = l_Lean_stringToMessageData(v___x_409_);
return v___x_410_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__76(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__75));
v___x_428_ = l_Lean_stringToMessageData(v___x_427_);
return v___x_428_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__78(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__77));
v___x_431_ = l_Lean_stringToMessageData(v___x_430_);
return v___x_431_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__82(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__81));
v___x_437_ = l_Lean_stringToMessageData(v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRulesAux(lean_object* v_doc_x3f_438_, lean_object* v_attrs_x3f_439_, lean_object* v_attrKind_440_, lean_object* v_k_441_, lean_object* v_cat_x3f_442_, lean_object* v_expty_x3f_443_, lean_object* v_alts_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
size_t v_sz_448_; size_t v___x_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
v_sz_448_ = lean_array_size(v_alts_444_);
v___x_449_ = ((size_t)0ULL);
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(v_k_441_, v_sz_448_, v___x_449_, v_alts_444_, v_a_445_, v_a_446_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_457_; lean_object* v___y_458_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v___y_464_; lean_object* v___y_465_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v_a_577_; lean_object* v___y_588_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v_a_729_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v_a_842_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; uint8_t v___y_857_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v_a_998_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v_a_1112_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v_a_1245_; lean_object* v_catName_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; 
if (lean_obj_tag(v_cat_x3f_442_) == 1)
{
lean_object* v_val_1361_; lean_object* v___x_1362_; 
v_val_1361_ = lean_ctor_get(v_cat_x3f_442_, 0);
v___x_1362_ = l_Lean_TSyntax_getId(v_val_1361_);
v_catName_1256_ = v___x_1362_;
v___y_1257_ = v_a_445_;
v___y_1258_ = v_a_446_;
goto v___jp_1255_;
}
else
{
if (lean_obj_tag(v_expty_x3f_443_) == 1)
{
lean_object* v___x_1363_; 
v___x_1363_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__58));
v_catName_1256_ = v___x_1363_;
v___y_1257_ = v_a_445_;
v___y_1258_ = v_a_446_;
goto v___jp_1255_;
}
else
{
lean_object* v___x_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; uint8_t v_tag_1367_; 
lean_dec(v___y_450_);
lean_dec(v_expty_x3f_443_);
lean_dec(v_k_441_);
lean_dec(v_attrKind_440_);
lean_dec(v_doc_x3f_438_);
v___x_1364_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__82, &l_Lean_Elab_Command_elabElabRulesAux___closed__82_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__82);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v___x_1364_, v_a_445_, v_a_446_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1367_};
return _res;
}
}
v___jp_452_:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v_tag_570_; 
lean_inc_ref_n(v___y_463_, 4);
v___x_466_ = l_Array_append___redArg(v___y_463_, v___y_465_);
lean_dec_ref(v___y_465_);
lean_inc_n(v___y_453_, 10);
lean_inc_n(v___y_462_, 35);
v___x_467_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_467_, 0, v___y_462_);
lean_ctor_set(v___x_467_, 1, v___y_453_);
lean_ctor_set(v___x_467_, 2, v___x_466_);
v___x_468_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_469_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_470_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_461_, 11);
v___x_471_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_470_);
v___x_472_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_473_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_473_, 0, v___y_462_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
v___x_474_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_475_ = l_Lean_Syntax_SepArray_ofElems(v___x_474_, v___y_464_);
lean_dec_ref(v___y_464_);
v___x_476_ = l_Array_append___redArg(v___y_463_, v___x_475_);
lean_dec_ref(v___x_475_);
v___x_477_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_477_, 0, v___y_462_);
lean_ctor_set(v___x_477_, 1, v___y_453_);
lean_ctor_set(v___x_477_, 2, v___x_476_);
v___x_478_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_479_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_479_, 0, v___y_462_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
v___x_480_ = l_Lean_Syntax_node3(v___y_462_, v___x_471_, v___x_473_, v___x_477_, v___x_479_);
v___x_481_ = l_Lean_Syntax_node1(v___y_462_, v___y_453_, v___x_480_);
lean_inc_ref(v___y_457_);
v___x_482_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_482_, 0, v___y_462_);
lean_ctor_set(v___x_482_, 1, v___y_457_);
v___x_483_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_484_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_455_, 3);
lean_inc_n(v___y_454_, 3);
v___x_485_ = l_Lean_addMacroScope(v___y_454_, v___x_484_, v___y_455_);
v___x_486_ = lean_box(0);
v___x_487_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_487_, 0, v___y_462_);
lean_ctor_set(v___x_487_, 1, v___x_483_);
lean_ctor_set(v___x_487_, 2, v___x_485_);
lean_ctor_set(v___x_487_, 3, v___x_486_);
v___x_488_ = l_Lean_mkIdent(v_k_441_);
v___x_489_ = l_Lean_Syntax_node2(v___y_462_, v___y_453_, v___x_487_, v___x_488_);
v___x_490_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_491_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_491_, 0, v___y_462_);
lean_ctor_set(v___x_491_, 1, v___x_490_);
v___x_492_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__9, &l_Lean_Elab_Command_elabElabRulesAux___closed__9_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__9);
v___x_493_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__10));
v___x_494_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__11));
lean_inc_ref_n(v___y_456_, 2);
v___x_495_ = l_Lean_Name_mkStr4(v___y_461_, v___y_456_, v___x_493_, v___x_494_);
lean_inc(v___x_495_);
v___x_496_ = l_Lean_addMacroScope(v___y_454_, v___x_495_, v___y_455_);
v___x_497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_495_);
lean_ctor_set(v___x_497_, 1, v___x_486_);
v___x_498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v___x_486_);
v___x_499_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_499_, 0, v___y_462_);
lean_ctor_set(v___x_499_, 1, v___x_492_);
lean_ctor_set(v___x_499_, 2, v___x_496_);
lean_ctor_set(v___x_499_, 3, v___x_498_);
v___x_500_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_501_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_501_, 0, v___y_462_);
lean_ctor_set(v___x_501_, 1, v___x_500_);
v___x_502_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_503_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_502_);
v___x_504_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_504_, 0, v___y_462_);
lean_ctor_set(v___x_504_, 1, v___x_502_);
v___x_505_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_506_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_505_);
v___x_507_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_508_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_509_ = l_Lean_addMacroScope(v___y_454_, v___x_508_, v___y_455_);
v___x_510_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_510_, 0, v___y_462_);
lean_ctor_set(v___x_510_, 1, v___x_507_);
lean_ctor_set(v___x_510_, 2, v___x_509_);
lean_ctor_set(v___x_510_, 3, v___x_486_);
lean_inc_ref(v___x_510_);
v___x_511_ = l_Lean_Syntax_node2(v___y_462_, v___y_453_, v___x_510_, v___y_458_);
v___x_512_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_512_, 0, v___y_462_);
lean_ctor_set(v___x_512_, 1, v___y_453_);
lean_ctor_set(v___x_512_, 2, v___y_463_);
v___x_513_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_514_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_514_, 0, v___y_462_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
v___x_515_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_516_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_515_);
v___x_517_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_517_, 0, v___y_462_);
lean_ctor_set(v___x_517_, 1, v___x_515_);
v___x_518_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_519_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_518_);
lean_inc_ref_n(v___x_512_, 3);
v___x_520_ = l_Lean_Syntax_node2(v___y_462_, v___x_519_, v___x_512_, v___x_510_);
v___x_521_ = l_Lean_Syntax_node1(v___y_462_, v___y_453_, v___x_520_);
v___x_522_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_523_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_523_, 0, v___y_462_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
v___x_524_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_525_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_524_);
v___x_526_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_527_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_526_);
v___x_528_ = l_Array_append___redArg(v___y_463_, v___y_450_);
lean_dec(v___y_450_);
v___x_529_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_530_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_530_, 0, v___y_462_);
lean_ctor_set(v___x_530_, 1, v___x_529_);
v___x_531_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_532_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_531_);
v___x_533_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_534_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_534_, 0, v___y_462_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
v___x_535_ = l_Lean_Syntax_node1(v___y_462_, v___x_532_, v___x_534_);
v___x_536_ = l_Lean_Syntax_node1(v___y_462_, v___y_453_, v___x_535_);
v___x_537_ = l_Lean_Syntax_node1(v___y_462_, v___y_453_, v___x_536_);
v___x_538_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_539_ = l_Lean_Name_mkStr4(v___y_461_, v___x_468_, v___x_469_, v___x_538_);
v___x_540_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_541_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_541_, 0, v___y_462_);
lean_ctor_set(v___x_541_, 1, v___x_540_);
v___x_542_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_543_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_544_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_545_ = l_Lean_addMacroScope(v___y_454_, v___x_544_, v___y_455_);
v___x_546_ = l_Lean_Name_mkStr3(v___y_461_, v___y_456_, v___x_542_);
v___x_547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
lean_ctor_set(v___x_547_, 1, v___x_486_);
v___x_548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
lean_ctor_set(v___x_548_, 1, v___x_486_);
v___x_549_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_549_, 0, v___y_462_);
lean_ctor_set(v___x_549_, 1, v___x_543_);
lean_ctor_set(v___x_549_, 2, v___x_545_);
lean_ctor_set(v___x_549_, 3, v___x_548_);
v___x_550_ = l_Lean_Syntax_node2(v___y_462_, v___x_539_, v___x_541_, v___x_549_);
lean_inc_ref(v___x_514_);
v___x_551_ = l_Lean_Syntax_node4(v___y_462_, v___x_527_, v___x_530_, v___x_537_, v___x_514_, v___x_550_);
v___x_552_ = lean_array_push(v___x_528_, v___x_551_);
v___x_553_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_553_, 0, v___y_462_);
lean_ctor_set(v___x_553_, 1, v___y_453_);
lean_ctor_set(v___x_553_, 2, v___x_552_);
v___x_554_ = l_Lean_Syntax_node1(v___y_462_, v___x_525_, v___x_553_);
v___x_555_ = l_Lean_Syntax_node6(v___y_462_, v___x_516_, v___x_517_, v___x_512_, v___x_512_, v___x_521_, v___x_523_, v___x_554_);
v___x_556_ = l_Lean_Syntax_node4(v___y_462_, v___x_506_, v___x_511_, v___x_512_, v___x_514_, v___x_555_);
v___x_557_ = l_Lean_Syntax_node2(v___y_462_, v___x_503_, v___x_504_, v___x_556_);
v___x_558_ = lean_unsigned_to_nat(9u);
v___x_559_ = lean_mk_empty_array_with_capacity(v___x_558_);
v___x_560_ = lean_array_push(v___x_559_, v___x_467_);
v___x_561_ = lean_array_push(v___x_560_, v___x_481_);
v___x_562_ = lean_array_push(v___x_561_, v___y_459_);
v___x_563_ = lean_array_push(v___x_562_, v___x_482_);
v___x_564_ = lean_array_push(v___x_563_, v___x_489_);
v___x_565_ = lean_array_push(v___x_564_, v___x_491_);
v___x_566_ = lean_array_push(v___x_565_, v___x_499_);
v___x_567_ = lean_array_push(v___x_566_, v___x_501_);
v___x_568_ = lean_array_push(v___x_567_, v___x_557_);
lean_inc(v___y_460_);
v___x_569_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_569_, 0, v___y_462_);
lean_ctor_set(v___x_569_, 1, v___y_460_);
lean_ctor_set(v___x_569_, 2, v___x_568_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
v___jp_571_:
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_578_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_579_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_580_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_581_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_582_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_583_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_438_) == 1)
{
lean_object* v_val_584_; lean_object* v___x_585_; 
v_val_584_ = lean_ctor_get(v_doc_x3f_438_, 0);
lean_inc(v_val_584_);
lean_dec_ref_known(v_doc_x3f_438_, 1);
v___x_585_ = l_Array_mkArray1___redArg(v_val_584_);
v___y_453_ = v___x_582_;
v___y_454_ = v_a_577_;
v___y_455_ = v___y_572_;
v___y_456_ = v___x_579_;
v___y_457_ = v___x_580_;
v___y_458_ = v___y_575_;
v___y_459_ = v___y_576_;
v___y_460_ = v___x_581_;
v___y_461_ = v___x_578_;
v___y_462_ = v___y_573_;
v___y_463_ = v___x_583_;
v___y_464_ = v___y_574_;
v___y_465_ = v___x_585_;
goto v___jp_452_;
}
else
{
lean_object* v___x_586_; 
lean_dec(v_doc_x3f_438_);
v___x_586_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_453_ = v___x_582_;
v___y_454_ = v_a_577_;
v___y_455_ = v___y_572_;
v___y_456_ = v___x_579_;
v___y_457_ = v___x_580_;
v___y_458_ = v___y_575_;
v___y_459_ = v___y_576_;
v___y_460_ = v___x_581_;
v___y_461_ = v___x_578_;
v___y_462_ = v___y_573_;
v___y_463_ = v___x_583_;
v___y_464_ = v___y_574_;
v___y_465_ = v___x_586_;
goto v___jp_452_;
}
}
v___jp_587_:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v_tag_722_; 
lean_inc_ref_n(v___y_589_, 4);
v___x_601_ = l_Array_append___redArg(v___y_589_, v___y_600_);
lean_dec_ref(v___y_600_);
lean_inc_n(v___y_598_, 12);
lean_inc_n(v___y_597_, 42);
v___x_602_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_602_, 0, v___y_597_);
lean_ctor_set(v___x_602_, 1, v___y_598_);
lean_ctor_set(v___x_602_, 2, v___x_601_);
v___x_603_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_604_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_605_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_594_, 13);
v___x_606_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_605_);
v___x_607_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_608_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_608_, 0, v___y_597_);
lean_ctor_set(v___x_608_, 1, v___x_607_);
v___x_609_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_610_ = l_Lean_Syntax_SepArray_ofElems(v___x_609_, v___y_591_);
lean_dec_ref(v___y_591_);
v___x_611_ = l_Array_append___redArg(v___y_589_, v___x_610_);
lean_dec_ref(v___x_610_);
v___x_612_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_612_, 0, v___y_597_);
lean_ctor_set(v___x_612_, 1, v___y_598_);
lean_ctor_set(v___x_612_, 2, v___x_611_);
v___x_613_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_614_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_614_, 0, v___y_597_);
lean_ctor_set(v___x_614_, 1, v___x_613_);
v___x_615_ = l_Lean_Syntax_node3(v___y_597_, v___x_606_, v___x_608_, v___x_612_, v___x_614_);
v___x_616_ = l_Lean_Syntax_node1(v___y_597_, v___y_598_, v___x_615_);
lean_inc_ref(v___y_590_);
v___x_617_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_617_, 0, v___y_597_);
lean_ctor_set(v___x_617_, 1, v___y_590_);
v___x_618_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_619_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_596_, 5);
lean_inc_n(v___y_595_, 5);
v___x_620_ = l_Lean_addMacroScope(v___y_595_, v___x_619_, v___y_596_);
v___x_621_ = lean_box(0);
v___x_622_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_622_, 0, v___y_597_);
lean_ctor_set(v___x_622_, 1, v___x_618_);
lean_ctor_set(v___x_622_, 2, v___x_620_);
lean_ctor_set(v___x_622_, 3, v___x_621_);
v___x_623_ = l_Lean_mkIdent(v_k_441_);
v___x_624_ = l_Lean_Syntax_node2(v___y_597_, v___y_598_, v___x_622_, v___x_623_);
v___x_625_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_626_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_626_, 0, v___y_597_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
v___x_627_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__39, &l_Lean_Elab_Command_elabElabRulesAux___closed__39_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__39);
v___x_628_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__40));
lean_inc_ref_n(v___y_599_, 3);
v___x_629_ = l_Lean_Name_mkStr4(v___y_594_, v___y_599_, v___x_604_, v___x_628_);
lean_inc(v___x_629_);
v___x_630_ = l_Lean_addMacroScope(v___y_595_, v___x_629_, v___y_596_);
v___x_631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_629_);
lean_ctor_set(v___x_631_, 1, v___x_621_);
v___x_632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_621_);
v___x_633_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_633_, 0, v___y_597_);
lean_ctor_set(v___x_633_, 1, v___x_627_);
lean_ctor_set(v___x_633_, 2, v___x_630_);
lean_ctor_set(v___x_633_, 3, v___x_632_);
v___x_634_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_635_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_635_, 0, v___y_597_);
lean_ctor_set(v___x_635_, 1, v___x_634_);
v___x_636_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_637_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_636_);
v___x_638_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_638_, 0, v___y_597_);
lean_ctor_set(v___x_638_, 1, v___x_636_);
v___x_639_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_640_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_639_);
v___x_641_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_642_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_643_ = l_Lean_addMacroScope(v___y_595_, v___x_642_, v___y_596_);
v___x_644_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_644_, 0, v___y_597_);
lean_ctor_set(v___x_644_, 1, v___x_641_);
lean_ctor_set(v___x_644_, 2, v___x_643_);
lean_ctor_set(v___x_644_, 3, v___x_621_);
v___x_645_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__42, &l_Lean_Elab_Command_elabElabRulesAux___closed__42_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__42);
v___x_646_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__43));
v___x_647_ = l_Lean_addMacroScope(v___y_595_, v___x_646_, v___y_596_);
v___x_648_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_648_, 0, v___y_597_);
lean_ctor_set(v___x_648_, 1, v___x_645_);
lean_ctor_set(v___x_648_, 2, v___x_647_);
lean_ctor_set(v___x_648_, 3, v___x_621_);
lean_inc_ref(v___x_648_);
lean_inc_ref(v___x_644_);
v___x_649_ = l_Lean_Syntax_node2(v___y_597_, v___y_598_, v___x_644_, v___x_648_);
v___x_650_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_650_, 0, v___y_597_);
lean_ctor_set(v___x_650_, 1, v___y_598_);
lean_ctor_set(v___x_650_, 2, v___y_589_);
v___x_651_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_652_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_652_, 0, v___y_597_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
v___x_653_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__44));
v___x_654_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_653_);
v___x_655_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__46, &l_Lean_Elab_Command_elabElabRulesAux___closed__46_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__46);
v___x_656_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__47));
v___x_657_ = l_Lean_Name_mkStr4(v___y_594_, v___y_599_, v___x_604_, v___x_656_);
lean_inc(v___x_657_);
v___x_658_ = l_Lean_addMacroScope(v___y_595_, v___x_657_, v___y_596_);
v___x_659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_659_, 0, v___x_657_);
lean_ctor_set(v___x_659_, 1, v___x_621_);
v___x_660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_659_);
lean_ctor_set(v___x_660_, 1, v___x_621_);
v___x_661_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_661_, 0, v___y_597_);
lean_ctor_set(v___x_661_, 1, v___x_655_);
lean_ctor_set(v___x_661_, 2, v___x_658_);
lean_ctor_set(v___x_661_, 3, v___x_660_);
v___x_662_ = l_Lean_Syntax_node1(v___y_597_, v___y_598_, v___y_592_);
v___x_663_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_664_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_663_);
v___x_665_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_665_, 0, v___y_597_);
lean_ctor_set(v___x_665_, 1, v___x_663_);
v___x_666_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_667_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_666_);
lean_inc_ref_n(v___x_650_, 4);
v___x_668_ = l_Lean_Syntax_node2(v___y_597_, v___x_667_, v___x_650_, v___x_644_);
v___x_669_ = l_Lean_Syntax_node1(v___y_597_, v___y_598_, v___x_668_);
v___x_670_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_671_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_671_, 0, v___y_597_);
lean_ctor_set(v___x_671_, 1, v___x_670_);
v___x_672_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_673_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_672_);
v___x_674_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_675_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_674_);
v___x_676_ = l_Array_append___redArg(v___y_589_, v___y_450_);
lean_dec(v___y_450_);
v___x_677_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_678_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_678_, 0, v___y_597_);
lean_ctor_set(v___x_678_, 1, v___x_677_);
v___x_679_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_680_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_679_);
v___x_681_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_682_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_682_, 0, v___y_597_);
lean_ctor_set(v___x_682_, 1, v___x_681_);
v___x_683_ = l_Lean_Syntax_node1(v___y_597_, v___x_680_, v___x_682_);
v___x_684_ = l_Lean_Syntax_node1(v___y_597_, v___y_598_, v___x_683_);
v___x_685_ = l_Lean_Syntax_node1(v___y_597_, v___y_598_, v___x_684_);
v___x_686_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_687_ = l_Lean_Name_mkStr4(v___y_594_, v___x_603_, v___x_604_, v___x_686_);
v___x_688_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_689_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_689_, 0, v___y_597_);
lean_ctor_set(v___x_689_, 1, v___x_688_);
v___x_690_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_691_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_692_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_693_ = l_Lean_addMacroScope(v___y_595_, v___x_692_, v___y_596_);
v___x_694_ = l_Lean_Name_mkStr3(v___y_594_, v___y_599_, v___x_690_);
v___x_695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_695_, 0, v___x_694_);
lean_ctor_set(v___x_695_, 1, v___x_621_);
v___x_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___x_621_);
v___x_697_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_697_, 0, v___y_597_);
lean_ctor_set(v___x_697_, 1, v___x_691_);
lean_ctor_set(v___x_697_, 2, v___x_693_);
lean_ctor_set(v___x_697_, 3, v___x_696_);
v___x_698_ = l_Lean_Syntax_node2(v___y_597_, v___x_687_, v___x_689_, v___x_697_);
lean_inc_ref_n(v___x_652_, 2);
v___x_699_ = l_Lean_Syntax_node4(v___y_597_, v___x_675_, v___x_678_, v___x_685_, v___x_652_, v___x_698_);
v___x_700_ = lean_array_push(v___x_676_, v___x_699_);
v___x_701_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_701_, 0, v___y_597_);
lean_ctor_set(v___x_701_, 1, v___y_598_);
lean_ctor_set(v___x_701_, 2, v___x_700_);
v___x_702_ = l_Lean_Syntax_node1(v___y_597_, v___x_673_, v___x_701_);
v___x_703_ = l_Lean_Syntax_node6(v___y_597_, v___x_664_, v___x_665_, v___x_650_, v___x_650_, v___x_669_, v___x_671_, v___x_702_);
lean_inc(v___x_640_);
v___x_704_ = l_Lean_Syntax_node4(v___y_597_, v___x_640_, v___x_662_, v___x_650_, v___x_652_, v___x_703_);
lean_inc_ref(v___x_638_);
lean_inc(v___x_637_);
v___x_705_ = l_Lean_Syntax_node2(v___y_597_, v___x_637_, v___x_638_, v___x_704_);
v___x_706_ = l_Lean_Syntax_node2(v___y_597_, v___y_598_, v___x_648_, v___x_705_);
v___x_707_ = l_Lean_Syntax_node2(v___y_597_, v___x_654_, v___x_661_, v___x_706_);
v___x_708_ = l_Lean_Syntax_node4(v___y_597_, v___x_640_, v___x_649_, v___x_650_, v___x_652_, v___x_707_);
v___x_709_ = l_Lean_Syntax_node2(v___y_597_, v___x_637_, v___x_638_, v___x_708_);
v___x_710_ = lean_unsigned_to_nat(9u);
v___x_711_ = lean_mk_empty_array_with_capacity(v___x_710_);
v___x_712_ = lean_array_push(v___x_711_, v___x_602_);
v___x_713_ = lean_array_push(v___x_712_, v___x_616_);
v___x_714_ = lean_array_push(v___x_713_, v___y_593_);
v___x_715_ = lean_array_push(v___x_714_, v___x_617_);
v___x_716_ = lean_array_push(v___x_715_, v___x_624_);
v___x_717_ = lean_array_push(v___x_716_, v___x_626_);
v___x_718_ = lean_array_push(v___x_717_, v___x_633_);
v___x_719_ = lean_array_push(v___x_718_, v___x_635_);
v___x_720_ = lean_array_push(v___x_719_, v___x_709_);
lean_inc(v___y_588_);
v___x_721_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_721_, 0, v___y_597_);
lean_ctor_set(v___x_721_, 1, v___y_588_);
lean_ctor_set(v___x_721_, 2, v___x_720_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_721_, v_tag_722_};
return _res;
}
v___jp_723_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_730_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_731_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_732_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_733_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_734_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_735_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_438_) == 1)
{
lean_object* v_val_736_; lean_object* v___x_737_; 
v_val_736_ = lean_ctor_get(v_doc_x3f_438_, 0);
lean_inc(v_val_736_);
lean_dec_ref_known(v_doc_x3f_438_, 1);
v___x_737_ = l_Array_mkArray1___redArg(v_val_736_);
v___y_588_ = v___x_733_;
v___y_589_ = v___x_735_;
v___y_590_ = v___x_732_;
v___y_591_ = v___y_725_;
v___y_592_ = v___y_727_;
v___y_593_ = v___y_728_;
v___y_594_ = v___x_730_;
v___y_595_ = v_a_729_;
v___y_596_ = v___y_724_;
v___y_597_ = v___y_726_;
v___y_598_ = v___x_734_;
v___y_599_ = v___x_731_;
v___y_600_ = v___x_737_;
goto v___jp_587_;
}
else
{
lean_object* v___x_738_; 
lean_dec(v_doc_x3f_438_);
v___x_738_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_588_ = v___x_733_;
v___y_589_ = v___x_735_;
v___y_590_ = v___x_732_;
v___y_591_ = v___y_725_;
v___y_592_ = v___y_727_;
v___y_593_ = v___y_728_;
v___y_594_ = v___x_730_;
v___y_595_ = v_a_729_;
v___y_596_ = v___y_724_;
v___y_597_ = v___y_726_;
v___y_598_ = v___x_734_;
v___y_599_ = v___x_731_;
v___y_600_ = v___x_738_;
goto v___jp_587_;
}
}
v___jp_739_:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v_tag_836_; 
lean_inc_ref_n(v___y_749_, 3);
v___x_752_ = l_Array_append___redArg(v___y_749_, v___y_751_);
lean_dec_ref(v___y_751_);
lean_inc_n(v___y_750_, 7);
lean_inc_n(v___y_743_, 26);
v___x_753_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_753_, 0, v___y_743_);
lean_ctor_set(v___x_753_, 1, v___y_750_);
lean_ctor_set(v___x_753_, 2, v___x_752_);
v___x_754_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_755_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_756_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_742_, 8);
v___x_757_ = l_Lean_Name_mkStr4(v___y_742_, v___x_754_, v___x_755_, v___x_756_);
v___x_758_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_759_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_759_, 0, v___y_743_);
lean_ctor_set(v___x_759_, 1, v___x_758_);
v___x_760_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_761_ = l_Lean_Syntax_SepArray_ofElems(v___x_760_, v___y_746_);
lean_dec_ref(v___y_746_);
v___x_762_ = l_Array_append___redArg(v___y_749_, v___x_761_);
lean_dec_ref(v___x_761_);
v___x_763_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_763_, 0, v___y_743_);
lean_ctor_set(v___x_763_, 1, v___y_750_);
lean_ctor_set(v___x_763_, 2, v___x_762_);
v___x_764_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_765_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_765_, 0, v___y_743_);
lean_ctor_set(v___x_765_, 1, v___x_764_);
v___x_766_ = l_Lean_Syntax_node3(v___y_743_, v___x_757_, v___x_759_, v___x_763_, v___x_765_);
v___x_767_ = l_Lean_Syntax_node1(v___y_743_, v___y_750_, v___x_766_);
lean_inc_ref(v___y_747_);
v___x_768_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_768_, 0, v___y_743_);
lean_ctor_set(v___x_768_, 1, v___y_747_);
v___x_769_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_770_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_740_, 2);
lean_inc_n(v___y_745_, 2);
v___x_771_ = l_Lean_addMacroScope(v___y_745_, v___x_770_, v___y_740_);
v___x_772_ = lean_box(0);
v___x_773_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_773_, 0, v___y_743_);
lean_ctor_set(v___x_773_, 1, v___x_769_);
lean_ctor_set(v___x_773_, 2, v___x_771_);
lean_ctor_set(v___x_773_, 3, v___x_772_);
v___x_774_ = l_Lean_mkIdent(v_k_441_);
v___x_775_ = l_Lean_Syntax_node2(v___y_743_, v___y_750_, v___x_773_, v___x_774_);
v___x_776_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_777_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_777_, 0, v___y_743_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__49, &l_Lean_Elab_Command_elabElabRulesAux___closed__49_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__49);
v___x_779_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__50));
lean_inc_ref_n(v___y_744_, 2);
v___x_780_ = l_Lean_Name_mkStr4(v___y_742_, v___y_744_, v___x_779_, v___x_779_);
lean_inc(v___x_780_);
v___x_781_ = l_Lean_addMacroScope(v___y_745_, v___x_780_, v___y_740_);
v___x_782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_782_, 0, v___x_780_);
lean_ctor_set(v___x_782_, 1, v___x_772_);
v___x_783_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
lean_ctor_set(v___x_783_, 1, v___x_772_);
v___x_784_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_784_, 0, v___y_743_);
lean_ctor_set(v___x_784_, 1, v___x_778_);
lean_ctor_set(v___x_784_, 2, v___x_781_);
lean_ctor_set(v___x_784_, 3, v___x_783_);
v___x_785_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_786_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_786_, 0, v___y_743_);
lean_ctor_set(v___x_786_, 1, v___x_785_);
v___x_787_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_788_ = l_Lean_Name_mkStr4(v___y_742_, v___x_754_, v___x_755_, v___x_787_);
v___x_789_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_789_, 0, v___y_743_);
lean_ctor_set(v___x_789_, 1, v___x_787_);
v___x_790_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_791_ = l_Lean_Name_mkStr4(v___y_742_, v___x_754_, v___x_755_, v___x_790_);
v___x_792_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_793_ = l_Lean_Name_mkStr4(v___y_742_, v___x_754_, v___x_755_, v___x_792_);
v___x_794_ = l_Array_append___redArg(v___y_749_, v___y_450_);
lean_dec(v___y_450_);
v___x_795_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_796_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_796_, 0, v___y_743_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v___x_797_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_798_ = l_Lean_Name_mkStr4(v___y_742_, v___x_754_, v___x_755_, v___x_797_);
v___x_799_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_800_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_800_, 0, v___y_743_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
v___x_801_ = l_Lean_Syntax_node1(v___y_743_, v___x_798_, v___x_800_);
v___x_802_ = l_Lean_Syntax_node1(v___y_743_, v___y_750_, v___x_801_);
v___x_803_ = l_Lean_Syntax_node1(v___y_743_, v___y_750_, v___x_802_);
v___x_804_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_805_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_805_, 0, v___y_743_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
v___x_806_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_807_ = l_Lean_Name_mkStr4(v___y_742_, v___x_754_, v___x_755_, v___x_806_);
v___x_808_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_809_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_809_, 0, v___y_743_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v___x_810_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_811_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_812_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_813_ = l_Lean_addMacroScope(v___y_745_, v___x_812_, v___y_740_);
v___x_814_ = l_Lean_Name_mkStr3(v___y_742_, v___y_744_, v___x_810_);
v___x_815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v___x_772_);
v___x_816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
lean_ctor_set(v___x_816_, 1, v___x_772_);
v___x_817_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_817_, 0, v___y_743_);
lean_ctor_set(v___x_817_, 1, v___x_811_);
lean_ctor_set(v___x_817_, 2, v___x_813_);
lean_ctor_set(v___x_817_, 3, v___x_816_);
v___x_818_ = l_Lean_Syntax_node2(v___y_743_, v___x_807_, v___x_809_, v___x_817_);
v___x_819_ = l_Lean_Syntax_node4(v___y_743_, v___x_793_, v___x_796_, v___x_803_, v___x_805_, v___x_818_);
v___x_820_ = lean_array_push(v___x_794_, v___x_819_);
v___x_821_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_821_, 0, v___y_743_);
lean_ctor_set(v___x_821_, 1, v___y_750_);
lean_ctor_set(v___x_821_, 2, v___x_820_);
v___x_822_ = l_Lean_Syntax_node1(v___y_743_, v___x_791_, v___x_821_);
v___x_823_ = l_Lean_Syntax_node2(v___y_743_, v___x_788_, v___x_789_, v___x_822_);
v___x_824_ = lean_unsigned_to_nat(9u);
v___x_825_ = lean_mk_empty_array_with_capacity(v___x_824_);
v___x_826_ = lean_array_push(v___x_825_, v___x_753_);
v___x_827_ = lean_array_push(v___x_826_, v___x_767_);
v___x_828_ = lean_array_push(v___x_827_, v___y_748_);
v___x_829_ = lean_array_push(v___x_828_, v___x_768_);
v___x_830_ = lean_array_push(v___x_829_, v___x_775_);
v___x_831_ = lean_array_push(v___x_830_, v___x_777_);
v___x_832_ = lean_array_push(v___x_831_, v___x_784_);
v___x_833_ = lean_array_push(v___x_832_, v___x_786_);
v___x_834_ = lean_array_push(v___x_833_, v___x_823_);
lean_inc(v___y_741_);
v___x_835_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_835_, 0, v___y_743_);
lean_ctor_set(v___x_835_, 1, v___y_741_);
lean_ctor_set(v___x_835_, 2, v___x_834_);
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_835_, v_tag_836_};
return _res;
}
v___jp_837_:
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_843_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_844_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_845_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_846_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_847_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_848_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_438_) == 1)
{
lean_object* v_val_849_; lean_object* v___x_850_; 
v_val_849_ = lean_ctor_get(v_doc_x3f_438_, 0);
lean_inc(v_val_849_);
lean_dec_ref_known(v_doc_x3f_438_, 1);
v___x_850_ = l_Array_mkArray1___redArg(v_val_849_);
v___y_740_ = v___y_838_;
v___y_741_ = v___x_846_;
v___y_742_ = v___x_843_;
v___y_743_ = v___y_839_;
v___y_744_ = v___x_844_;
v___y_745_ = v_a_842_;
v___y_746_ = v___y_840_;
v___y_747_ = v___x_845_;
v___y_748_ = v___y_841_;
v___y_749_ = v___x_848_;
v___y_750_ = v___x_847_;
v___y_751_ = v___x_850_;
goto v___jp_739_;
}
else
{
lean_object* v___x_851_; 
lean_dec(v_doc_x3f_438_);
v___x_851_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_740_ = v___y_838_;
v___y_741_ = v___x_846_;
v___y_742_ = v___x_843_;
v___y_743_ = v___y_839_;
v___y_744_ = v___x_844_;
v___y_745_ = v_a_842_;
v___y_746_ = v___y_840_;
v___y_747_ = v___x_845_;
v___y_748_ = v___y_841_;
v___y_749_ = v___x_848_;
v___y_750_ = v___x_847_;
v___y_751_ = v___x_851_;
goto v___jp_739_;
}
}
v___jp_852_:
{
lean_object* v___y_858_; uint8_t v___y_859_; 
lean_inc(v___y_856_);
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_441_, v_attrKind_440_, v_attrs_x3f_439_, v___y_856_, v___y_853_, v___y_855_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
lean_object* v___y_860_; uint8_t v___y_861_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_853_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
if (v___y_861_ == 0)
{
lean_object* v___x_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v___x_862_ = l_Lean_SourceInfo_fromRef(v___y_860_, v___y_857_);
lean_dec(v___y_860_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_853_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v_quotContext_x3f_865_; 
v_quotContext_x3f_865_ = lean_ctor_get(v___y_853_, 5);
if (!lean_is_scalar(v_quotContext_x3f_865_))
{
lean_object* v_val_868_; 
v_val_868_ = lean_ctor_get(v_quotContext_x3f_865_, 0);
lean_inc(v_val_868_);
v___y_838_ = v___y_863_;
v___y_839_ = v___x_862_;
v___y_840_ = v___y_858_;
v___y_841_ = v___y_854_;
v_a_842_ = v_val_868_;
goto v___jp_837_;
}
else
{
lean_object* v___y_866_; uint8_t v___y_867_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_855_);
v___y_866_ = _res.v0;
v___y_867_ = _res.v1;
}
v___y_838_ = v___y_863_;
v___y_839_ = v___x_862_;
v___y_840_ = v___y_858_;
v___y_841_ = v___y_854_;
v_a_842_ = v___y_866_;
goto v___jp_837_;
}
}
else
{
uint8_t v_tag_869_; 
lean_dec(v___x_862_);
lean_dec(v___y_858_);
lean_dec(v___y_854_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_869_};
return _res;
}
}
else
{
lean_dec(v___y_858_);
lean_dec(v___y_854_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
struct lean_results_1 _res = {v___y_860_, v___y_861_};
return _res;
}
}
else
{
uint8_t v_tag_870_; 
lean_dec(v___y_854_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_870_ = 1;
struct lean_results_1 _res = {v___y_858_, v_tag_870_};
return _res;
}
}
v___jp_871_:
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v_tag_992_; 
lean_inc_ref_n(v___y_878_, 4);
v___x_884_ = l_Array_append___redArg(v___y_878_, v___y_883_);
lean_dec_ref(v___y_883_);
lean_inc_n(v___y_881_, 10);
lean_inc_n(v___y_875_, 36);
v___x_885_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_885_, 0, v___y_875_);
lean_ctor_set(v___x_885_, 1, v___y_881_);
lean_ctor_set(v___x_885_, 2, v___x_884_);
v___x_886_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_887_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_888_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_872_, 11);
v___x_889_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_888_);
v___x_890_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_891_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_891_, 0, v___y_875_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_893_ = l_Lean_Syntax_SepArray_ofElems(v___x_892_, v___y_880_);
lean_dec_ref(v___y_880_);
v___x_894_ = l_Array_append___redArg(v___y_878_, v___x_893_);
lean_dec_ref(v___x_893_);
v___x_895_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_895_, 0, v___y_875_);
lean_ctor_set(v___x_895_, 1, v___y_881_);
lean_ctor_set(v___x_895_, 2, v___x_894_);
v___x_896_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_897_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_897_, 0, v___y_875_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v___x_898_ = l_Lean_Syntax_node3(v___y_875_, v___x_889_, v___x_891_, v___x_895_, v___x_897_);
v___x_899_ = l_Lean_Syntax_node1(v___y_875_, v___y_881_, v___x_898_);
lean_inc_ref(v___y_874_);
v___x_900_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_900_, 0, v___y_875_);
lean_ctor_set(v___x_900_, 1, v___y_874_);
v___x_901_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_902_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_876_, 4);
lean_inc_n(v___y_879_, 4);
v___x_903_ = l_Lean_addMacroScope(v___y_879_, v___x_902_, v___y_876_);
v___x_904_ = lean_box(0);
v___x_905_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_905_, 0, v___y_875_);
lean_ctor_set(v___x_905_, 1, v___x_901_);
lean_ctor_set(v___x_905_, 2, v___x_903_);
lean_ctor_set(v___x_905_, 3, v___x_904_);
v___x_906_ = l_Lean_mkIdent(v_k_441_);
v___x_907_ = l_Lean_Syntax_node2(v___y_875_, v___y_881_, v___x_905_, v___x_906_);
v___x_908_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_909_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_909_, 0, v___y_875_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__9, &l_Lean_Elab_Command_elabElabRulesAux___closed__9_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__9);
v___x_911_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__10));
v___x_912_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__11));
lean_inc_ref_n(v___y_877_, 2);
v___x_913_ = l_Lean_Name_mkStr4(v___y_872_, v___y_877_, v___x_911_, v___x_912_);
lean_inc(v___x_913_);
v___x_914_ = l_Lean_addMacroScope(v___y_879_, v___x_913_, v___y_876_);
v___x_915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_913_);
lean_ctor_set(v___x_915_, 1, v___x_904_);
v___x_916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_916_, 0, v___x_915_);
lean_ctor_set(v___x_916_, 1, v___x_904_);
v___x_917_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_917_, 0, v___y_875_);
lean_ctor_set(v___x_917_, 1, v___x_910_);
lean_ctor_set(v___x_917_, 2, v___x_914_);
lean_ctor_set(v___x_917_, 3, v___x_916_);
v___x_918_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_919_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_919_, 0, v___y_875_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
v___x_920_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_921_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_920_);
v___x_922_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_922_, 0, v___y_875_);
lean_ctor_set(v___x_922_, 1, v___x_920_);
v___x_923_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_924_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_923_);
v___x_925_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_926_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_927_ = l_Lean_addMacroScope(v___y_879_, v___x_926_, v___y_876_);
v___x_928_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_928_, 0, v___y_875_);
lean_ctor_set(v___x_928_, 1, v___x_925_);
lean_ctor_set(v___x_928_, 2, v___x_927_);
lean_ctor_set(v___x_928_, 3, v___x_904_);
v___x_929_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__52, &l_Lean_Elab_Command_elabElabRulesAux___closed__52_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__52);
v___x_930_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__53));
v___x_931_ = l_Lean_addMacroScope(v___y_879_, v___x_930_, v___y_876_);
v___x_932_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_932_, 0, v___y_875_);
lean_ctor_set(v___x_932_, 1, v___x_929_);
lean_ctor_set(v___x_932_, 2, v___x_931_);
lean_ctor_set(v___x_932_, 3, v___x_904_);
lean_inc_ref(v___x_928_);
v___x_933_ = l_Lean_Syntax_node2(v___y_875_, v___y_881_, v___x_928_, v___x_932_);
v___x_934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_934_, 0, v___y_875_);
lean_ctor_set(v___x_934_, 1, v___y_881_);
lean_ctor_set(v___x_934_, 2, v___y_878_);
v___x_935_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_936_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_936_, 0, v___y_875_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v___x_937_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_938_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_937_);
v___x_939_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_939_, 0, v___y_875_);
lean_ctor_set(v___x_939_, 1, v___x_937_);
v___x_940_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_941_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_940_);
lean_inc_ref_n(v___x_934_, 3);
v___x_942_ = l_Lean_Syntax_node2(v___y_875_, v___x_941_, v___x_934_, v___x_928_);
v___x_943_ = l_Lean_Syntax_node1(v___y_875_, v___y_881_, v___x_942_);
v___x_944_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_945_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_945_, 0, v___y_875_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
v___x_946_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_947_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_946_);
v___x_948_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_949_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_948_);
v___x_950_ = l_Array_append___redArg(v___y_878_, v___y_450_);
lean_dec(v___y_450_);
v___x_951_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_952_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_952_, 0, v___y_875_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_954_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_953_);
v___x_955_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_956_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_956_, 0, v___y_875_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = l_Lean_Syntax_node1(v___y_875_, v___x_954_, v___x_956_);
v___x_958_ = l_Lean_Syntax_node1(v___y_875_, v___y_881_, v___x_957_);
v___x_959_ = l_Lean_Syntax_node1(v___y_875_, v___y_881_, v___x_958_);
v___x_960_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_961_ = l_Lean_Name_mkStr4(v___y_872_, v___x_886_, v___x_887_, v___x_960_);
v___x_962_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_963_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_963_, 0, v___y_875_);
lean_ctor_set(v___x_963_, 1, v___x_962_);
v___x_964_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_965_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_966_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_967_ = l_Lean_addMacroScope(v___y_879_, v___x_966_, v___y_876_);
v___x_968_ = l_Lean_Name_mkStr3(v___y_872_, v___y_877_, v___x_964_);
v___x_969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v___x_904_);
v___x_970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_969_);
lean_ctor_set(v___x_970_, 1, v___x_904_);
v___x_971_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_971_, 0, v___y_875_);
lean_ctor_set(v___x_971_, 1, v___x_965_);
lean_ctor_set(v___x_971_, 2, v___x_967_);
lean_ctor_set(v___x_971_, 3, v___x_970_);
v___x_972_ = l_Lean_Syntax_node2(v___y_875_, v___x_961_, v___x_963_, v___x_971_);
lean_inc_ref(v___x_936_);
v___x_973_ = l_Lean_Syntax_node4(v___y_875_, v___x_949_, v___x_952_, v___x_959_, v___x_936_, v___x_972_);
v___x_974_ = lean_array_push(v___x_950_, v___x_973_);
v___x_975_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_975_, 0, v___y_875_);
lean_ctor_set(v___x_975_, 1, v___y_881_);
lean_ctor_set(v___x_975_, 2, v___x_974_);
v___x_976_ = l_Lean_Syntax_node1(v___y_875_, v___x_947_, v___x_975_);
v___x_977_ = l_Lean_Syntax_node6(v___y_875_, v___x_938_, v___x_939_, v___x_934_, v___x_934_, v___x_943_, v___x_945_, v___x_976_);
v___x_978_ = l_Lean_Syntax_node4(v___y_875_, v___x_924_, v___x_933_, v___x_934_, v___x_936_, v___x_977_);
v___x_979_ = l_Lean_Syntax_node2(v___y_875_, v___x_921_, v___x_922_, v___x_978_);
v___x_980_ = lean_unsigned_to_nat(9u);
v___x_981_ = lean_mk_empty_array_with_capacity(v___x_980_);
v___x_982_ = lean_array_push(v___x_981_, v___x_885_);
v___x_983_ = lean_array_push(v___x_982_, v___x_899_);
v___x_984_ = lean_array_push(v___x_983_, v___y_882_);
v___x_985_ = lean_array_push(v___x_984_, v___x_900_);
v___x_986_ = lean_array_push(v___x_985_, v___x_907_);
v___x_987_ = lean_array_push(v___x_986_, v___x_909_);
v___x_988_ = lean_array_push(v___x_987_, v___x_917_);
v___x_989_ = lean_array_push(v___x_988_, v___x_919_);
v___x_990_ = lean_array_push(v___x_989_, v___x_979_);
lean_inc(v___y_873_);
v___x_991_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_991_, 0, v___y_875_);
lean_ctor_set(v___x_991_, 1, v___y_873_);
lean_ctor_set(v___x_991_, 2, v___x_990_);
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
v___jp_993_:
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_999_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1000_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_1001_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_1002_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_1003_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1004_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_438_) == 1)
{
lean_object* v_val_1005_; lean_object* v___x_1006_; 
v_val_1005_ = lean_ctor_get(v_doc_x3f_438_, 0);
lean_inc(v_val_1005_);
lean_dec_ref_known(v_doc_x3f_438_, 1);
v___x_1006_ = l_Array_mkArray1___redArg(v_val_1005_);
v___y_872_ = v___x_999_;
v___y_873_ = v___x_1002_;
v___y_874_ = v___x_1001_;
v___y_875_ = v___y_994_;
v___y_876_ = v___y_995_;
v___y_877_ = v___x_1000_;
v___y_878_ = v___x_1004_;
v___y_879_ = v_a_998_;
v___y_880_ = v___y_996_;
v___y_881_ = v___x_1003_;
v___y_882_ = v___y_997_;
v___y_883_ = v___x_1006_;
goto v___jp_871_;
}
else
{
lean_object* v___x_1007_; 
lean_dec(v_doc_x3f_438_);
v___x_1007_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_872_ = v___x_999_;
v___y_873_ = v___x_1002_;
v___y_874_ = v___x_1001_;
v___y_875_ = v___y_994_;
v___y_876_ = v___y_995_;
v___y_877_ = v___x_1000_;
v___y_878_ = v___x_1004_;
v___y_879_ = v_a_998_;
v___y_880_ = v___y_996_;
v___y_881_ = v___x_1003_;
v___y_882_ = v___y_997_;
v___y_883_ = v___x_1007_;
goto v___jp_871_;
}
}
v___jp_1008_:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v_tag_1106_; 
lean_inc_ref_n(v___y_1018_, 3);
v___x_1022_ = l_Array_append___redArg(v___y_1018_, v___y_1021_);
lean_dec_ref(v___y_1021_);
lean_inc_n(v___y_1019_, 7);
lean_inc_n(v___y_1017_, 26);
v___x_1023_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1023_, 0, v___y_1017_);
lean_ctor_set(v___x_1023_, 1, v___y_1019_);
lean_ctor_set(v___x_1023_, 2, v___x_1022_);
v___x_1024_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_1025_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1026_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_1013_, 8);
v___x_1027_ = l_Lean_Name_mkStr4(v___y_1013_, v___x_1024_, v___x_1025_, v___x_1026_);
v___x_1028_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_1029_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___y_1017_);
lean_ctor_set(v___x_1029_, 1, v___x_1028_);
v___x_1030_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_1031_ = l_Lean_Syntax_SepArray_ofElems(v___x_1030_, v___y_1012_);
lean_dec_ref(v___y_1012_);
v___x_1032_ = l_Array_append___redArg(v___y_1018_, v___x_1031_);
lean_dec_ref(v___x_1031_);
v___x_1033_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1033_, 0, v___y_1017_);
lean_ctor_set(v___x_1033_, 1, v___y_1019_);
lean_ctor_set(v___x_1033_, 2, v___x_1032_);
v___x_1034_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_1035_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___y_1017_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v___x_1036_ = l_Lean_Syntax_node3(v___y_1017_, v___x_1027_, v___x_1029_, v___x_1033_, v___x_1035_);
v___x_1037_ = l_Lean_Syntax_node1(v___y_1017_, v___y_1019_, v___x_1036_);
lean_inc_ref(v___y_1020_);
v___x_1038_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___y_1017_);
lean_ctor_set(v___x_1038_, 1, v___y_1020_);
v___x_1039_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_1040_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_1016_, 2);
lean_inc_n(v___y_1010_, 2);
v___x_1041_ = l_Lean_addMacroScope(v___y_1010_, v___x_1040_, v___y_1016_);
v___x_1042_ = lean_box(0);
v___x_1043_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1043_, 0, v___y_1017_);
lean_ctor_set(v___x_1043_, 1, v___x_1039_);
lean_ctor_set(v___x_1043_, 2, v___x_1041_);
lean_ctor_set(v___x_1043_, 3, v___x_1042_);
v___x_1044_ = l_Lean_mkIdent(v_k_441_);
v___x_1045_ = l_Lean_Syntax_node2(v___y_1017_, v___y_1019_, v___x_1043_, v___x_1044_);
v___x_1046_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_1047_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___y_1017_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v___x_1048_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__55, &l_Lean_Elab_Command_elabElabRulesAux___closed__55_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__55);
v___x_1049_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__56));
lean_inc_ref(v___y_1014_);
lean_inc_ref_n(v___y_1009_, 2);
v___x_1050_ = l_Lean_Name_mkStr4(v___y_1013_, v___y_1009_, v___y_1014_, v___x_1049_);
lean_inc(v___x_1050_);
v___x_1051_ = l_Lean_addMacroScope(v___y_1010_, v___x_1050_, v___y_1016_);
v___x_1052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1050_);
lean_ctor_set(v___x_1052_, 1, v___x_1042_);
v___x_1053_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v___x_1042_);
v___x_1054_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1054_, 0, v___y_1017_);
lean_ctor_set(v___x_1054_, 1, v___x_1048_);
lean_ctor_set(v___x_1054_, 2, v___x_1051_);
lean_ctor_set(v___x_1054_, 3, v___x_1053_);
v___x_1055_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1056_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___y_1017_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_1058_ = l_Lean_Name_mkStr4(v___y_1013_, v___x_1024_, v___x_1025_, v___x_1057_);
v___x_1059_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___y_1017_);
lean_ctor_set(v___x_1059_, 1, v___x_1057_);
v___x_1060_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_1061_ = l_Lean_Name_mkStr4(v___y_1013_, v___x_1024_, v___x_1025_, v___x_1060_);
v___x_1062_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_1063_ = l_Lean_Name_mkStr4(v___y_1013_, v___x_1024_, v___x_1025_, v___x_1062_);
v___x_1064_ = l_Array_append___redArg(v___y_1018_, v___y_450_);
lean_dec(v___y_450_);
v___x_1065_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_1066_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___y_1017_);
lean_ctor_set(v___x_1066_, 1, v___x_1065_);
v___x_1067_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_1068_ = l_Lean_Name_mkStr4(v___y_1013_, v___x_1024_, v___x_1025_, v___x_1067_);
v___x_1069_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_1070_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___y_1017_);
lean_ctor_set(v___x_1070_, 1, v___x_1069_);
v___x_1071_ = l_Lean_Syntax_node1(v___y_1017_, v___x_1068_, v___x_1070_);
v___x_1072_ = l_Lean_Syntax_node1(v___y_1017_, v___y_1019_, v___x_1071_);
v___x_1073_ = l_Lean_Syntax_node1(v___y_1017_, v___y_1019_, v___x_1072_);
v___x_1074_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_1075_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___y_1017_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_1077_ = l_Lean_Name_mkStr4(v___y_1013_, v___x_1024_, v___x_1025_, v___x_1076_);
v___x_1078_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_1079_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___y_1017_);
lean_ctor_set(v___x_1079_, 1, v___x_1078_);
v___x_1080_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_1081_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_1082_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_1083_ = l_Lean_addMacroScope(v___y_1010_, v___x_1082_, v___y_1016_);
v___x_1084_ = l_Lean_Name_mkStr3(v___y_1013_, v___y_1009_, v___x_1080_);
v___x_1085_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1084_);
lean_ctor_set(v___x_1085_, 1, v___x_1042_);
v___x_1086_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1085_);
lean_ctor_set(v___x_1086_, 1, v___x_1042_);
v___x_1087_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1087_, 0, v___y_1017_);
lean_ctor_set(v___x_1087_, 1, v___x_1081_);
lean_ctor_set(v___x_1087_, 2, v___x_1083_);
lean_ctor_set(v___x_1087_, 3, v___x_1086_);
v___x_1088_ = l_Lean_Syntax_node2(v___y_1017_, v___x_1077_, v___x_1079_, v___x_1087_);
v___x_1089_ = l_Lean_Syntax_node4(v___y_1017_, v___x_1063_, v___x_1066_, v___x_1073_, v___x_1075_, v___x_1088_);
v___x_1090_ = lean_array_push(v___x_1064_, v___x_1089_);
v___x_1091_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1091_, 0, v___y_1017_);
lean_ctor_set(v___x_1091_, 1, v___y_1019_);
lean_ctor_set(v___x_1091_, 2, v___x_1090_);
v___x_1092_ = l_Lean_Syntax_node1(v___y_1017_, v___x_1061_, v___x_1091_);
v___x_1093_ = l_Lean_Syntax_node2(v___y_1017_, v___x_1058_, v___x_1059_, v___x_1092_);
v___x_1094_ = lean_unsigned_to_nat(9u);
v___x_1095_ = lean_mk_empty_array_with_capacity(v___x_1094_);
v___x_1096_ = lean_array_push(v___x_1095_, v___x_1023_);
v___x_1097_ = lean_array_push(v___x_1096_, v___x_1037_);
v___x_1098_ = lean_array_push(v___x_1097_, v___y_1011_);
v___x_1099_ = lean_array_push(v___x_1098_, v___x_1038_);
v___x_1100_ = lean_array_push(v___x_1099_, v___x_1045_);
v___x_1101_ = lean_array_push(v___x_1100_, v___x_1047_);
v___x_1102_ = lean_array_push(v___x_1101_, v___x_1054_);
v___x_1103_ = lean_array_push(v___x_1102_, v___x_1056_);
v___x_1104_ = lean_array_push(v___x_1103_, v___x_1093_);
lean_inc(v___y_1015_);
v___x_1105_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1105_, 0, v___y_1017_);
lean_ctor_set(v___x_1105_, 1, v___y_1015_);
lean_ctor_set(v___x_1105_, 2, v___x_1104_);
v_tag_1106_ = 0;
struct lean_results_1 _res = {v___x_1105_, v_tag_1106_};
return _res;
}
v___jp_1107_:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1113_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1114_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_1115_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__33));
v___x_1116_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_1117_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_1118_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1119_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_438_) == 1)
{
lean_object* v_val_1120_; lean_object* v___x_1121_; 
v_val_1120_ = lean_ctor_get(v_doc_x3f_438_, 0);
lean_inc(v_val_1120_);
lean_dec_ref_known(v_doc_x3f_438_, 1);
v___x_1121_ = l_Array_mkArray1___redArg(v_val_1120_);
v___y_1009_ = v___x_1114_;
v___y_1010_ = v_a_1112_;
v___y_1011_ = v___y_1110_;
v___y_1012_ = v___y_1111_;
v___y_1013_ = v___x_1113_;
v___y_1014_ = v___x_1115_;
v___y_1015_ = v___x_1117_;
v___y_1016_ = v___y_1108_;
v___y_1017_ = v___y_1109_;
v___y_1018_ = v___x_1119_;
v___y_1019_ = v___x_1118_;
v___y_1020_ = v___x_1116_;
v___y_1021_ = v___x_1121_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1122_; 
lean_dec(v_doc_x3f_438_);
v___x_1122_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_1009_ = v___x_1114_;
v___y_1010_ = v_a_1112_;
v___y_1011_ = v___y_1110_;
v___y_1012_ = v___y_1111_;
v___y_1013_ = v___x_1113_;
v___y_1014_ = v___x_1115_;
v___y_1015_ = v___x_1117_;
v___y_1016_ = v___y_1108_;
v___y_1017_ = v___y_1109_;
v___y_1018_ = v___x_1119_;
v___y_1019_ = v___x_1118_;
v___y_1020_ = v___x_1116_;
v___y_1021_ = v___x_1122_;
goto v___jp_1008_;
}
}
v___jp_1123_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v_tag_1239_; 
lean_inc_ref_n(v___y_1130_, 4);
v___x_1136_ = l_Array_append___redArg(v___y_1130_, v___y_1135_);
lean_dec_ref(v___y_1135_);
lean_inc_n(v___y_1127_, 10);
lean_inc_n(v___y_1124_, 35);
v___x_1137_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1137_, 0, v___y_1124_);
lean_ctor_set(v___x_1137_, 1, v___y_1127_);
lean_ctor_set(v___x_1137_, 2, v___x_1136_);
v___x_1138_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_1139_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1140_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_1126_, 11);
v___x_1141_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1140_);
v___x_1142_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_1143_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___y_1124_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
v___x_1144_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_1145_ = l_Lean_Syntax_SepArray_ofElems(v___x_1144_, v___y_1125_);
lean_dec_ref(v___y_1125_);
v___x_1146_ = l_Array_append___redArg(v___y_1130_, v___x_1145_);
lean_dec_ref(v___x_1145_);
v___x_1147_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1147_, 0, v___y_1124_);
lean_ctor_set(v___x_1147_, 1, v___y_1127_);
lean_ctor_set(v___x_1147_, 2, v___x_1146_);
v___x_1148_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_1149_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___y_1124_);
lean_ctor_set(v___x_1149_, 1, v___x_1148_);
v___x_1150_ = l_Lean_Syntax_node3(v___y_1124_, v___x_1141_, v___x_1143_, v___x_1147_, v___x_1149_);
v___x_1151_ = l_Lean_Syntax_node1(v___y_1124_, v___y_1127_, v___x_1150_);
lean_inc_ref(v___y_1129_);
v___x_1152_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1152_, 0, v___y_1124_);
lean_ctor_set(v___x_1152_, 1, v___y_1129_);
v___x_1153_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_1154_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_1134_, 3);
lean_inc_n(v___y_1128_, 3);
v___x_1155_ = l_Lean_addMacroScope(v___y_1128_, v___x_1154_, v___y_1134_);
v___x_1156_ = lean_box(0);
v___x_1157_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1157_, 0, v___y_1124_);
lean_ctor_set(v___x_1157_, 1, v___x_1153_);
lean_ctor_set(v___x_1157_, 2, v___x_1155_);
lean_ctor_set(v___x_1157_, 3, v___x_1156_);
v___x_1158_ = l_Lean_mkIdent(v_k_441_);
v___x_1159_ = l_Lean_Syntax_node2(v___y_1124_, v___y_1127_, v___x_1157_, v___x_1158_);
v___x_1160_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_1161_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___y_1124_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v___x_1162_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__39, &l_Lean_Elab_Command_elabElabRulesAux___closed__39_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__39);
v___x_1163_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__40));
lean_inc_ref_n(v___y_1132_, 2);
v___x_1164_ = l_Lean_Name_mkStr4(v___y_1126_, v___y_1132_, v___x_1139_, v___x_1163_);
lean_inc(v___x_1164_);
v___x_1165_ = l_Lean_addMacroScope(v___y_1128_, v___x_1164_, v___y_1134_);
v___x_1166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1164_);
lean_ctor_set(v___x_1166_, 1, v___x_1156_);
v___x_1167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v___x_1156_);
v___x_1168_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1168_, 0, v___y_1124_);
lean_ctor_set(v___x_1168_, 1, v___x_1162_);
lean_ctor_set(v___x_1168_, 2, v___x_1165_);
lean_ctor_set(v___x_1168_, 3, v___x_1167_);
v___x_1169_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1170_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___y_1124_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
v___x_1171_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_1172_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1171_);
v___x_1173_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1173_, 0, v___y_1124_);
lean_ctor_set(v___x_1173_, 1, v___x_1171_);
v___x_1174_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_1175_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1174_);
v___x_1176_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_1177_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_1178_ = l_Lean_addMacroScope(v___y_1128_, v___x_1177_, v___y_1134_);
v___x_1179_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1179_, 0, v___y_1124_);
lean_ctor_set(v___x_1179_, 1, v___x_1176_);
lean_ctor_set(v___x_1179_, 2, v___x_1178_);
lean_ctor_set(v___x_1179_, 3, v___x_1156_);
v___x_1180_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_1181_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1180_);
v___x_1182_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_1183_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___y_1124_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
v___x_1184_ = l_Lean_Syntax_node1(v___y_1124_, v___x_1181_, v___x_1183_);
lean_inc(v___x_1184_);
lean_inc_ref(v___x_1179_);
v___x_1185_ = l_Lean_Syntax_node2(v___y_1124_, v___y_1127_, v___x_1179_, v___x_1184_);
v___x_1186_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1186_, 0, v___y_1124_);
lean_ctor_set(v___x_1186_, 1, v___y_1127_);
lean_ctor_set(v___x_1186_, 2, v___y_1130_);
v___x_1187_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_1188_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___y_1124_);
lean_ctor_set(v___x_1188_, 1, v___x_1187_);
v___x_1189_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_1190_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1189_);
v___x_1191_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___y_1124_);
lean_ctor_set(v___x_1191_, 1, v___x_1189_);
v___x_1192_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_1193_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1192_);
lean_inc_ref_n(v___x_1186_, 3);
v___x_1194_ = l_Lean_Syntax_node2(v___y_1124_, v___x_1193_, v___x_1186_, v___x_1179_);
v___x_1195_ = l_Lean_Syntax_node1(v___y_1124_, v___y_1127_, v___x_1194_);
v___x_1196_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_1197_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___y_1124_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
v___x_1198_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_1199_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1198_);
v___x_1200_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_1201_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1200_);
v___x_1202_ = l_Array_append___redArg(v___y_1130_, v___y_450_);
lean_dec(v___y_450_);
v___x_1203_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_1204_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___y_1124_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = l_Lean_Syntax_node1(v___y_1124_, v___y_1127_, v___x_1184_);
v___x_1206_ = l_Lean_Syntax_node1(v___y_1124_, v___y_1127_, v___x_1205_);
v___x_1207_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_1208_ = l_Lean_Name_mkStr4(v___y_1126_, v___x_1138_, v___x_1139_, v___x_1207_);
v___x_1209_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_1210_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___y_1124_);
lean_ctor_set(v___x_1210_, 1, v___x_1209_);
v___x_1211_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_1212_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_1213_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_1214_ = l_Lean_addMacroScope(v___y_1128_, v___x_1213_, v___y_1134_);
v___x_1215_ = l_Lean_Name_mkStr3(v___y_1126_, v___y_1132_, v___x_1211_);
v___x_1216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1216_, 0, v___x_1215_);
lean_ctor_set(v___x_1216_, 1, v___x_1156_);
v___x_1217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1216_);
lean_ctor_set(v___x_1217_, 1, v___x_1156_);
v___x_1218_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1218_, 0, v___y_1124_);
lean_ctor_set(v___x_1218_, 1, v___x_1212_);
lean_ctor_set(v___x_1218_, 2, v___x_1214_);
lean_ctor_set(v___x_1218_, 3, v___x_1217_);
v___x_1219_ = l_Lean_Syntax_node2(v___y_1124_, v___x_1208_, v___x_1210_, v___x_1218_);
lean_inc_ref(v___x_1188_);
v___x_1220_ = l_Lean_Syntax_node4(v___y_1124_, v___x_1201_, v___x_1204_, v___x_1206_, v___x_1188_, v___x_1219_);
v___x_1221_ = lean_array_push(v___x_1202_, v___x_1220_);
v___x_1222_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1222_, 0, v___y_1124_);
lean_ctor_set(v___x_1222_, 1, v___y_1127_);
lean_ctor_set(v___x_1222_, 2, v___x_1221_);
v___x_1223_ = l_Lean_Syntax_node1(v___y_1124_, v___x_1199_, v___x_1222_);
v___x_1224_ = l_Lean_Syntax_node6(v___y_1124_, v___x_1190_, v___x_1191_, v___x_1186_, v___x_1186_, v___x_1195_, v___x_1197_, v___x_1223_);
v___x_1225_ = l_Lean_Syntax_node4(v___y_1124_, v___x_1175_, v___x_1185_, v___x_1186_, v___x_1188_, v___x_1224_);
v___x_1226_ = l_Lean_Syntax_node2(v___y_1124_, v___x_1172_, v___x_1173_, v___x_1225_);
v___x_1227_ = lean_unsigned_to_nat(9u);
v___x_1228_ = lean_mk_empty_array_with_capacity(v___x_1227_);
v___x_1229_ = lean_array_push(v___x_1228_, v___x_1137_);
v___x_1230_ = lean_array_push(v___x_1229_, v___x_1151_);
v___x_1231_ = lean_array_push(v___x_1230_, v___y_1131_);
v___x_1232_ = lean_array_push(v___x_1231_, v___x_1152_);
v___x_1233_ = lean_array_push(v___x_1232_, v___x_1159_);
v___x_1234_ = lean_array_push(v___x_1233_, v___x_1161_);
v___x_1235_ = lean_array_push(v___x_1234_, v___x_1168_);
v___x_1236_ = lean_array_push(v___x_1235_, v___x_1170_);
v___x_1237_ = lean_array_push(v___x_1236_, v___x_1226_);
lean_inc(v___y_1133_);
v___x_1238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1238_, 0, v___y_1124_);
lean_ctor_set(v___x_1238_, 1, v___y_1133_);
lean_ctor_set(v___x_1238_, 2, v___x_1237_);
v_tag_1239_ = 0;
struct lean_results_1 _res = {v___x_1238_, v_tag_1239_};
return _res;
}
v___jp_1240_:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___x_1246_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1247_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_1248_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_1249_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_1250_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1251_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_438_) == 1)
{
lean_object* v_val_1252_; lean_object* v___x_1253_; 
v_val_1252_ = lean_ctor_get(v_doc_x3f_438_, 0);
lean_inc(v_val_1252_);
lean_dec_ref_known(v_doc_x3f_438_, 1);
v___x_1253_ = l_Array_mkArray1___redArg(v_val_1252_);
v___y_1124_ = v___y_1241_;
v___y_1125_ = v___y_1242_;
v___y_1126_ = v___x_1246_;
v___y_1127_ = v___x_1250_;
v___y_1128_ = v_a_1245_;
v___y_1129_ = v___x_1248_;
v___y_1130_ = v___x_1251_;
v___y_1131_ = v___y_1243_;
v___y_1132_ = v___x_1247_;
v___y_1133_ = v___x_1249_;
v___y_1134_ = v___y_1244_;
v___y_1135_ = v___x_1253_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1254_; 
lean_dec(v_doc_x3f_438_);
v___x_1254_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_1124_ = v___y_1241_;
v___y_1125_ = v___y_1242_;
v___y_1126_ = v___x_1246_;
v___y_1127_ = v___x_1250_;
v___y_1128_ = v_a_1245_;
v___y_1129_ = v___x_1248_;
v___y_1130_ = v___x_1251_;
v___y_1131_ = v___y_1243_;
v___y_1132_ = v___x_1247_;
v___y_1133_ = v___x_1249_;
v___y_1134_ = v___y_1244_;
v___y_1135_ = v___x_1254_;
goto v___jp_1123_;
}
}
v___jp_1255_:
{
lean_object* v___x_1259_; 
lean_inc(v_attrKind_440_);
v___x_1259_ = l_Lean_Parser_Command_visibility_ofAttrKind(v_attrKind_440_);
if (lean_obj_tag(v_expty_x3f_443_) == 1)
{
lean_object* v_val_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v_val_1260_ = lean_ctor_get(v_expty_x3f_443_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v_expty_x3f_443_, 1);
v___x_1261_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__58));
v___x_1262_ = lean_name_eq(v_catName_1256_, v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__60));
v___x_1264_ = lean_name_eq(v_catName_1256_, v___x_1263_);
if (v___x_1264_ == 0)
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_attrKind_440_);
lean_dec(v_doc_x3f_438_);
v___x_1265_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__62, &l_Lean_Elab_Command_elabElabRulesAux___closed__62_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__62);
v___x_1266_ = l_Lean_MessageData_ofName(v_catName_1256_);
v___x_1267_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1265_);
lean_ctor_set(v___x_1267_, 1, v___x_1266_);
v___x_1268_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__64, &l_Lean_Elab_Command_elabElabRulesAux___closed__64_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__64);
v___x_1269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1267_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_val_1260_, v___x_1269_, v___y_1257_, v___y_1258_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
lean_dec(v_val_1260_);
struct lean_results_1 _res = {v___y_1270_, v___y_1271_};
return _res;
}
else
{
lean_object* v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
lean_dec(v_catName_1256_);
v___x_1272_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__66));
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_441_, v_attrKind_440_, v_attrs_x3f_439_, v___x_1272_, v___y_1257_, v___y_1258_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
lean_object* v___y_1275_; uint8_t v___y_1276_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1257_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
if (v___y_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v___y_1278_; uint8_t v___y_1279_; 
v___x_1277_ = l_Lean_SourceInfo_fromRef(v___y_1275_, v___x_1262_);
lean_dec(v___y_1275_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1257_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
if (v___y_1279_ == 0)
{
lean_object* v_quotContext_x3f_1280_; 
v_quotContext_x3f_1280_ = lean_ctor_get(v___y_1257_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1280_))
{
lean_object* v_val_1283_; 
v_val_1283_ = lean_ctor_get(v_quotContext_x3f_1280_, 0);
lean_inc(v_val_1283_);
v___y_572_ = v___y_1278_;
v___y_573_ = v___x_1277_;
v___y_574_ = v___y_1273_;
v___y_575_ = v_val_1260_;
v___y_576_ = v___x_1259_;
v_a_577_ = v_val_1283_;
goto v___jp_571_;
}
else
{
lean_object* v___y_1281_; uint8_t v___y_1282_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1258_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
v___y_572_ = v___y_1278_;
v___y_573_ = v___x_1277_;
v___y_574_ = v___y_1273_;
v___y_575_ = v_val_1260_;
v___y_576_ = v___x_1259_;
v_a_577_ = v___y_1281_;
goto v___jp_571_;
}
}
else
{
uint8_t v_tag_1284_; 
lean_dec(v___x_1277_);
lean_dec(v___y_1273_);
lean_dec(v_val_1260_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1284_ = 1;
struct lean_results_1 _res = {v___y_1278_, v_tag_1284_};
return _res;
}
}
else
{
lean_dec(v___y_1273_);
lean_dec(v_val_1260_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
struct lean_results_1 _res = {v___y_1275_, v___y_1276_};
return _res;
}
}
else
{
uint8_t v_tag_1285_; 
lean_dec(v_val_1260_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1285_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1285_};
return _res;
}
}
}
else
{
lean_object* v___x_1286_; lean_object* v___y_1287_; uint8_t v___y_1288_; 
lean_dec(v_catName_1256_);
v___x_1286_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__68));
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_441_, v_attrKind_440_, v_attrs_x3f_439_, v___x_1286_, v___y_1257_, v___y_1258_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
if (v___y_1288_ == 0)
{
lean_object* v___y_1289_; uint8_t v___y_1290_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1257_);
v___y_1289_ = _res.v0;
v___y_1290_ = _res.v1;
}
if (v___y_1290_ == 0)
{
uint8_t v___x_1291_; lean_object* v___x_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; 
v___x_1291_ = 0;
v___x_1292_ = l_Lean_SourceInfo_fromRef(v___y_1289_, v___x_1291_);
lean_dec(v___y_1289_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1257_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
lean_object* v_quotContext_x3f_1295_; 
v_quotContext_x3f_1295_ = lean_ctor_get(v___y_1257_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1295_))
{
lean_object* v_val_1298_; 
v_val_1298_ = lean_ctor_get(v_quotContext_x3f_1295_, 0);
lean_inc(v_val_1298_);
v___y_724_ = v___y_1293_;
v___y_725_ = v___y_1287_;
v___y_726_ = v___x_1292_;
v___y_727_ = v_val_1260_;
v___y_728_ = v___x_1259_;
v_a_729_ = v_val_1298_;
goto v___jp_723_;
}
else
{
lean_object* v___y_1296_; uint8_t v___y_1297_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1258_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
v___y_724_ = v___y_1293_;
v___y_725_ = v___y_1287_;
v___y_726_ = v___x_1292_;
v___y_727_ = v_val_1260_;
v___y_728_ = v___x_1259_;
v_a_729_ = v___y_1296_;
goto v___jp_723_;
}
}
else
{
uint8_t v_tag_1299_; 
lean_dec(v___x_1292_);
lean_dec(v___y_1287_);
lean_dec(v_val_1260_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1299_ = 1;
struct lean_results_1 _res = {v___y_1293_, v_tag_1299_};
return _res;
}
}
else
{
lean_dec(v___y_1287_);
lean_dec(v_val_1260_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
struct lean_results_1 _res = {v___y_1289_, v___y_1290_};
return _res;
}
}
else
{
uint8_t v_tag_1300_; 
lean_dec(v_val_1260_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1300_ = 1;
struct lean_results_1 _res = {v___y_1287_, v_tag_1300_};
return _res;
}
}
}
else
{
lean_object* v___x_1301_; uint8_t v___x_1302_; 
lean_dec(v_expty_x3f_443_);
v___x_1301_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__58));
v___x_1302_ = lean_name_eq(v_catName_1256_, v___x_1301_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; uint8_t v___x_1304_; 
v___x_1303_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__70));
v___x_1304_ = lean_name_eq(v_catName_1256_, v___x_1303_);
if (v___x_1304_ == 0)
{
lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1305_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__72));
v___x_1306_ = lean_name_eq(v_catName_1256_, v___x_1305_);
if (v___x_1306_ == 0)
{
lean_object* v___x_1307_; uint8_t v___x_1308_; 
v___x_1307_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__74));
v___x_1308_ = lean_name_eq(v_catName_1256_, v___x_1307_);
if (v___x_1308_ == 0)
{
lean_object* v___x_1309_; uint8_t v___x_1310_; 
v___x_1309_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__60));
v___x_1310_ = lean_name_eq(v_catName_1256_, v___x_1309_);
if (v___x_1310_ == 0)
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_attrKind_440_);
lean_dec(v_doc_x3f_438_);
v___x_1311_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__76, &l_Lean_Elab_Command_elabElabRulesAux___closed__76_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__76);
v___x_1312_ = l_Lean_MessageData_ofName(v_catName_1256_);
v___x_1313_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1311_);
lean_ctor_set(v___x_1313_, 1, v___x_1312_);
v___x_1314_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__78, &l_Lean_Elab_Command_elabElabRulesAux___closed__78_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__78);
v___x_1315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1315_, 0, v___x_1313_);
lean_ctor_set(v___x_1315_, 1, v___x_1314_);
return l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v___x_1315_, v___y_1257_, v___y_1258_);
}
else
{
lean_object* v___x_1318_; lean_object* v___y_1319_; uint8_t v___y_1320_; 
lean_dec(v_catName_1256_);
v___x_1318_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__66));
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_441_, v_attrKind_440_, v_attrs_x3f_439_, v___x_1318_, v___y_1257_, v___y_1258_);
v___y_1319_ = _res.v0;
v___y_1320_ = _res.v1;
}
if (v___y_1320_ == 0)
{
lean_object* v___y_1321_; uint8_t v___y_1322_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1257_);
v___y_1321_ = _res.v0;
v___y_1322_ = _res.v1;
}
if (v___y_1322_ == 0)
{
lean_object* v___x_1323_; lean_object* v___y_1324_; uint8_t v___y_1325_; 
v___x_1323_ = l_Lean_SourceInfo_fromRef(v___y_1321_, v___x_1308_);
lean_dec(v___y_1321_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1257_);
v___y_1324_ = _res.v0;
v___y_1325_ = _res.v1;
}
if (v___y_1325_ == 0)
{
lean_object* v_quotContext_x3f_1326_; 
v_quotContext_x3f_1326_ = lean_ctor_get(v___y_1257_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1326_))
{
lean_object* v_val_1329_; 
v_val_1329_ = lean_ctor_get(v_quotContext_x3f_1326_, 0);
lean_inc(v_val_1329_);
v___y_994_ = v___x_1323_;
v___y_995_ = v___y_1324_;
v___y_996_ = v___y_1319_;
v___y_997_ = v___x_1259_;
v_a_998_ = v_val_1329_;
goto v___jp_993_;
}
else
{
lean_object* v___y_1327_; uint8_t v___y_1328_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1258_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
v___y_994_ = v___x_1323_;
v___y_995_ = v___y_1324_;
v___y_996_ = v___y_1319_;
v___y_997_ = v___x_1259_;
v_a_998_ = v___y_1327_;
goto v___jp_993_;
}
}
else
{
uint8_t v_tag_1330_; 
lean_dec(v___x_1323_);
lean_dec(v___y_1319_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1330_ = 1;
struct lean_results_1 _res = {v___y_1324_, v_tag_1330_};
return _res;
}
}
else
{
lean_dec(v___y_1319_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
struct lean_results_1 _res = {v___y_1321_, v___y_1322_};
return _res;
}
}
else
{
uint8_t v_tag_1331_; 
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1331_ = 1;
struct lean_results_1 _res = {v___y_1319_, v_tag_1331_};
return _res;
}
}
}
else
{
lean_dec(v_catName_1256_);
v___y_853_ = v___y_1257_;
v___y_854_ = v___x_1259_;
v___y_855_ = v___y_1258_;
v___y_856_ = v___x_1305_;
v___y_857_ = v___x_1304_;
goto v___jp_852_;
}
}
else
{
lean_dec(v_catName_1256_);
v___y_853_ = v___y_1257_;
v___y_854_ = v___x_1259_;
v___y_855_ = v___y_1258_;
v___y_856_ = v___x_1305_;
v___y_857_ = v___x_1304_;
goto v___jp_852_;
}
}
else
{
lean_object* v___x_1332_; lean_object* v___y_1333_; uint8_t v___y_1334_; 
lean_dec(v_catName_1256_);
v___x_1332_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__80));
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_441_, v_attrKind_440_, v_attrs_x3f_439_, v___x_1332_, v___y_1257_, v___y_1258_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___y_1335_; uint8_t v___y_1336_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1257_);
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
if (v___y_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___y_1338_; uint8_t v___y_1339_; 
v___x_1337_ = l_Lean_SourceInfo_fromRef(v___y_1335_, v___x_1302_);
lean_dec(v___y_1335_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1257_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
lean_object* v_quotContext_x3f_1340_; 
v_quotContext_x3f_1340_ = lean_ctor_get(v___y_1257_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1340_))
{
lean_object* v_val_1343_; 
v_val_1343_ = lean_ctor_get(v_quotContext_x3f_1340_, 0);
lean_inc(v_val_1343_);
v___y_1108_ = v___y_1338_;
v___y_1109_ = v___x_1337_;
v___y_1110_ = v___x_1259_;
v___y_1111_ = v___y_1333_;
v_a_1112_ = v_val_1343_;
goto v___jp_1107_;
}
else
{
lean_object* v___y_1341_; uint8_t v___y_1342_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1258_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
v___y_1108_ = v___y_1338_;
v___y_1109_ = v___x_1337_;
v___y_1110_ = v___x_1259_;
v___y_1111_ = v___y_1333_;
v_a_1112_ = v___y_1341_;
goto v___jp_1107_;
}
}
else
{
uint8_t v_tag_1344_; 
lean_dec(v___x_1337_);
lean_dec(v___y_1333_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1344_ = 1;
struct lean_results_1 _res = {v___y_1338_, v_tag_1344_};
return _res;
}
}
else
{
lean_dec(v___y_1333_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
struct lean_results_1 _res = {v___y_1335_, v___y_1336_};
return _res;
}
}
else
{
uint8_t v_tag_1345_; 
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1345_};
return _res;
}
}
}
else
{
lean_object* v___x_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; 
lean_dec(v_catName_1256_);
v___x_1346_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__68));
lean_inc(v_k_441_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_441_, v_attrKind_440_, v_attrs_x3f_439_, v___x_1346_, v___y_1257_, v___y_1258_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
lean_object* v___y_1349_; uint8_t v___y_1350_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1257_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
uint8_t v___x_1351_; lean_object* v___x_1352_; lean_object* v___y_1353_; uint8_t v___y_1354_; 
v___x_1351_ = 0;
v___x_1352_ = l_Lean_SourceInfo_fromRef(v___y_1349_, v___x_1351_);
lean_dec(v___y_1349_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1257_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
lean_object* v_quotContext_x3f_1355_; 
v_quotContext_x3f_1355_ = lean_ctor_get(v___y_1257_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1355_))
{
lean_object* v_val_1358_; 
v_val_1358_ = lean_ctor_get(v_quotContext_x3f_1355_, 0);
lean_inc(v_val_1358_);
v___y_1241_ = v___x_1352_;
v___y_1242_ = v___y_1347_;
v___y_1243_ = v___x_1259_;
v___y_1244_ = v___y_1353_;
v_a_1245_ = v_val_1358_;
goto v___jp_1240_;
}
else
{
lean_object* v___y_1356_; uint8_t v___y_1357_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1258_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
v___y_1241_ = v___x_1352_;
v___y_1242_ = v___y_1347_;
v___y_1243_ = v___x_1259_;
v___y_1244_ = v___y_1353_;
v_a_1245_ = v___y_1356_;
goto v___jp_1240_;
}
}
else
{
uint8_t v_tag_1359_; 
lean_dec(v___x_1352_);
lean_dec(v___y_1347_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1359_};
return _res;
}
}
else
{
lean_dec(v___y_1347_);
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
struct lean_results_1 _res = {v___y_1349_, v___y_1350_};
return _res;
}
}
else
{
uint8_t v_tag_1360_; 
lean_dec(v___x_1259_);
lean_dec(v___y_450_);
lean_dec(v_k_441_);
lean_dec(v_doc_x3f_438_);
v_tag_1360_ = 1;
struct lean_results_1 _res = {v___y_1347_, v_tag_1360_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1368_; 
lean_dec(v_expty_x3f_443_);
lean_dec(v_k_441_);
lean_dec(v_attrKind_440_);
lean_dec(v_doc_x3f_438_);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_450_, v_tag_1368_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___boxed(lean_object* v_doc_x3f_1369_, lean_object* v_attrs_x3f_1370_, lean_object* v_attrKind_1371_, lean_object* v_k_1372_, lean_object* v_cat_x3f_1373_, lean_object* v_expty_x3f_1374_, lean_object* v_alts_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_){
_start:
{
lean_object* v_res_1379_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux(v_doc_x3f_1369_, v_attrs_x3f_1370_, v_attrKind_1371_, v_k_1372_, v_cat_x3f_1373_, v_expty_x3f_1374_, v_alts_1375_, v_a_1376_, v_a_1377_);
v_res_1379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1379_, 0, _res.v0);
}
lean_dec(v_a_1377_);
lean_dec_ref(v_a_1376_);
lean_dec(v_cat_x3f_1373_);
lean_dec(v_attrs_x3f_1370_);
return v_res_1379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3(lean_object* v_00_u03b1_1380_, lean_object* v_ref_1381_, lean_object* v_msg_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_ref_1381_, v_msg_1382_, v___y_1383_, v___y_1384_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___boxed(lean_object* v_00_u03b1_1388_, lean_object* v_ref_1389_, lean_object* v_msg_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_){
_start:
{
lean_object* v_res_1394_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3(v_00_u03b1_1388_, v_ref_1389_, v_msg_1390_, v___y_1391_, v___y_1392_);
v_res_1394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1394_, 0, _res.v0);
}
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v_ref_1389_);
return v_res_1394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4(lean_object* v_msgData_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msgData_1395_, v___y_1397_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___boxed(lean_object* v_msgData_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v_res_1405_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4(v_msgData_1401_, v___y_1402_, v___y_1403_);
v_res_1405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1405_, 0, _res.v0);
}
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1402_);
return v_res_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4(lean_object* v_00_u03b1_1406_, lean_object* v_msg_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v_msg_1407_, v___y_1408_, v___y_1409_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___boxed(lean_object* v_00_u03b1_1413_, lean_object* v_msg_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4(v_00_u03b1_1413_, v_msg_1414_, v___y_1415_, v___y_1416_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5(lean_object* v_msgData_1419_, lean_object* v_macroStack_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(v_msgData_1419_, v_macroStack_1420_, v___y_1422_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___boxed(lean_object* v_msgData_1426_, lean_object* v_macroStack_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5(v_msgData_1426_, v_macroStack_1427_, v___y_1428_, v___y_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
return v_res_1431_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1432_ = lean_box(0);
v___x_1433_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1434_, 0, v___x_1433_);
lean_ctor_set(v___x_1434_, 1, v___x_1432_);
return v___x_1434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg(){
_start:
{
lean_object* v___x_1436_; uint8_t v_tag_1437_; 
v___x_1436_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0);
v_tag_1437_ = 1;
struct lean_results_1 _res = {v___x_1436_, v_tag_1437_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___boxed(lean_object* v___y_1438_){
_start:
{
lean_object* v_res_1439_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
v_res_1439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1439_, 0, _res.v0);
}
return v_res_1439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0(lean_object* v_00_u03b1_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___boxed(lean_object* v_00_u03b1_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0(v_00_u03b1_1446_, v___y_1447_, v___y_1448_);
v_res_1450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1450_, 0, _res.v0);
}
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__0(lean_object* v_x_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__0___boxed(lean_object* v_x_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_Lean_Elab_Command_elabElabRules___lam__0(v_x_1453_);
lean_dec(v_x_1453_);
return v_res_1454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRules___lam__1(lean_object* v___x_1459_, lean_object* v___x_1460_, lean_object* v_attrKind_1461_, lean_object* v_expty_x3f_1462_, lean_object* v___f_1463_, lean_object* v_cat_x3f_1464_, lean_object* v___x_1465_, lean_object* v___x_1466_, lean_object* v_attrs_x3f_1467_, lean_object* v___x_1468_, lean_object* v___x_1469_, lean_object* v___x_1470_, lean_object* v_doc_x3f_1471_, lean_object* v_kind_x3f_1472_, lean_object* v_alts_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1474_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v___y_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1489_; lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1570_; uint8_t v___y_1571_; 
v___x_1479_ = 0;
v___x_1480_ = l_Lean_SourceInfo_fromRef(v___y_1477_, v___x_1479_);
lean_dec(v___y_1477_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1474_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
if (v___y_1571_ == 0)
{
lean_object* v_quotContext_x3f_1572_; 
lean_dec(v___y_1570_);
v_quotContext_x3f_1572_ = lean_ctor_get(v___y_1474_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1572_))
{
goto v___jp_1564_;
}
else
{
lean_object* v___y_1573_; uint8_t v___y_1574_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1475_);
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
lean_dec(v___y_1573_);
goto v___jp_1564_;
}
}
else
{
uint8_t v_tag_1575_; 
lean_dec(v___x_1480_);
lean_dec(v_kind_x3f_1472_);
lean_dec(v_doc_x3f_1471_);
lean_dec_ref(v___x_1470_);
lean_dec_ref(v___x_1469_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1465_);
lean_dec(v_cat_x3f_1464_);
lean_dec_ref(v___f_1463_);
lean_dec(v_expty_x3f_1462_);
lean_dec(v_attrKind_1461_);
lean_dec(v___x_1460_);
lean_dec(v___x_1459_);
v_tag_1575_ = 1;
struct lean_results_1 _res = {v___y_1570_, v_tag_1575_};
return _res;
}
v___jp_1481_:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; uint8_t v_tag_1496_; 
lean_inc_ref_n(v___y_1485_, 2);
v___x_1490_ = l_Array_append___redArg(v___y_1485_, v___y_1489_);
lean_dec_ref(v___y_1489_);
lean_inc_n(v___y_1482_, 2);
lean_inc_n(v___x_1480_, 3);
v___x_1491_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1480_);
lean_ctor_set(v___x_1491_, 1, v___y_1482_);
lean_ctor_set(v___x_1491_, 2, v___x_1490_);
v___x_1492_ = l_Array_append___redArg(v___y_1485_, v_alts_1473_);
v___x_1493_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1493_, 0, v___x_1480_);
lean_ctor_set(v___x_1493_, 1, v___y_1482_);
lean_ctor_set(v___x_1493_, 2, v___x_1492_);
v___x_1494_ = l_Lean_Syntax_node1(v___x_1480_, v___x_1459_, v___x_1493_);
v___x_1495_ = l_Lean_Syntax_node8(v___x_1480_, v___x_1460_, v___y_1488_, v___y_1483_, v_attrKind_1461_, v___y_1484_, v___y_1486_, v___y_1487_, v___x_1491_, v___x_1494_);
v_tag_1496_ = 0;
struct lean_results_1 _res = {v___x_1495_, v_tag_1496_};
return _res;
}
v___jp_1497_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
lean_inc_ref(v___y_1501_);
v___x_1505_ = l_Array_append___redArg(v___y_1501_, v___y_1504_);
lean_dec_ref(v___y_1504_);
lean_inc(v___y_1498_);
lean_inc(v___x_1480_);
v___x_1506_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1480_);
lean_ctor_set(v___x_1506_, 1, v___y_1498_);
lean_ctor_set(v___x_1506_, 2, v___x_1505_);
if (lean_obj_tag(v_expty_x3f_1462_) == 1)
{
lean_object* v_val_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
lean_dec_ref(v___f_1463_);
v_val_1507_ = lean_ctor_get(v_expty_x3f_1462_, 0);
lean_inc(v_val_1507_);
lean_dec_ref_known(v_expty_x3f_1462_, 1);
v___x_1508_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__0));
lean_inc(v___x_1480_);
v___x_1509_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1509_, 0, v___x_1480_);
lean_ctor_set(v___x_1509_, 1, v___x_1508_);
v___x_1510_ = l_Array_mkArray2___redArg(v___x_1509_, v_val_1507_);
v___y_1482_ = v___y_1498_;
v___y_1483_ = v___y_1499_;
v___y_1484_ = v___y_1500_;
v___y_1485_ = v___y_1501_;
v___y_1486_ = v___y_1502_;
v___y_1487_ = v___x_1506_;
v___y_1488_ = v___y_1503_;
v___y_1489_ = v___x_1510_;
goto v___jp_1481_;
}
else
{
lean_object* v___x_1511_; 
v___x_1511_ = lean_apply_1(v___f_1463_, v_expty_x3f_1462_);
v___y_1482_ = v___y_1498_;
v___y_1483_ = v___y_1499_;
v___y_1484_ = v___y_1500_;
v___y_1485_ = v___y_1501_;
v___y_1486_ = v___y_1502_;
v___y_1487_ = v___x_1506_;
v___y_1488_ = v___y_1503_;
v___y_1489_ = v___x_1511_;
goto v___jp_1481_;
}
}
v___jp_1512_:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_inc_ref(v___y_1516_);
v___x_1519_ = l_Array_append___redArg(v___y_1516_, v___y_1518_);
lean_dec_ref(v___y_1518_);
lean_inc(v___y_1513_);
lean_inc(v___x_1480_);
v___x_1520_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1480_);
lean_ctor_set(v___x_1520_, 1, v___y_1513_);
lean_ctor_set(v___x_1520_, 2, v___x_1519_);
if (lean_obj_tag(v_cat_x3f_1464_) == 1)
{
lean_object* v_val_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
v_val_1521_ = lean_ctor_get(v_cat_x3f_1464_, 0);
lean_inc(v_val_1521_);
lean_dec_ref_known(v_cat_x3f_1464_, 1);
v___x_1522_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
lean_inc(v___x_1480_);
v___x_1523_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1480_);
lean_ctor_set(v___x_1523_, 1, v___x_1522_);
v___x_1524_ = l_Array_mkArray2___redArg(v___x_1523_, v_val_1521_);
v___y_1498_ = v___y_1513_;
v___y_1499_ = v___y_1514_;
v___y_1500_ = v___y_1515_;
v___y_1501_ = v___y_1516_;
v___y_1502_ = v___x_1520_;
v___y_1503_ = v___y_1517_;
v___y_1504_ = v___x_1524_;
goto v___jp_1497_;
}
else
{
lean_object* v___x_1525_; 
lean_inc_ref(v___f_1463_);
v___x_1525_ = lean_apply_1(v___f_1463_, v_cat_x3f_1464_);
v___y_1498_ = v___y_1513_;
v___y_1499_ = v___y_1514_;
v___y_1500_ = v___y_1515_;
v___y_1501_ = v___y_1516_;
v___y_1502_ = v___x_1520_;
v___y_1503_ = v___y_1517_;
v___y_1504_ = v___x_1525_;
goto v___jp_1497_;
}
}
v___jp_1526_:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
lean_inc_ref(v___y_1528_);
v___x_1531_ = l_Array_append___redArg(v___y_1528_, v___y_1530_);
lean_dec_ref(v___y_1530_);
lean_inc(v___y_1527_);
lean_inc_n(v___x_1480_, 2);
v___x_1532_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1480_);
lean_ctor_set(v___x_1532_, 1, v___y_1527_);
lean_ctor_set(v___x_1532_, 2, v___x_1531_);
v___x_1533_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1480_);
lean_ctor_set(v___x_1533_, 1, v___x_1465_);
if (!lean_is_scalar(v_kind_x3f_1472_))
{
lean_object* v_val_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; 
v_val_1535_ = lean_ctor_get(v_kind_x3f_1472_, 0);
lean_inc(v_val_1535_);
lean_dec_ref_known(v_kind_x3f_1472_, 1);
v___x_1536_ = l_Lean_mkIdent(v_val_1535_);
v___x_1537_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__1));
lean_inc_n(v___x_1480_, 4);
v___x_1538_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1480_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
v___x_1539_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__2));
v___x_1540_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1480_);
lean_ctor_set(v___x_1540_, 1, v___x_1539_);
v___x_1541_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1542_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1480_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
v___x_1543_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__3));
v___x_1544_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1480_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
v___x_1545_ = l_Array_mkArray5___redArg(v___x_1538_, v___x_1540_, v___x_1542_, v___x_1536_, v___x_1544_);
v___y_1513_ = v___y_1527_;
v___y_1514_ = v___x_1532_;
v___y_1515_ = v___x_1533_;
v___y_1516_ = v___y_1528_;
v___y_1517_ = v___y_1529_;
v___y_1518_ = v___x_1545_;
goto v___jp_1512_;
}
else
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_mk_empty_array_with_capacity(v___x_1466_);
v___y_1513_ = v___y_1527_;
v___y_1514_ = v___x_1532_;
v___y_1515_ = v___x_1533_;
v___y_1516_ = v___y_1528_;
v___y_1517_ = v___y_1529_;
v___y_1518_ = v___x_1534_;
goto v___jp_1512_;
}
}
v___jp_1546_:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
lean_inc_ref(v___y_1548_);
v___x_1550_ = l_Array_append___redArg(v___y_1548_, v___y_1549_);
lean_dec_ref(v___y_1549_);
lean_inc(v___y_1547_);
lean_inc(v___x_1480_);
v___x_1551_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1480_);
lean_ctor_set(v___x_1551_, 1, v___y_1547_);
lean_ctor_set(v___x_1551_, 2, v___x_1550_);
if (lean_obj_tag(v_attrs_x3f_1467_) == 1)
{
lean_object* v_val_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
v_val_1552_ = lean_ctor_get(v_attrs_x3f_1467_, 0);
v___x_1553_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
v___x_1554_ = l_Lean_Name_mkStr4(v___x_1468_, v___x_1469_, v___x_1470_, v___x_1553_);
v___x_1555_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
lean_inc_n(v___x_1480_, 4);
v___x_1556_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1480_);
lean_ctor_set(v___x_1556_, 1, v___x_1555_);
lean_inc_ref(v___y_1548_);
v___x_1557_ = l_Array_append___redArg(v___y_1548_, v_val_1552_);
lean_inc(v___y_1547_);
v___x_1558_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1480_);
lean_ctor_set(v___x_1558_, 1, v___y_1547_);
lean_ctor_set(v___x_1558_, 2, v___x_1557_);
v___x_1559_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_1560_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___x_1480_);
lean_ctor_set(v___x_1560_, 1, v___x_1559_);
v___x_1561_ = l_Lean_Syntax_node3(v___x_1480_, v___x_1554_, v___x_1556_, v___x_1558_, v___x_1560_);
v___x_1562_ = l_Array_mkArray1___redArg(v___x_1561_);
v___y_1527_ = v___y_1547_;
v___y_1528_ = v___y_1548_;
v___y_1529_ = v___x_1551_;
v___y_1530_ = v___x_1562_;
goto v___jp_1526_;
}
else
{
lean_object* v___x_1563_; 
lean_dec_ref(v___x_1470_);
lean_dec_ref(v___x_1469_);
lean_dec_ref(v___x_1468_);
v___x_1563_ = lean_mk_empty_array_with_capacity(v___x_1466_);
v___y_1527_ = v___y_1547_;
v___y_1528_ = v___y_1548_;
v___y_1529_ = v___x_1551_;
v___y_1530_ = v___x_1563_;
goto v___jp_1526_;
}
}
v___jp_1564_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1566_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_1471_) == 1)
{
lean_object* v_val_1567_; lean_object* v___x_1568_; 
v_val_1567_ = lean_ctor_get(v_doc_x3f_1471_, 0);
lean_inc(v_val_1567_);
lean_dec_ref_known(v_doc_x3f_1471_, 1);
v___x_1568_ = l_Array_mkArray1___redArg(v_val_1567_);
v___y_1547_ = v___x_1565_;
v___y_1548_ = v___x_1566_;
v___y_1549_ = v___x_1568_;
goto v___jp_1546_;
}
else
{
lean_object* v___x_1569_; 
lean_dec(v_doc_x3f_1471_);
v___x_1569_ = lean_mk_empty_array_with_capacity(v___x_1466_);
v___y_1547_ = v___x_1565_;
v___y_1548_ = v___x_1566_;
v___y_1549_ = v___x_1569_;
goto v___jp_1546_;
}
}
}
else
{
uint8_t v_tag_1576_; 
lean_dec(v_kind_x3f_1472_);
lean_dec(v_doc_x3f_1471_);
lean_dec_ref(v___x_1470_);
lean_dec_ref(v___x_1469_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1465_);
lean_dec(v_cat_x3f_1464_);
lean_dec_ref(v___f_1463_);
lean_dec(v_expty_x3f_1462_);
lean_dec(v_attrKind_1461_);
lean_dec(v___x_1460_);
lean_dec(v___x_1459_);
v_tag_1576_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1576_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___boxed(lean_object** _args){
lean_object* v___x_1577_ = _args[0];
lean_object* v___x_1578_ = _args[1];
lean_object* v_attrKind_1579_ = _args[2];
lean_object* v_expty_x3f_1580_ = _args[3];
lean_object* v___f_1581_ = _args[4];
lean_object* v_cat_x3f_1582_ = _args[5];
lean_object* v___x_1583_ = _args[6];
lean_object* v___x_1584_ = _args[7];
lean_object* v_attrs_x3f_1585_ = _args[8];
lean_object* v___x_1586_ = _args[9];
lean_object* v___x_1587_ = _args[10];
lean_object* v___x_1588_ = _args[11];
lean_object* v_doc_x3f_1589_ = _args[12];
lean_object* v_kind_x3f_1590_ = _args[13];
lean_object* v_alts_1591_ = _args[14];
lean_object* v___y_1592_ = _args[15];
lean_object* v___y_1593_ = _args[16];
lean_object* v___y_1594_ = _args[17];
_start:
{
lean_object* v_res_1595_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRules___lam__1(v___x_1577_, v___x_1578_, v_attrKind_1579_, v_expty_x3f_1580_, v___f_1581_, v_cat_x3f_1582_, v___x_1583_, v___x_1584_, v_attrs_x3f_1585_, v___x_1586_, v___x_1587_, v___x_1588_, v_doc_x3f_1589_, v_kind_x3f_1590_, v_alts_1591_, v___y_1592_, v___y_1593_);
v_res_1595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1595_, 0, _res.v0);
}
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec_ref(v_alts_1591_);
lean_dec(v_attrs_x3f_1585_);
lean_dec(v___x_1584_);
return v_res_1595_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRules___lam__2(lean_object* v___f_1623_, lean_object* v_stx_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v___x_1632_; 
v___x_1628_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1629_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_1630_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0));
v___x_1631_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__0));
lean_inc(v_stx_1624_);
v___x_1632_ = l_Lean_Syntax_isOfKind(v_stx_1624_, v___x_1631_);
if (v___x_1632_ == 0)
{
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1635_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v_expty_x3f_1643_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v_cat_x3f_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v_expty_x3f_1685_; lean_object* v___y_1686_; lean_object* v___y_1687_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; lean_object* v___y_1711_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v___y_1714_; lean_object* v_cat_x3f_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v___y_1731_; lean_object* v_attrs_x3f_1732_; lean_object* v_doc_x3f_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v___x_1785_; uint8_t v___x_1786_; 
v___x_1635_ = lean_unsigned_to_nat(0u);
v___x_1785_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1635_);
v___x_1786_ = l_Lean_Syntax_isNone(v___x_1785_);
if (v___x_1786_ == 0)
{
lean_object* v___x_1787_; uint8_t v___x_1788_; 
v___x_1787_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1785_);
v___x_1788_ = l_Lean_Syntax_matchesNull(v___x_1785_, v___x_1787_);
if (v___x_1788_ == 0)
{
lean_dec(v___x_1785_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_doc_x3f_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v_doc_x3f_1791_ = l_Lean_Syntax_getArg(v___x_1785_, v___x_1635_);
lean_dec(v___x_1785_);
v___x_1792_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__6));
lean_inc(v_doc_x3f_1791_);
v___x_1793_ = l_Lean_Syntax_isOfKind(v_doc_x3f_1791_, v___x_1792_);
if (v___x_1793_ == 0)
{
lean_dec(v_doc_x3f_1791_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1796_; 
v___x_1796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1796_, 0, v_doc_x3f_1791_);
v_doc_x3f_1767_ = v___x_1796_;
v___y_1768_ = v___y_1625_;
v___y_1769_ = v___y_1626_;
goto v___jp_1766_;
}
}
}
else
{
lean_object* v___x_1797_; 
lean_dec(v___x_1785_);
v___x_1797_ = lean_box(0);
v_doc_x3f_1767_ = v___x_1797_;
v___y_1768_ = v___y_1625_;
v___y_1769_ = v___y_1626_;
goto v___jp_1766_;
}
v___jp_1636_:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1644_ = lean_unsigned_to_nat(7u);
v___x_1645_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1644_);
lean_dec(v_stx_1624_);
v___x_1646_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1647_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__1));
lean_inc(v___x_1645_);
v___x_1648_ = l_Lean_Syntax_isOfKind(v___x_1645_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_dec(v___x_1645_);
lean_dec(v_expty_x3f_1643_);
lean_dec(v___y_1641_);
lean_dec(v___y_1640_);
lean_dec(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___f_1651_; lean_object* v___x_1652_; lean_object* v_alts_1653_; lean_object* v___y_1654_; uint8_t v___y_1655_; 
v___f_1651_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabElabRules___lam__1___boxed), 18, 13);
lean_closure_set(v___f_1651_, 0, v___x_1647_);
lean_closure_set(v___f_1651_, 1, v___x_1631_);
lean_closure_set(v___f_1651_, 2, v___y_1637_);
lean_closure_set(v___f_1651_, 3, v_expty_x3f_1643_);
lean_closure_set(v___f_1651_, 4, v___f_1623_);
lean_closure_set(v___f_1651_, 5, v___y_1638_);
lean_closure_set(v___f_1651_, 6, v___x_1630_);
lean_closure_set(v___f_1651_, 7, v___x_1635_);
lean_closure_set(v___f_1651_, 8, v___y_1641_);
lean_closure_set(v___f_1651_, 9, v___x_1628_);
lean_closure_set(v___f_1651_, 10, v___x_1629_);
lean_closure_set(v___f_1651_, 11, v___x_1646_);
lean_closure_set(v___f_1651_, 12, v___y_1640_);
v___x_1652_ = l_Lean_Syntax_getArg(v___x_1645_, v___x_1635_);
lean_dec(v___x_1645_);
v_alts_1653_ = l_Lean_Syntax_getArgs(v___x_1652_);
lean_dec(v___x_1652_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_expandNoKindMacroRulesAux(v_alts_1653_, v___x_1630_, v___f_1651_, v___y_1642_, v___y_1639_);
v___y_1654_ = _res.v0;
v___y_1655_ = _res.v1;
}
lean_dec_ref(v_alts_1653_);
if (v___y_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; uint8_t v_tag_1658_; 
v___x_1656_ = lean_box(0);
v___x_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
lean_ctor_set(v___x_1657_, 1, v___y_1654_);
v_tag_1658_ = 0;
struct lean_results_1 _res = {v___x_1657_, v_tag_1658_};
return _res;
}
else
{
uint8_t v_tag_1659_; 
v_tag_1659_ = 1;
struct lean_results_1 _res = {v___y_1654_, v_tag_1659_};
return _res;
}
}
}
v___jp_1660_:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; 
v___x_1669_ = lean_unsigned_to_nat(6u);
v___x_1670_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1669_);
v___x_1671_ = l_Lean_Syntax_isNone(v___x_1670_);
if (v___x_1671_ == 0)
{
uint8_t v___x_1672_; 
lean_inc(v___x_1670_);
v___x_1672_ = l_Lean_Syntax_matchesNull(v___x_1670_, v___y_1665_);
if (v___x_1672_ == 0)
{
lean_dec(v___x_1670_);
lean_dec(v_cat_x3f_1666_);
lean_dec(v___y_1663_);
lean_dec(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_expty_x3f_1675_; lean_object* v___x_1676_; 
v_expty_x3f_1675_ = l_Lean_Syntax_getArg(v___x_1670_, v___y_1664_);
lean_dec(v___x_1670_);
v___x_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1676_, 0, v_expty_x3f_1675_);
v___y_1637_ = v___y_1661_;
v___y_1638_ = v_cat_x3f_1666_;
v___y_1639_ = v___y_1668_;
v___y_1640_ = v___y_1662_;
v___y_1641_ = v___y_1663_;
v___y_1642_ = v___y_1667_;
v_expty_x3f_1643_ = v___x_1676_;
goto v___jp_1636_;
}
}
else
{
lean_object* v___x_1677_; 
lean_dec(v___x_1670_);
v___x_1677_ = lean_box(0);
v___y_1637_ = v___y_1661_;
v___y_1638_ = v_cat_x3f_1666_;
v___y_1639_ = v___y_1668_;
v___y_1640_ = v___y_1662_;
v___y_1641_ = v___y_1663_;
v___y_1642_ = v___y_1667_;
v_expty_x3f_1643_ = v___x_1677_;
goto v___jp_1636_;
}
}
v___jp_1678_:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; uint8_t v___x_1692_; 
v___x_1688_ = lean_unsigned_to_nat(7u);
v___x_1689_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1688_);
lean_dec(v_stx_1624_);
v___x_1690_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
lean_inc_ref(v___y_1683_);
v___x_1691_ = l_Lean_Name_mkStr4(v___x_1628_, v___x_1629_, v___y_1683_, v___x_1690_);
lean_inc(v___x_1689_);
v___x_1692_ = l_Lean_Syntax_isOfKind(v___x_1689_, v___x_1691_);
lean_dec(v___x_1691_);
if (v___x_1692_ == 0)
{
lean_dec(v___x_1689_);
lean_dec(v_expty_x3f_1685_);
lean_dec(v___y_1684_);
lean_dec(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec(v___y_1679_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1695_; lean_object* v_alts_1696_; lean_object* v___x_1697_; lean_object* v___y_1698_; uint8_t v___y_1699_; 
v___x_1695_ = l_Lean_Syntax_getArg(v___x_1689_, v___x_1635_);
lean_dec(v___x_1689_);
v_alts_1696_ = l_Lean_Syntax_getArgs(v___x_1695_);
lean_dec(v___x_1695_);
v___x_1697_ = l_Lean_TSyntax_getId(v___y_1680_);
lean_dec(v___y_1680_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_resolveSyntaxKind(v___x_1697_, v___y_1686_, v___y_1687_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
if (v___y_1699_ == 0)
{
lean_object* v___y_1700_; uint8_t v___y_1701_; 
lean_inc(v___y_1698_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRulesAux(v___y_1682_, v___y_1684_, v___y_1679_, v___y_1698_, v___y_1681_, v_expty_x3f_1685_, v_alts_1696_, v___y_1686_, v___y_1687_);
v___y_1700_ = _res.v0;
v___y_1701_ = _res.v1;
}
lean_dec(v___y_1681_);
lean_dec(v___y_1684_);
if (v___y_1701_ == 0)
{
lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v_tag_1704_; 
v___x_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1702_, 0, v___y_1698_);
v___x_1703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
lean_ctor_set(v___x_1703_, 1, v___y_1700_);
v_tag_1704_ = 0;
struct lean_results_1 _res = {v___x_1703_, v_tag_1704_};
return _res;
}
else
{
uint8_t v_tag_1705_; 
lean_dec(v___y_1698_);
v_tag_1705_ = 1;
struct lean_results_1 _res = {v___y_1700_, v_tag_1705_};
return _res;
}
}
else
{
uint8_t v_tag_1706_; 
lean_dec_ref(v_alts_1696_);
lean_dec(v_expty_x3f_1685_);
lean_dec(v___y_1684_);
lean_dec(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec(v___y_1679_);
v_tag_1706_ = 1;
struct lean_results_1 _res = {v___y_1698_, v_tag_1706_};
return _res;
}
}
}
v___jp_1707_:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v___x_1718_ = lean_unsigned_to_nat(6u);
v___x_1719_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1718_);
v___x_1720_ = l_Lean_Syntax_isNone(v___x_1719_);
if (v___x_1720_ == 0)
{
uint8_t v___x_1721_; 
lean_inc(v___x_1719_);
v___x_1721_ = l_Lean_Syntax_matchesNull(v___x_1719_, v___y_1711_);
if (v___x_1721_ == 0)
{
lean_dec(v___x_1719_);
lean_dec(v_cat_x3f_1715_);
lean_dec(v___y_1714_);
lean_dec(v___y_1712_);
lean_dec(v___y_1710_);
lean_dec(v___y_1709_);
lean_dec(v_stx_1624_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_expty_x3f_1724_; lean_object* v___x_1725_; 
v_expty_x3f_1724_ = l_Lean_Syntax_getArg(v___x_1719_, v___y_1708_);
lean_dec(v___x_1719_);
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_expty_x3f_1724_);
v___y_1679_ = v___y_1709_;
v___y_1680_ = v___y_1710_;
v___y_1681_ = v_cat_x3f_1715_;
v___y_1682_ = v___y_1712_;
v___y_1683_ = v___y_1713_;
v___y_1684_ = v___y_1714_;
v_expty_x3f_1685_ = v___x_1725_;
v___y_1686_ = v___y_1716_;
v___y_1687_ = v___y_1717_;
goto v___jp_1678_;
}
}
else
{
lean_object* v___x_1726_; 
lean_dec(v___x_1719_);
v___x_1726_ = lean_box(0);
v___y_1679_ = v___y_1709_;
v___y_1680_ = v___y_1710_;
v___y_1681_ = v_cat_x3f_1715_;
v___y_1682_ = v___y_1712_;
v___y_1683_ = v___y_1713_;
v___y_1684_ = v___y_1714_;
v_expty_x3f_1685_ = v___x_1726_;
v___y_1686_ = v___y_1716_;
v___y_1687_ = v___y_1717_;
goto v___jp_1678_;
}
}
v___jp_1727_:
{
lean_object* v___x_1733_; lean_object* v_attrKind_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1733_ = lean_unsigned_to_nat(2u);
v_attrKind_1734_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1733_);
v___x_1735_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1736_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__3));
lean_inc(v_attrKind_1734_);
v___x_1737_ = l_Lean_Syntax_isOfKind(v_attrKind_1734_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_dec(v_attrKind_1734_);
lean_dec(v_attrs_x3f_1732_);
lean_dec(v___y_1730_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v___x_1740_ = lean_unsigned_to_nat(4u);
v___x_1741_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1740_);
lean_inc(v___x_1741_);
v___x_1742_ = l_Lean_Syntax_matchesNull(v___x_1741_, v___x_1635_);
if (v___x_1742_ == 0)
{
lean_object* v___x_1743_; uint8_t v___x_1744_; 
lean_dec_ref(v___f_1623_);
v___x_1743_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_1741_);
v___x_1744_ = l_Lean_Syntax_matchesNull(v___x_1741_, v___x_1743_);
if (v___x_1744_ == 0)
{
lean_dec(v___x_1741_);
lean_dec(v_attrKind_1734_);
lean_dec(v_attrs_x3f_1732_);
lean_dec(v___y_1730_);
lean_dec(v_stx_1624_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1747_; lean_object* v_kind_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; 
v___x_1747_ = lean_unsigned_to_nat(3u);
v_kind_1748_ = l_Lean_Syntax_getArg(v___x_1741_, v___x_1747_);
lean_dec(v___x_1741_);
v___x_1749_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1743_);
v___x_1750_ = l_Lean_Syntax_isNone(v___x_1749_);
if (v___x_1750_ == 0)
{
uint8_t v___x_1751_; 
lean_inc(v___x_1749_);
v___x_1751_ = l_Lean_Syntax_matchesNull(v___x_1749_, v___x_1733_);
if (v___x_1751_ == 0)
{
lean_dec(v___x_1749_);
lean_dec(v_kind_1748_);
lean_dec(v_attrKind_1734_);
lean_dec(v_attrs_x3f_1732_);
lean_dec(v___y_1730_);
lean_dec(v_stx_1624_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_cat_x3f_1754_; lean_object* v___x_1755_; 
v_cat_x3f_1754_ = l_Lean_Syntax_getArg(v___x_1749_, v___y_1731_);
lean_dec(v___x_1749_);
v___x_1755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1755_, 0, v_cat_x3f_1754_);
v___y_1708_ = v___y_1731_;
v___y_1709_ = v_attrKind_1734_;
v___y_1710_ = v_kind_1748_;
v___y_1711_ = v___x_1733_;
v___y_1712_ = v___y_1730_;
v___y_1713_ = v___x_1735_;
v___y_1714_ = v_attrs_x3f_1732_;
v_cat_x3f_1715_ = v___x_1755_;
v___y_1716_ = v___y_1729_;
v___y_1717_ = v___y_1728_;
goto v___jp_1707_;
}
}
else
{
lean_object* v___x_1756_; 
lean_dec(v___x_1749_);
v___x_1756_ = lean_box(0);
v___y_1708_ = v___y_1731_;
v___y_1709_ = v_attrKind_1734_;
v___y_1710_ = v_kind_1748_;
v___y_1711_ = v___x_1733_;
v___y_1712_ = v___y_1730_;
v___y_1713_ = v___x_1735_;
v___y_1714_ = v_attrs_x3f_1732_;
v_cat_x3f_1715_ = v___x_1756_;
v___y_1716_ = v___y_1729_;
v___y_1717_ = v___y_1728_;
goto v___jp_1707_;
}
}
}
else
{
lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; 
lean_dec(v___x_1741_);
v___x_1757_ = lean_unsigned_to_nat(5u);
v___x_1758_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1757_);
v___x_1759_ = l_Lean_Syntax_isNone(v___x_1758_);
if (v___x_1759_ == 0)
{
uint8_t v___x_1760_; 
lean_inc(v___x_1758_);
v___x_1760_ = l_Lean_Syntax_matchesNull(v___x_1758_, v___x_1733_);
if (v___x_1760_ == 0)
{
lean_dec(v___x_1758_);
lean_dec(v_attrKind_1734_);
lean_dec(v_attrs_x3f_1732_);
lean_dec(v___y_1730_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_cat_x3f_1763_; lean_object* v___x_1764_; 
v_cat_x3f_1763_ = l_Lean_Syntax_getArg(v___x_1758_, v___y_1731_);
lean_dec(v___x_1758_);
v___x_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1764_, 0, v_cat_x3f_1763_);
v___y_1661_ = v_attrKind_1734_;
v___y_1662_ = v___y_1730_;
v___y_1663_ = v_attrs_x3f_1732_;
v___y_1664_ = v___y_1731_;
v___y_1665_ = v___x_1733_;
v_cat_x3f_1666_ = v___x_1764_;
v___y_1667_ = v___y_1729_;
v___y_1668_ = v___y_1728_;
goto v___jp_1660_;
}
}
else
{
lean_object* v___x_1765_; 
lean_dec(v___x_1758_);
v___x_1765_ = lean_box(0);
v___y_1661_ = v_attrKind_1734_;
v___y_1662_ = v___y_1730_;
v___y_1663_ = v_attrs_x3f_1732_;
v___y_1664_ = v___y_1731_;
v___y_1665_ = v___x_1733_;
v_cat_x3f_1666_ = v___x_1765_;
v___y_1667_ = v___y_1729_;
v___y_1668_ = v___y_1728_;
goto v___jp_1660_;
}
}
}
}
v___jp_1766_:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; 
v___x_1770_ = lean_unsigned_to_nat(1u);
v___x_1771_ = l_Lean_Syntax_getArg(v_stx_1624_, v___x_1770_);
v___x_1772_ = l_Lean_Syntax_isNone(v___x_1771_);
if (v___x_1772_ == 0)
{
uint8_t v___x_1773_; 
lean_inc(v___x_1771_);
v___x_1773_ = l_Lean_Syntax_matchesNull(v___x_1771_, v___x_1770_);
if (v___x_1773_ == 0)
{
lean_dec(v___x_1771_);
lean_dec(v_doc_x3f_1767_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1776_; lean_object* v___x_1777_; uint8_t v___x_1778_; 
v___x_1776_ = l_Lean_Syntax_getArg(v___x_1771_, v___x_1635_);
lean_dec(v___x_1771_);
v___x_1777_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__4));
lean_inc(v___x_1776_);
v___x_1778_ = l_Lean_Syntax_isOfKind(v___x_1776_, v___x_1777_);
if (v___x_1778_ == 0)
{
lean_dec(v___x_1776_);
lean_dec(v_doc_x3f_1767_);
lean_dec(v_stx_1624_);
lean_dec_ref(v___f_1623_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_1781_; lean_object* v_attrs_x3f_1782_; lean_object* v___x_1783_; 
v___x_1781_ = l_Lean_Syntax_getArg(v___x_1776_, v___x_1770_);
lean_dec(v___x_1776_);
v_attrs_x3f_1782_ = l_Lean_Syntax_getArgs(v___x_1781_);
lean_dec(v___x_1781_);
v___x_1783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1783_, 0, v_attrs_x3f_1782_);
v___y_1728_ = v___y_1769_;
v___y_1729_ = v___y_1768_;
v___y_1730_ = v_doc_x3f_1767_;
v___y_1731_ = v___x_1770_;
v_attrs_x3f_1732_ = v___x_1783_;
goto v___jp_1727_;
}
}
}
else
{
lean_object* v___x_1784_; 
lean_dec(v___x_1771_);
v___x_1784_ = lean_box(0);
v___y_1728_ = v___y_1769_;
v___y_1729_ = v___y_1768_;
v___y_1730_ = v_doc_x3f_1767_;
v___y_1731_ = v___x_1770_;
v_attrs_x3f_1732_ = v___x_1784_;
goto v___jp_1727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___boxed(lean_object* v___f_1798_, lean_object* v_stx_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
lean_object* v_res_1803_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRules___lam__2(v___f_1798_, v_stx_1799_, v___y_1800_, v___y_1801_);
v_res_1803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1803_, 0, _res.v0);
}
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
return v_res_1803_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElabRules(lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v___f_1811_; 
v___f_1811_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___closed__1));
return l_Lean_Elab_Command_adaptRulesExpander(v___f_1811_, v_a_1807_, v_a_1808_, v_a_1809_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___boxed(lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_){
_start:
{
lean_object* v_res_1818_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElabRules(v_a_1814_, v_a_1815_, v_a_1816_);
v_res_1818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1818_, 0, _res.v0);
}
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
return v_res_1818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1(){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1826_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1827_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__0));
v___x_1828_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1));
v___x_1829_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabElabRules___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1826_, v___x_1827_, v___x_1828_, v___x_1829_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___boxed(lean_object* v_a_1832_){
_start:
{
lean_object* v_res_1833_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1();
v_res_1833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1833_, 0, _res.v0);
}
return v_res_1833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3(){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1860_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1));
v___x_1861_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1860_, v___x_1861_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___boxed(lean_object* v_a_1864_){
_start:
{
lean_object* v_res_1865_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3();
v_res_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1865_, 0, _res.v0);
}
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(size_t v_sz_1866_, size_t v_i_1867_, lean_object* v_bs_1868_){
_start:
{
uint8_t v___x_1869_; 
v___x_1869_ = lean_usize_dec_lt(v_i_1867_, v_sz_1866_);
if (v___x_1869_ == 0)
{
return v_bs_1868_;
}
else
{
lean_object* v_v_1870_; lean_object* v___x_1871_; lean_object* v_bs_x27_1872_; size_t v___x_1873_; size_t v___x_1874_; lean_object* v___x_1875_; 
v_v_1870_ = lean_array_uget(v_bs_1868_, v_i_1867_);
v___x_1871_ = lean_unsigned_to_nat(0u);
v_bs_x27_1872_ = lean_array_uset(v_bs_1868_, v_i_1867_, v___x_1871_);
v___x_1873_ = ((size_t)1ULL);
v___x_1874_ = lean_usize_add(v_i_1867_, v___x_1873_);
v___x_1875_ = lean_array_uset(v_bs_x27_1872_, v_i_1867_, v_v_1870_);
v_i_1867_ = v___x_1874_;
v_bs_1868_ = v___x_1875_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2___boxed(lean_object* v_sz_1877_, lean_object* v_i_1878_, lean_object* v_bs_1879_){
_start:
{
size_t v_sz_boxed_1880_; size_t v_i_boxed_1881_; lean_object* v_res_1882_; 
v_sz_boxed_1880_ = lean_unbox_usize(v_sz_1877_);
lean_dec(v_sz_1877_);
v_i_boxed_1881_ = lean_unbox_usize(v_i_1878_);
lean_dec(v_i_1878_);
v_res_1882_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(v_sz_boxed_1880_, v_i_boxed_1881_, v_bs_1879_);
return v_res_1882_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(size_t v_sz_1883_, size_t v_i_1884_, lean_object* v_bs_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_usize_dec_lt(v_i_1884_, v_sz_1883_);
if (v___x_1889_ == 0)
{
uint8_t v_tag_1890_; 
v_tag_1890_ = 0;
struct lean_results_1 _res = {v_bs_1885_, v_tag_1890_};
return _res;
}
else
{
lean_object* v_v_1891_; lean_object* v___x_1892_; lean_object* v_bs_x27_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; 
v_v_1891_ = lean_array_uget(v_bs_1885_, v_i_1884_);
v___x_1892_ = lean_unsigned_to_nat(0u);
v_bs_x27_1893_ = lean_array_uset(v_bs_1885_, v_i_1884_, v___x_1892_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_expandMacroArg(v_v_1891_, v___y_1886_, v___y_1887_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
size_t v___x_1896_; size_t v___x_1897_; lean_object* v___x_1898_; 
v___x_1896_ = ((size_t)1ULL);
v___x_1897_ = lean_usize_add(v_i_1884_, v___x_1896_);
v___x_1898_ = lean_array_uset(v_bs_x27_1893_, v_i_1884_, v___y_1894_);
v_i_1884_ = v___x_1897_;
v_bs_1885_ = v___x_1898_;
goto _start;
}
else
{
uint8_t v_tag_1901_; 
lean_dec_ref(v_bs_x27_1893_);
v_tag_1901_ = 1;
struct lean_results_1 _res = {v___y_1894_, v_tag_1901_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1___boxed(lean_object* v_sz_1902_, lean_object* v_i_1903_, lean_object* v_bs_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
size_t v_sz_boxed_1908_; size_t v_i_boxed_1909_; lean_object* v_res_1910_; 
v_sz_boxed_1908_ = lean_unbox_usize(v_sz_1902_);
lean_dec(v_sz_1902_);
v_i_boxed_1909_ = lean_unbox_usize(v_i_1903_);
lean_dec(v_i_1903_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(v_sz_boxed_1908_, v_i_boxed_1909_, v_bs_1904_, v___y_1905_, v___y_1906_);
v_res_1910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1910_, 0, _res.v0);
}
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1905_);
return v_res_1910_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(lean_object* v_keys_1911_, lean_object* v_k_1912_, uint8_t v_miss_1913_, size_t v_i_1914_){
_start:
{
size_t v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = lean_array_size(v_keys_1911_);
v___x_1916_ = lean_usize_dec_lt(v_i_1914_, v___x_1915_);
if (v___x_1916_ == 0)
{
return v_miss_1913_;
}
else
{
lean_object* v_key_1917_; uint8_t v___x_1918_; 
v_key_1917_ = lean_array_uget_borrowed(v_keys_1911_, v_i_1914_);
v___x_1918_ = l_Lean_instBEqExtraModUse_beq(v_k_1912_, v_key_1917_);
if (v___x_1918_ == 0)
{
size_t v___x_1919_; size_t v___x_1920_; 
v___x_1919_ = ((size_t)1ULL);
v___x_1920_ = lean_usize_add(v_i_1914_, v___x_1919_);
v_i_1914_ = v___x_1920_;
goto _start;
}
else
{
return v___x_1918_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg___boxed(lean_object* v_keys_1922_, lean_object* v_k_1923_, lean_object* v_miss_1924_, lean_object* v_i_1925_){
_start:
{
uint8_t v_miss_boxed_1926_; size_t v_i_boxed_1927_; uint8_t v_res_1928_; lean_object* v_r_1929_; 
v_miss_boxed_1926_ = lean_unbox(v_miss_1924_);
v_i_boxed_1927_ = lean_unbox_usize(v_i_1925_);
lean_dec(v_i_1925_);
v_res_1928_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(v_keys_1922_, v_k_1923_, v_miss_boxed_1926_, v_i_boxed_1927_);
lean_dec_ref(v_k_1923_);
lean_dec_ref(v_keys_1922_);
v_r_1929_ = lean_box(v_res_1928_);
return v_r_1929_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(lean_object* v_x_1930_, size_t v_x_1931_, lean_object* v_x_1932_){
_start:
{
if (lean_ptr_tag(v_x_1930_) == 0)
{
lean_object* v_es_1933_; lean_object* v___x_1934_; size_t v___x_1935_; size_t v___x_1936_; lean_object* v_j_1937_; lean_object* v___x_1938_; 
v_es_1933_ = lean_ctor_get(v_x_1930_, 0);
v___x_1934_ = lean_box(2);
v___x_1935_ = ((size_t)31ULL);
v___x_1936_ = lean_usize_land(v_x_1931_, v___x_1935_);
v_j_1937_ = lean_usize_to_nat(v___x_1936_);
v___x_1938_ = lean_array_get_borrowed(v___x_1934_, v_es_1933_, v_j_1937_);
lean_dec(v_j_1937_);
switch(lean_obj_tag(v___x_1938_))
{
case 0:
{
lean_object* v_key_1939_; uint8_t v___x_1940_; 
v_key_1939_ = lean_ctor_get(v___x_1938_, 0);
v___x_1940_ = l_Lean_instBEqExtraModUse_beq(v_x_1932_, v_key_1939_);
return v___x_1940_;
}
case 1:
{
lean_object* v_node_1941_; size_t v___x_1942_; size_t v___x_1943_; 
v_node_1941_ = lean_ctor_get(v___x_1938_, 0);
v___x_1942_ = ((size_t)5ULL);
v___x_1943_ = lean_usize_shift_right(v_x_1931_, v___x_1942_);
v_x_1930_ = v_node_1941_;
v_x_1931_ = v___x_1943_;
goto _start;
}
case 2:
{
uint8_t v___x_1945_; 
v___x_1945_ = 0;
return v___x_1945_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1946_; uint8_t v___x_1947_; size_t v_i_1948_; uint8_t v___x_1949_; 
v_ks_1946_ = lean_ctor_get(v_x_1930_, 0);
v___x_1947_ = 0;
v_i_1948_ = ((size_t)0ULL);
v___x_1949_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(v_ks_1946_, v_x_1932_, v___x_1947_, v_i_1948_);
return v___x_1949_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v_x_1950_, lean_object* v_x_1951_, lean_object* v_x_1952_){
_start:
{
size_t v_x_15433__boxed_1953_; uint8_t v_res_1954_; lean_object* v_r_1955_; 
v_x_15433__boxed_1953_ = lean_unbox_usize(v_x_1951_);
lean_dec(v_x_1951_);
v_res_1954_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(v_x_1950_, v_x_15433__boxed_1953_, v_x_1952_);
lean_dec_ref(v_x_1952_);
lean_dec_ref(v_x_1950_);
v_r_1955_ = lean_box(v_res_1954_);
return v_r_1955_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(lean_object* v_x_1956_, lean_object* v_x_1957_){
_start:
{
uint64_t v___x_1958_; size_t v___x_1959_; uint8_t v___x_1960_; 
v___x_1958_ = l_Lean_instHashableExtraModUse_hash(v_x_1957_);
v___x_1959_ = lean_uint64_to_usize(v___x_1958_);
v___x_1960_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(v_x_1956_, v___x_1959_, v_x_1957_);
return v___x_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg___boxed(lean_object* v_x_1961_, lean_object* v_x_1962_){
_start:
{
uint8_t v_res_1963_; lean_object* v_r_1964_; 
v_res_1963_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(v_x_1961_, v_x_1962_);
lean_dec_ref(v_x_1962_);
lean_dec_ref(v_x_1961_);
v_r_1964_ = lean_box(v_res_1963_);
return v_r_1964_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(lean_object* v_cls_1968_, lean_object* v_msg_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v___y_1973_; uint8_t v___y_1974_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1970_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
lean_object* v___y_1975_; uint8_t v___y_1976_; lean_object* v___x_1977_; lean_object* v_traceState_1978_; lean_object* v_env_1979_; lean_object* v_messages_1980_; lean_object* v_scopes_1981_; lean_object* v_usedQuotCtxts_1982_; lean_object* v_nextMacroScope_1983_; lean_object* v_maxRecDepth_1984_; lean_object* v_ngen_1985_; lean_object* v_auxDeclNGen_1986_; lean_object* v_infoState_1987_; lean_object* v_snapshotTasks_1988_; lean_object* v_prevLinterStates_1989_; lean_object* v_codeQualityEntryTasks_1990_; lean_object* v___x_1992_; uint8_t v_isShared_1993_; uint8_t v_isSharedCheck_2018_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msg_1969_, v___y_1971_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
v___x_1977_ = lean_st_ref_take(v___y_1971_);
v_traceState_1978_ = lean_ctor_get(v___x_1977_, 9);
v_env_1979_ = lean_ctor_get(v___x_1977_, 0);
v_messages_1980_ = lean_ctor_get(v___x_1977_, 1);
v_scopes_1981_ = lean_ctor_get(v___x_1977_, 2);
v_usedQuotCtxts_1982_ = lean_ctor_get(v___x_1977_, 3);
v_nextMacroScope_1983_ = lean_ctor_get(v___x_1977_, 4);
v_maxRecDepth_1984_ = lean_ctor_get(v___x_1977_, 5);
v_ngen_1985_ = lean_ctor_get(v___x_1977_, 6);
v_auxDeclNGen_1986_ = lean_ctor_get(v___x_1977_, 7);
v_infoState_1987_ = lean_ctor_get(v___x_1977_, 8);
v_snapshotTasks_1988_ = lean_ctor_get(v___x_1977_, 10);
v_prevLinterStates_1989_ = lean_ctor_get(v___x_1977_, 11);
v_codeQualityEntryTasks_1990_ = lean_ctor_get(v___x_1977_, 12);
v_isSharedCheck_2018_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_2018_ == 0)
{
v___x_1992_ = v___x_1977_;
v_isShared_1993_ = v_isSharedCheck_2018_;
goto v_resetjp_1991_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1990_);
lean_inc(v_prevLinterStates_1989_);
lean_inc(v_snapshotTasks_1988_);
lean_inc(v_traceState_1978_);
lean_inc(v_infoState_1987_);
lean_inc(v_auxDeclNGen_1986_);
lean_inc(v_ngen_1985_);
lean_inc(v_maxRecDepth_1984_);
lean_inc(v_nextMacroScope_1983_);
lean_inc(v_usedQuotCtxts_1982_);
lean_inc(v_scopes_1981_);
lean_inc(v_messages_1980_);
lean_inc(v_env_1979_);
lean_dec(v___x_1977_);
v___x_1992_ = lean_box(0);
v_isShared_1993_ = v_isSharedCheck_2018_;
goto v_resetjp_1991_;
}
v_resetjp_1991_:
{
uint64_t v_tid_1994_; lean_object* v_traces_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2017_; 
v_tid_1994_ = lean_ctor_get_uint64(v_traceState_1978_, sizeof(void*)*1);
v_traces_1995_ = lean_ctor_get(v_traceState_1978_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v_traceState_1978_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_1997_ = v_traceState_1978_;
v_isShared_1998_ = v_isSharedCheck_2017_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_traces_1995_);
lean_dec(v_traceState_1978_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2017_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; double v___x_2001_; uint8_t v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2010_; 
v___x_1999_ = lean_box(0);
v___x_2000_ = lean_box(0);
v___x_2001_ = lean_float_of_bits(0ULL);
v___x_2002_ = 0;
v___x_2003_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0));
v___x_2004_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2004_, 0, v_cls_1968_);
lean_ctor_set(v___x_2004_, 1, v___x_2000_);
lean_ctor_set(v___x_2004_, 2, v___x_2003_);
lean_ctor_set_float(v___x_2004_, sizeof(void*)*3, v___x_2001_);
lean_ctor_set_float(v___x_2004_, sizeof(void*)*3 + 8, v___x_2001_);
lean_ctor_set_uint8(v___x_2004_, sizeof(void*)*3 + 16, v___x_2002_);
v___x_2005_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__1));
v___x_2006_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2004_);
lean_ctor_set(v___x_2006_, 1, v___y_1975_);
lean_ctor_set(v___x_2006_, 2, v___x_2005_);
v___x_2007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2007_, 0, v___y_1973_);
lean_ctor_set(v___x_2007_, 1, v___x_2006_);
v___x_2008_ = l_Lean_PersistentArray_push___redArg(v_traces_1995_, v___x_2007_);
if (v_isShared_1998_ == 0)
{
lean_ctor_set(v___x_1997_, 0, v___x_2008_);
v___x_2010_ = v___x_1997_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v___x_2008_);
lean_ctor_set_uint64(v_reuseFailAlloc_2016_, sizeof(void*)*1, v_tid_1994_);
v___x_2010_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2012_; 
if (v_isShared_1993_ == 0)
{
lean_ctor_set(v___x_1992_, 9, v___x_2010_);
v___x_2012_ = v___x_1992_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v_env_1979_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_messages_1980_);
lean_ctor_set(v_reuseFailAlloc_2015_, 2, v_scopes_1981_);
lean_ctor_set(v_reuseFailAlloc_2015_, 3, v_usedQuotCtxts_1982_);
lean_ctor_set(v_reuseFailAlloc_2015_, 4, v_nextMacroScope_1983_);
lean_ctor_set(v_reuseFailAlloc_2015_, 5, v_maxRecDepth_1984_);
lean_ctor_set(v_reuseFailAlloc_2015_, 6, v_ngen_1985_);
lean_ctor_set(v_reuseFailAlloc_2015_, 7, v_auxDeclNGen_1986_);
lean_ctor_set(v_reuseFailAlloc_2015_, 8, v_infoState_1987_);
lean_ctor_set(v_reuseFailAlloc_2015_, 9, v___x_2010_);
lean_ctor_set(v_reuseFailAlloc_2015_, 10, v_snapshotTasks_1988_);
lean_ctor_set(v_reuseFailAlloc_2015_, 11, v_prevLinterStates_1989_);
lean_ctor_set(v_reuseFailAlloc_2015_, 12, v_codeQualityEntryTasks_1990_);
v___x_2012_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; uint8_t v_tag_2014_; 
v___x_2013_ = lean_st_ref_put(v___y_1971_, v___x_2012_);
v_tag_2014_ = 0;
struct lean_results_1 _res = {v___x_1999_, v_tag_2014_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2019_; 
lean_dec_ref(v_msg_1969_);
lean_dec(v_cls_1968_);
v_tag_2019_ = 1;
struct lean_results_1 _res = {v___y_1973_, v_tag_2019_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___boxed(lean_object* v_cls_2020_, lean_object* v_msg_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v_res_2025_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(v_cls_2020_, v_msg_2021_, v___y_2022_, v___y_2023_);
v_res_2025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2025_, 0, _res.v0);
}
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___lam__0(lean_object* v_addEntryFn_2026_, lean_object* v_entry_2027_, lean_object* v_s_2028_){
_start:
{
lean_object* v_importedEntries_2029_; lean_object* v_state_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2038_; 
v_importedEntries_2029_ = lean_ctor_get(v_s_2028_, 0);
v_state_2030_ = lean_ctor_get(v_s_2028_, 1);
v_isSharedCheck_2038_ = !lean_is_exclusive(v_s_2028_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2032_ = v_s_2028_;
v_isShared_2033_ = v_isSharedCheck_2038_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_state_2030_);
lean_inc(v_importedEntries_2029_);
lean_dec(v_s_2028_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2038_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v_state_2034_; lean_object* v___x_2036_; 
v_state_2034_ = lean_apply_2(v_addEntryFn_2026_, v_state_2030_, v_entry_2027_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 1, v_state_2034_);
v___x_2036_ = v___x_2032_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_importedEntries_2029_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_state_2034_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2039_; 
v___x_2039_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_2039_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2040_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0);
v___x_2041_ = lean_thunk_pure(v___x_2040_);
return v___x_2041_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2042_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1);
v___x_2043_ = lean_box(0);
v___x_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2043_);
lean_ctor_set(v___x_2044_, 1, v___x_2042_);
return v___x_2044_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2045_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2);
v___x_2046_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2045_);
return v___x_2046_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7(void){
_start:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2051_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__6));
v___x_2052_ = l_Lean_stringToMessageData(v___x_2051_);
return v___x_2052_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9(void){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__8));
v___x_2055_ = l_Lean_stringToMessageData(v___x_2054_);
return v___x_2055_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10(void){
_start:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; 
v___x_2056_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0));
v___x_2057_ = l_Lean_stringToMessageData(v___x_2056_);
return v___x_2057_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13(void){
_start:
{
lean_object* v_cls_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v_cls_2061_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5));
v___x_2062_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12));
v___x_2063_ = l_Lean_Name_append(v___x_2062_, v_cls_2061_);
return v___x_2063_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15(void){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__14));
v___x_2066_ = l_Lean_stringToMessageData(v___x_2065_);
return v___x_2066_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17(void){
_start:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; 
v___x_2068_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__16));
v___x_2069_ = l_Lean_stringToMessageData(v___x_2068_);
return v___x_2069_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(lean_object* v_mod_2074_, uint8_t v_isMeta_2075_, lean_object* v_hint_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_){
_start:
{
lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___y_2095_; lean_object* v___x_2099_; lean_object* v_env_2100_; uint8_t v_isExporting_2101_; lean_object* v_entry_2102_; lean_object* v___x_2103_; lean_object* v_env_2104_; lean_object* v___x_2105_; lean_object* v_toEnvExtension_2106_; lean_object* v_addEntryFn_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v_state_2113_; lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2197_; 
v___x_2099_ = lean_st_ref_get(v___y_2078_);
v_env_2100_ = lean_ctor_get(v___x_2099_, 0);
lean_inc_ref(v_env_2100_);
lean_dec(v___x_2099_);
v_isExporting_2101_ = lean_ctor_get_uint8(v_env_2100_, sizeof(void*)*13);
lean_dec_ref(v_env_2100_);
lean_inc(v_mod_2074_);
v_entry_2102_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_2102_, 0, v_mod_2074_);
lean_ctor_set_uint8(v_entry_2102_, sizeof(void*)*1, v_isExporting_2101_);
lean_ctor_set_uint8(v_entry_2102_, sizeof(void*)*1 + 1, v_isMeta_2075_);
v___x_2103_ = lean_st_ref_get(v___y_2078_);
v_env_2104_ = lean_ctor_get(v___x_2103_, 0);
lean_inc_ref(v_env_2104_);
lean_dec(v___x_2103_);
v___x_2105_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_2106_ = lean_ctor_get(v___x_2105_, 0);
v_addEntryFn_2107_ = lean_ctor_get(v___x_2105_, 3);
v___x_2108_ = lean_box(1);
v___x_2109_ = lean_box(0);
v___x_2110_ = 0;
v___x_2111_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3);
v___x_2112_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2111_, v_toEnvExtension_2106_, v_env_2104_, v___x_2108_, v___x_2109_, v___x_2110_);
lean_dec_ref(v_env_2104_);
v_state_2113_ = lean_ctor_get(v___x_2112_, 1);
v_isSharedCheck_2197_ = !lean_is_exclusive(v___x_2112_);
if (v_isSharedCheck_2197_ == 0)
{
lean_object* v_unused_2198_; 
v_unused_2198_ = lean_ctor_get(v___x_2112_, 0);
lean_dec(v_unused_2198_);
v___x_2115_ = v___x_2112_;
v_isShared_2116_ = v_isSharedCheck_2197_;
goto v_resetjp_2114_;
}
else
{
lean_inc(v_state_2113_);
lean_dec(v___x_2112_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2197_;
goto v_resetjp_2114_;
}
v___jp_2080_:
{
lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v_tag_2098_; 
v___x_2096_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2096_, 0, v___y_2095_);
lean_ctor_set(v___x_2096_, 1, v___y_2089_);
lean_ctor_set(v___x_2096_, 2, v___y_2082_);
lean_ctor_set(v___x_2096_, 3, v___y_2088_);
lean_ctor_set(v___x_2096_, 4, v___y_2090_);
lean_ctor_set(v___x_2096_, 5, v___y_2087_);
lean_ctor_set(v___x_2096_, 6, v___y_2085_);
lean_ctor_set(v___x_2096_, 7, v___y_2084_);
lean_ctor_set(v___x_2096_, 8, v___y_2094_);
lean_ctor_set(v___x_2096_, 9, v___y_2086_);
lean_ctor_set(v___x_2096_, 10, v___y_2093_);
lean_ctor_set(v___x_2096_, 11, v___y_2092_);
lean_ctor_set(v___x_2096_, 12, v___y_2081_);
v___x_2097_ = lean_st_ref_put(v___y_2083_, v___x_2096_);
v_tag_2098_ = 0;
struct lean_results_1 _res = {v___y_2091_, v_tag_2098_};
return _res;
}
v_resetjp_2114_:
{
lean_object* v_snd_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2195_; 
v_snd_2117_ = lean_ctor_get(v_state_2113_, 1);
v_isSharedCheck_2195_ = !lean_is_exclusive(v_state_2113_);
if (v_isSharedCheck_2195_ == 0)
{
lean_object* v_unused_2196_; 
v_unused_2196_ = lean_ctor_get(v_state_2113_, 0);
lean_dec(v_unused_2196_);
v___x_2119_ = v_state_2113_;
v_isShared_2120_ = v_isSharedCheck_2195_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_snd_2117_);
lean_dec(v_state_2113_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2195_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___x_2121_; uint8_t v___x_2122_; 
v___x_2121_ = lean_thunk_get_own(v_snd_2117_);
lean_dec(v_snd_2117_);
v___x_2122_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(v___x_2121_, v_entry_2102_);
lean_dec(v___x_2121_);
if (v___x_2122_ == 0)
{
lean_object* v___f_2123_; uint8_t v___x_2124_; lean_object* v___y_2126_; lean_object* v_cls_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v_scopes_2176_; lean_object* v___x_2177_; lean_object* v_opts_2178_; uint8_t v_hasTrace_2179_; 
lean_inc(v_addEntryFn_2107_);
v___f_2123_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___lam__0), 3, 2);
lean_closure_set(v___f_2123_, 0, v_addEntryFn_2107_);
lean_closure_set(v___f_2123_, 1, v_entry_2102_);
v___x_2124_ = 1;
v_cls_2147_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5));
v___x_2148_ = l_Lean_inheritedTraceOptions;
v___x_2149_ = lean_st_ref_get(v___x_2148_);
v___x_2150_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2151_ = lean_st_ref_get(v___y_2078_);
v_scopes_2176_ = lean_ctor_get(v___x_2151_, 2);
lean_inc(v_scopes_2176_);
lean_dec(v___x_2151_);
v___x_2177_ = l_List_head_x21___redArg(v___x_2150_, v_scopes_2176_);
lean_dec(v_scopes_2176_);
v_opts_2178_ = lean_ctor_get(v___x_2177_, 1);
lean_inc_ref(v_opts_2178_);
lean_dec(v___x_2177_);
v_hasTrace_2179_ = lean_ctor_get_uint8(v_opts_2178_, sizeof(void*)*1);
if (v_hasTrace_2179_ == 0)
{
lean_dec_ref(v_opts_2178_);
lean_dec(v___x_2149_);
lean_del_object(v___x_2119_);
lean_del_object(v___x_2115_);
lean_dec(v_hint_2076_);
lean_dec(v_mod_2074_);
v___y_2126_ = v___y_2078_;
goto v___jp_2125_;
}
else
{
lean_object* v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13);
v___x_2181_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2149_, v_opts_2178_, v___x_2180_);
lean_dec_ref(v_opts_2178_);
lean_dec(v___x_2149_);
if (v___x_2181_ == 0)
{
lean_del_object(v___x_2119_);
lean_del_object(v___x_2115_);
lean_dec(v_hint_2076_);
lean_dec(v_mod_2074_);
v___y_2126_ = v___y_2078_;
goto v___jp_2125_;
}
else
{
lean_object* v___x_2182_; lean_object* v___y_2184_; 
v___x_2182_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15);
if (v_isExporting_2101_ == 0)
{
lean_object* v___x_2191_; 
v___x_2191_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__20));
v___y_2184_ = v___x_2191_;
goto v___jp_2183_;
}
else
{
lean_object* v___x_2192_; 
v___x_2192_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__21));
v___y_2184_ = v___x_2192_;
goto v___jp_2183_;
}
v___jp_2183_:
{
lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; 
lean_inc_ref(v___y_2184_);
v___x_2185_ = l_Lean_stringToMessageData(v___y_2184_);
v___x_2186_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2182_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
v___x_2187_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17);
v___x_2188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2186_);
lean_ctor_set(v___x_2188_, 1, v___x_2187_);
if (v_isMeta_2075_ == 0)
{
lean_object* v___x_2189_; 
v___x_2189_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__18));
v___y_2161_ = v___x_2188_;
v___y_2162_ = v___x_2189_;
goto v___jp_2160_;
}
else
{
lean_object* v___x_2190_; 
v___x_2190_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__19));
v___y_2161_ = v___x_2188_;
v___y_2162_ = v___x_2190_;
goto v___jp_2160_;
}
}
}
}
v___jp_2125_:
{
lean_object* v___x_2127_; lean_object* v_env_2128_; lean_object* v_messages_2129_; lean_object* v_scopes_2130_; lean_object* v_usedQuotCtxts_2131_; lean_object* v_nextMacroScope_2132_; lean_object* v_maxRecDepth_2133_; lean_object* v_ngen_2134_; lean_object* v_auxDeclNGen_2135_; lean_object* v_infoState_2136_; lean_object* v_traceState_2137_; lean_object* v_snapshotTasks_2138_; lean_object* v_prevLinterStates_2139_; lean_object* v_codeQualityEntryTasks_2140_; lean_object* v_asyncMode_2141_; uint8_t v_logWrites_2142_; lean_object* v___x_2143_; 
v___x_2127_ = lean_st_ref_take(v___y_2126_);
v_env_2128_ = lean_ctor_get(v___x_2127_, 0);
lean_inc_ref(v_env_2128_);
v_messages_2129_ = lean_ctor_get(v___x_2127_, 1);
lean_inc_ref(v_messages_2129_);
v_scopes_2130_ = lean_ctor_get(v___x_2127_, 2);
lean_inc(v_scopes_2130_);
v_usedQuotCtxts_2131_ = lean_ctor_get(v___x_2127_, 3);
lean_inc(v_usedQuotCtxts_2131_);
v_nextMacroScope_2132_ = lean_ctor_get(v___x_2127_, 4);
lean_inc(v_nextMacroScope_2132_);
v_maxRecDepth_2133_ = lean_ctor_get(v___x_2127_, 5);
lean_inc(v_maxRecDepth_2133_);
v_ngen_2134_ = lean_ctor_get(v___x_2127_, 6);
lean_inc_ref(v_ngen_2134_);
v_auxDeclNGen_2135_ = lean_ctor_get(v___x_2127_, 7);
lean_inc_ref(v_auxDeclNGen_2135_);
v_infoState_2136_ = lean_ctor_get(v___x_2127_, 8);
lean_inc_ref(v_infoState_2136_);
v_traceState_2137_ = lean_ctor_get(v___x_2127_, 9);
lean_inc_ref(v_traceState_2137_);
v_snapshotTasks_2138_ = lean_ctor_get(v___x_2127_, 10);
lean_inc_ref(v_snapshotTasks_2138_);
v_prevLinterStates_2139_ = lean_ctor_get(v___x_2127_, 11);
lean_inc(v_prevLinterStates_2139_);
v_codeQualityEntryTasks_2140_ = lean_ctor_get(v___x_2127_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2140_);
lean_dec(v___x_2127_);
v_asyncMode_2141_ = lean_ctor_get(v_toEnvExtension_2106_, 2);
v_logWrites_2142_ = lean_ctor_get_uint8(v_toEnvExtension_2106_, sizeof(void*)*6);
v___x_2143_ = lean_box(0);
if (v_logWrites_2142_ == 0)
{
lean_object* v___x_2144_; 
lean_inc_ref(v_toEnvExtension_2106_);
v___x_2144_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2106_, v_env_2128_, v___f_2123_, v_asyncMode_2141_, v___x_2109_, v___x_2124_);
v___y_2081_ = v_codeQualityEntryTasks_2140_;
v___y_2082_ = v_scopes_2130_;
v___y_2083_ = v___y_2126_;
v___y_2084_ = v_auxDeclNGen_2135_;
v___y_2085_ = v_ngen_2134_;
v___y_2086_ = v_traceState_2137_;
v___y_2087_ = v_maxRecDepth_2133_;
v___y_2088_ = v_usedQuotCtxts_2131_;
v___y_2089_ = v_messages_2129_;
v___y_2090_ = v_nextMacroScope_2132_;
v___y_2091_ = v___x_2143_;
v___y_2092_ = v_prevLinterStates_2139_;
v___y_2093_ = v_snapshotTasks_2138_;
v___y_2094_ = v_infoState_2136_;
v___y_2095_ = v___x_2144_;
goto v___jp_2080_;
}
else
{
lean_object* v___x_2145_; lean_object* v___x_2146_; 
lean_inc_ref_n(v_toEnvExtension_2106_, 2);
v___x_2145_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2106_, v_env_2128_);
lean_dec_ref(v_env_2128_);
v___x_2146_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2106_, v___x_2145_, v___f_2123_, v_asyncMode_2141_, v___x_2109_, v___x_2124_);
v___y_2081_ = v_codeQualityEntryTasks_2140_;
v___y_2082_ = v_scopes_2130_;
v___y_2083_ = v___y_2126_;
v___y_2084_ = v_auxDeclNGen_2135_;
v___y_2085_ = v_ngen_2134_;
v___y_2086_ = v_traceState_2137_;
v___y_2087_ = v_maxRecDepth_2133_;
v___y_2088_ = v_usedQuotCtxts_2131_;
v___y_2089_ = v_messages_2129_;
v___y_2090_ = v_nextMacroScope_2132_;
v___y_2091_ = v___x_2143_;
v___y_2092_ = v_prevLinterStates_2139_;
v___y_2093_ = v_snapshotTasks_2138_;
v___y_2094_ = v_infoState_2136_;
v___y_2095_ = v___x_2146_;
goto v___jp_2080_;
}
}
v___jp_2152_:
{
lean_object* v___x_2156_; 
if (v_isShared_2120_ == 0)
{
lean_ctor_set_tag(v___x_2119_, 8);
lean_ctor_set(v___x_2119_, 1, v___y_2154_);
lean_ctor_set(v___x_2119_, 0, v___y_2153_);
v___x_2156_ = v___x_2119_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___y_2153_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v___y_2154_);
v___x_2156_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
lean_object* v___y_2157_; uint8_t v___y_2158_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(v_cls_2147_, v___x_2156_, v___y_2077_, v___y_2078_);
v___y_2157_ = _res.v0;
v___y_2158_ = _res.v1;
}
if (v___y_2158_ == 0)
{
lean_dec(v___y_2157_);
v___y_2126_ = v___y_2078_;
goto v___jp_2125_;
}
else
{
lean_dec_ref(v___f_2123_);
struct lean_results_1 _res = {v___y_2157_, v___y_2158_};
return _res;
}
}
}
v___jp_2160_:
{
lean_object* v___x_2163_; lean_object* v___x_2165_; 
lean_inc_ref(v___y_2162_);
v___x_2163_ = l_Lean_stringToMessageData(v___y_2162_);
if (v_isShared_2116_ == 0)
{
lean_ctor_set_tag(v___x_2115_, 8);
lean_ctor_set(v___x_2115_, 1, v___x_2163_);
lean_ctor_set(v___x_2115_, 0, v___y_2161_);
v___x_2165_ = v___x_2115_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___y_2161_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v___x_2163_);
v___x_2165_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; uint8_t v___x_2170_; 
v___x_2166_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7);
v___x_2167_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2165_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
v___x_2168_ = l_Lean_MessageData_ofName(v_mod_2074_);
v___x_2169_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2167_);
lean_ctor_set(v___x_2169_, 1, v___x_2168_);
v___x_2170_ = l_Lean_Name_isAnonymous(v_hint_2076_);
if (v___x_2170_ == 0)
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2171_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9);
v___x_2172_ = l_Lean_MessageData_ofName(v_hint_2076_);
v___x_2173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2171_);
lean_ctor_set(v___x_2173_, 1, v___x_2172_);
v___y_2153_ = v___x_2169_;
v___y_2154_ = v___x_2173_;
goto v___jp_2152_;
}
else
{
lean_object* v___x_2174_; 
lean_dec(v_hint_2076_);
v___x_2174_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10);
v___y_2153_ = v___x_2169_;
v___y_2154_ = v___x_2174_;
goto v___jp_2152_;
}
}
}
}
else
{
lean_object* v___x_2193_; uint8_t v_tag_2194_; 
lean_del_object(v___x_2119_);
lean_del_object(v___x_2115_);
lean_dec_ref_known(v_entry_2102_, 1);
lean_dec(v_hint_2076_);
lean_dec(v_mod_2074_);
v___x_2193_ = lean_box(0);
v_tag_2194_ = 0;
struct lean_results_1 _res = {v___x_2193_, v_tag_2194_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___boxed(lean_object* v_mod_2199_, lean_object* v_isMeta_2200_, lean_object* v_hint_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
uint8_t v_isMeta_boxed_2205_; lean_object* v_res_2206_; 
v_isMeta_boxed_2205_ = lean_unbox(v_isMeta_2200_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(v_mod_2199_, v_isMeta_boxed_2205_, v_hint_2201_, v___y_2202_, v___y_2203_);
v_res_2206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2206_, 0, _res.v0);
}
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
return v_res_2206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(lean_object* v___x_2207_, lean_object* v_declName_2208_, lean_object* v_as_2209_, size_t v_sz_2210_, size_t v_i_2211_, lean_object* v_b_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
uint8_t v___x_2216_; 
v___x_2216_ = lean_usize_dec_lt(v_i_2211_, v_sz_2210_);
if (v___x_2216_ == 0)
{
uint8_t v_tag_2217_; 
lean_dec(v_declName_2208_);
v_tag_2217_ = 0;
struct lean_results_1 _res = {v_b_2212_, v_tag_2217_};
return _res;
}
else
{
lean_object* v___x_2218_; lean_object* v_modules_2219_; lean_object* v___x_2220_; lean_object* v_a_2221_; lean_object* v___x_2222_; lean_object* v_toImport_2223_; lean_object* v_module_2224_; lean_object* v___x_2225_; uint8_t v___x_2226_; lean_object* v___y_2227_; uint8_t v___y_2228_; 
v___x_2218_ = l_Lean_Environment_header(v___x_2207_);
v_modules_2219_ = lean_ctor_get(v___x_2218_, 3);
lean_inc_ref(v_modules_2219_);
lean_dec_ref(v___x_2218_);
v___x_2220_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_2221_ = lean_array_uget_borrowed(v_as_2209_, v_i_2211_);
v___x_2222_ = lean_array_get(v___x_2220_, v_modules_2219_, v_a_2221_);
lean_dec_ref(v_modules_2219_);
v_toImport_2223_ = lean_ctor_get(v___x_2222_, 0);
lean_inc_ref(v_toImport_2223_);
lean_dec(v___x_2222_);
v_module_2224_ = lean_ctor_get(v_toImport_2223_, 0);
lean_inc(v_module_2224_);
lean_dec_ref(v_toImport_2223_);
v___x_2225_ = lean_box(0);
v___x_2226_ = 0;
lean_inc(v_declName_2208_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(v_module_2224_, v___x_2226_, v_declName_2208_, v___y_2213_, v___y_2214_);
v___y_2227_ = _res.v0;
v___y_2228_ = _res.v1;
}
if (v___y_2228_ == 0)
{
size_t v___x_2229_; size_t v___x_2230_; 
lean_dec(v___y_2227_);
v___x_2229_ = ((size_t)1ULL);
v___x_2230_ = lean_usize_add(v_i_2211_, v___x_2229_);
v_i_2211_ = v___x_2230_;
v_b_2212_ = v___x_2225_;
goto _start;
}
else
{
lean_dec(v_declName_2208_);
struct lean_results_1 _res = {v___y_2227_, v___y_2228_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4___boxed(lean_object* v___x_2233_, lean_object* v_declName_2234_, lean_object* v_as_2235_, lean_object* v_sz_2236_, lean_object* v_i_2237_, lean_object* v_b_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
size_t v_sz_boxed_2242_; size_t v_i_boxed_2243_; lean_object* v_res_2244_; 
v_sz_boxed_2242_ = lean_unbox_usize(v_sz_2236_);
lean_dec(v_sz_2236_);
v_i_boxed_2243_ = lean_unbox_usize(v_i_2237_);
lean_dec(v_i_2237_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(v___x_2233_, v_declName_2234_, v_as_2235_, v_sz_boxed_2242_, v_i_boxed_2243_, v_b_2238_, v___y_2239_, v___y_2240_);
v_res_2244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2244_, 0, _res.v0);
}
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec_ref(v_as_2235_);
lean_dec_ref(v___x_2233_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(lean_object* v_a_2245_, lean_object* v_x_2246_){
_start:
{
if (!lean_is_scalar(v_x_2246_))
{
lean_object* v_key_2248_; lean_object* v_value_2249_; lean_object* v_tail_2250_; uint8_t v___x_2251_; 
v_key_2248_ = lean_ctor_get(v_x_2246_, 0);
v_value_2249_ = lean_ctor_get(v_x_2246_, 1);
v_tail_2250_ = lean_ctor_get(v_x_2246_, 2);
v___x_2251_ = lean_name_eq(v_key_2248_, v_a_2245_);
if (v___x_2251_ == 0)
{
v_x_2246_ = v_tail_2250_;
goto _start;
}
else
{
lean_object* v___x_2253_; 
lean_inc(v_value_2249_);
v___x_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2253_, 0, v_value_2249_);
return v___x_2253_;
}
}
else
{
lean_object* v___x_2247_; 
v___x_2247_ = lean_box(0);
return v___x_2247_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg___boxed(lean_object* v_a_2254_, lean_object* v_x_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(v_a_2254_, v_x_2255_);
lean_dec(v_x_2255_);
lean_dec(v_a_2254_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(lean_object* v_m_2257_, lean_object* v_a_2258_){
_start:
{
lean_object* v_buckets_2259_; lean_object* v___x_2260_; uint64_t v___y_2262_; 
v_buckets_2259_ = lean_ctor_get(v_m_2257_, 1);
v___x_2260_ = lean_array_get_size(v_buckets_2259_);
if (lean_obj_tag(v_a_2258_) == 0)
{
uint64_t v___x_2276_; 
v___x_2276_ = 1723ULL;
v___y_2262_ = v___x_2276_;
goto v___jp_2261_;
}
else
{
uint64_t v_hash_2277_; 
v_hash_2277_ = lean_ctor_get_uint64(v_a_2258_, sizeof(void*)*2);
v___y_2262_ = v_hash_2277_;
goto v___jp_2261_;
}
v___jp_2261_:
{
uint64_t v___x_2263_; uint64_t v___x_2264_; uint64_t v_fold_2265_; uint64_t v___x_2266_; uint64_t v___x_2267_; uint64_t v___x_2268_; size_t v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; size_t v___x_2272_; size_t v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2263_ = 32ULL;
v___x_2264_ = lean_uint64_shift_right(v___y_2262_, v___x_2263_);
v_fold_2265_ = lean_uint64_xor(v___y_2262_, v___x_2264_);
v___x_2266_ = 16ULL;
v___x_2267_ = lean_uint64_shift_right(v_fold_2265_, v___x_2266_);
v___x_2268_ = lean_uint64_xor(v_fold_2265_, v___x_2267_);
v___x_2269_ = lean_uint64_to_usize(v___x_2268_);
v___x_2270_ = lean_usize_of_nat(v___x_2260_);
v___x_2271_ = ((size_t)1ULL);
v___x_2272_ = lean_usize_sub(v___x_2270_, v___x_2271_);
v___x_2273_ = lean_usize_land(v___x_2269_, v___x_2272_);
v___x_2274_ = lean_array_uget_borrowed(v_buckets_2259_, v___x_2273_);
v___x_2275_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(v_a_2258_, v___x_2274_);
return v___x_2275_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_m_2278_, lean_object* v_a_2279_){
_start:
{
lean_object* v_res_2280_; 
v_res_2280_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(v_m_2278_, v_a_2279_);
lean_dec(v_a_2279_);
lean_dec_ref(v_m_2278_);
return v_res_2280_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2281_; 
v___x_2281_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2281_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2282_; lean_object* v___x_2283_; 
v___x_2282_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0);
v___x_2283_ = lean_thunk_pure(v___x_2282_);
return v___x_2283_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2(void){
_start:
{
lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
v___x_2284_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1);
v___x_2285_ = lean_box(0);
v___x_2286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2285_);
lean_ctor_set(v___x_2286_, 1, v___x_2284_);
return v___x_2286_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___x_2287_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2);
v___x_2288_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2287_);
return v___x_2288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(lean_object* v_declName_2291_, uint8_t v_isMeta_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_){
_start:
{
lean_object* v___x_2296_; lean_object* v_env_2300_; lean_object* v___y_2302_; lean_object* v___x_2309_; 
v___x_2296_ = lean_st_ref_get(v___y_2294_);
v_env_2300_ = lean_ctor_get(v___x_2296_, 0);
lean_inc_ref(v_env_2300_);
lean_dec(v___x_2296_);
v___x_2309_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2300_, v_declName_2291_);
if (!lean_is_scalar(v___x_2309_))
{
lean_object* v_val_2310_; lean_object* v___x_2311_; lean_object* v_modules_2312_; lean_object* v___x_2313_; uint8_t v___x_2314_; 
v_val_2310_ = lean_ctor_get(v___x_2309_, 0);
lean_inc(v_val_2310_);
lean_dec_ref_known(v___x_2309_, 1);
v___x_2311_ = l_Lean_Environment_header(v_env_2300_);
v_modules_2312_ = lean_ctor_get(v___x_2311_, 3);
lean_inc_ref(v_modules_2312_);
lean_dec_ref(v___x_2311_);
v___x_2313_ = lean_array_get_size(v_modules_2312_);
v___x_2314_ = lean_nat_dec_lt(v_val_2310_, v___x_2313_);
if (v___x_2314_ == 0)
{
lean_dec_ref(v_modules_2312_);
lean_dec(v_val_2310_);
lean_dec_ref(v_env_2300_);
lean_dec(v_declName_2291_);
goto v___jp_2297_;
}
else
{
lean_object* v___x_2315_; lean_object* v___x_2316_; uint8_t v___y_2318_; 
v___x_2315_ = lean_array_fget(v_modules_2312_, v_val_2310_);
lean_dec(v_val_2310_);
lean_dec_ref(v_modules_2312_);
v___x_2316_ = lean_st_ref_get(v___y_2294_);
if (v_isMeta_2292_ == 0)
{
lean_dec(v___x_2316_);
v___y_2318_ = v_isMeta_2292_;
goto v___jp_2317_;
}
else
{
lean_object* v_env_2336_; lean_object* v___x_2337_; uint8_t v___x_2338_; 
v_env_2336_ = lean_ctor_get(v___x_2316_, 0);
lean_inc_ref(v_env_2336_);
lean_dec(v___x_2316_);
v___x_2337_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2336_, v_declName_2291_);
lean_inc(v_declName_2291_);
v___x_2338_ = l_Lean_isMarkedMeta(v_env_2336_, v_declName_2291_, v___x_2337_);
lean_dec(v___x_2337_);
lean_dec_ref(v_env_2336_);
if (v___x_2338_ == 0)
{
v___y_2318_ = v_isMeta_2292_;
goto v___jp_2317_;
}
else
{
uint8_t v___x_2339_; 
v___x_2339_ = 0;
v___y_2318_ = v___x_2339_;
goto v___jp_2317_;
}
}
v___jp_2317_:
{
lean_object* v_toImport_2319_; lean_object* v_module_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
v_toImport_2319_ = lean_ctor_get(v___x_2315_, 0);
lean_inc_ref(v_toImport_2319_);
lean_dec(v___x_2315_);
v_module_2320_ = lean_ctor_get(v_toImport_2319_, 0);
lean_inc(v_module_2320_);
lean_dec_ref(v_toImport_2319_);
lean_inc(v_declName_2291_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(v_module_2320_, v___y_2318_, v_declName_2291_, v___y_2293_, v___y_2294_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
lean_object* v___x_2323_; lean_object* v_toEnvExtension_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; uint8_t v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v_state_2330_; lean_object* v_snd_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; 
lean_dec(v___y_2321_);
v___x_2323_ = l_Lean_indirectModUseExt;
v_toEnvExtension_2324_ = lean_ctor_get(v___x_2323_, 0);
v___x_2325_ = lean_box(1);
v___x_2326_ = lean_box(0);
v___x_2327_ = 0;
v___x_2328_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3);
v___x_2329_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2328_, v_toEnvExtension_2324_, v_env_2300_, v___x_2325_, v___x_2326_, v___x_2327_);
v_state_2330_ = lean_ctor_get(v___x_2329_, 1);
lean_inc(v_state_2330_);
lean_dec(v___x_2329_);
v_snd_2331_ = lean_ctor_get(v_state_2330_, 1);
lean_inc(v_snd_2331_);
lean_dec(v_state_2330_);
v___x_2332_ = lean_thunk_get_own(v_snd_2331_);
lean_dec(v_snd_2331_);
v___x_2333_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(v___x_2332_, v_declName_2291_);
lean_dec(v___x_2332_);
if (!lean_is_scalar(v___x_2333_))
{
lean_object* v_val_2335_; 
v_val_2335_ = lean_ctor_get(v___x_2333_, 0);
lean_inc(v_val_2335_);
lean_dec_ref_known(v___x_2333_, 1);
v___y_2302_ = v_val_2335_;
goto v___jp_2301_;
}
else
{
lean_object* v___x_2334_; 
v___x_2334_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__4));
v___y_2302_ = v___x_2334_;
goto v___jp_2301_;
}
}
else
{
lean_dec_ref(v_env_2300_);
lean_dec(v_declName_2291_);
struct lean_results_1 _res = {v___y_2321_, v___y_2322_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_2300_);
lean_dec(v_declName_2291_);
goto v___jp_2297_;
}
v___jp_2297_:
{
lean_object* v___x_2298_; uint8_t v_tag_2299_; 
v___x_2298_ = lean_box(0);
v_tag_2299_ = 0;
struct lean_results_1 _res = {v___x_2298_, v_tag_2299_};
return _res;
}
v___jp_2301_:
{
lean_object* v___x_2303_; size_t v_sz_2304_; size_t v___x_2305_; lean_object* v___y_2306_; uint8_t v___y_2307_; 
v___x_2303_ = lean_box(0);
v_sz_2304_ = lean_array_size(v___y_2302_);
v___x_2305_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(v_env_2300_, v_declName_2291_, v___y_2302_, v_sz_2304_, v___x_2305_, v___x_2303_, v___y_2293_, v___y_2294_);
v___y_2306_ = _res.v0;
v___y_2307_ = _res.v1;
}
lean_dec_ref(v___y_2302_);
lean_dec_ref(v_env_2300_);
if (v___y_2307_ == 0)
{
uint8_t v_tag_2308_; 
lean_dec(v___y_2306_);
v_tag_2308_ = 0;
struct lean_results_1 _res = {v___x_2303_, v_tag_2308_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2306_, v___y_2307_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___boxed(lean_object* v_declName_2340_, lean_object* v_isMeta_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
uint8_t v_isMeta_boxed_2345_; lean_object* v_res_2346_; 
v_isMeta_boxed_2345_ = lean_unbox(v_isMeta_2341_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(v_declName_2340_, v_isMeta_boxed_2345_, v___y_2342_, v___y_2343_);
v_res_2346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2346_, 0, _res.v0);
}
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
return v_res_2346_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(lean_object* v_as_x27_2347_, lean_object* v_b_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_){
_start:
{
if (!lean_is_scalar(v_as_x27_2347_))
{
lean_object* v_head_2353_; lean_object* v_tail_2354_; lean_object* v___x_2355_; uint8_t v___x_2356_; lean_object* v___y_2357_; uint8_t v___y_2358_; 
v_head_2353_ = lean_ctor_get(v_as_x27_2347_, 0);
v_tail_2354_ = lean_ctor_get(v_as_x27_2347_, 1);
v___x_2355_ = lean_box(0);
v___x_2356_ = 1;
lean_inc(v_head_2353_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(v_head_2353_, v___x_2356_, v___y_2349_, v___y_2350_);
v___y_2357_ = _res.v0;
v___y_2358_ = _res.v1;
}
if (v___y_2358_ == 0)
{
lean_dec(v___y_2357_);
v_as_x27_2347_ = v_tail_2354_;
v_b_2348_ = v___x_2355_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2357_, v___y_2358_};
return _res;
}
}
else
{
uint8_t v_tag_2352_; 
v_tag_2352_ = 0;
struct lean_results_1 _res = {v_b_2348_, v_tag_2352_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg___boxed(lean_object* v_as_x27_2361_, lean_object* v_b_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
lean_object* v_res_2366_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(v_as_x27_2361_, v_b_2362_, v___y_2363_, v___y_2364_);
v_res_2366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2366_, 0, _res.v0);
}
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
lean_dec(v_as_x27_2361_);
return v_res_2366_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2372_ = l_Lean_maxRecDepthErrorMessage;
v___x_2373_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2372_);
return v___x_2373_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4(void){
_start:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3);
v___x_2375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2375_, 0, v___x_2374_);
return v___x_2375_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; 
v___x_2376_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4);
v___x_2377_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2));
v___x_2378_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2378_, 0, v___x_2377_);
lean_ctor_set(v___x_2378_, 1, v___x_2376_);
return v___x_2378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(lean_object* v_ref_2379_){
_start:
{
lean_object* v___x_2381_; lean_object* v___x_2382_; uint8_t v_tag_2383_; 
v___x_2381_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5);
v___x_2382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2382_, 0, v_ref_2379_);
lean_ctor_set(v___x_2382_, 1, v___x_2381_);
v_tag_2383_ = 1;
struct lean_results_1 _res = {v___x_2382_, v_tag_2383_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___boxed(lean_object* v_ref_2384_, lean_object* v___y_2385_){
_start:
{
lean_object* v_res_2386_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(v_ref_2384_);
v_res_2386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2386_, 0, _res.v0);
}
return v_res_2386_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(lean_object* v_x_2387_, lean_object* v___y_2388_){
_start:
{
if (lean_ptr_tag(v_x_2387_) == 0)
{
lean_object* v_a_2389_; lean_object* v___x_2390_; 
v_a_2389_ = lean_ctor_get(v_x_2387_, 0);
lean_inc(v_a_2389_);
v___x_2390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2390_, 0, v_a_2389_);
lean_ctor_set(v___x_2390_, 1, v___y_2388_);
return v___x_2390_;
}
else
{
lean_object* v_a_2391_; lean_object* v___x_2392_; 
v_a_2391_ = lean_ctor_get(v_x_2387_, 0);
lean_inc(v_a_2391_);
v___x_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2392_, 0, v_a_2391_);
lean_ctor_set(v___x_2392_, 1, v___y_2388_);
return v___x_2392_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg___boxed(lean_object* v_x_2393_, lean_object* v___y_2394_){
_start:
{
lean_object* v_res_2395_; 
v_res_2395_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v_x_2393_, v___y_2394_);
lean_dec_ref(v_x_2393_);
return v_res_2395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2(lean_object* v_env_2396_, lean_object* v_stx_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_){
_start:
{
lean_object* v___x_2400_; 
v___x_2400_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_2396_, v_stx_2397_, v___y_2398_, v___y_2399_);
if (lean_ptr_tag(v___x_2400_) == 0)
{
lean_object* v_a_2401_; 
v_a_2401_ = lean_ctor_get(v___x_2400_, 0);
lean_inc(v_a_2401_);
if (!lean_is_scalar(v_a_2401_))
{
lean_object* v_val_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2440_; 
v_val_2412_ = lean_ctor_get(v_a_2401_, 0);
v_isSharedCheck_2440_ = !lean_is_exclusive(v_a_2401_);
if (v_isSharedCheck_2440_ == 0)
{
v___x_2414_ = v_a_2401_;
v_isShared_2415_ = v_isSharedCheck_2440_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_val_2412_);
lean_dec(v_a_2401_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2440_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v_snd_2416_; 
v_snd_2416_ = lean_ctor_get(v_val_2412_, 1);
lean_inc(v_snd_2416_);
lean_dec(v_val_2412_);
if (lean_obj_tag(v_snd_2416_) == 0)
{
lean_object* v_a_2417_; lean_object* v_a_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2426_; 
lean_del_object(v___x_2414_);
v_a_2417_ = lean_ctor_get(v___x_2400_, 1);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2400_, 2);
v_a_2418_ = lean_ctor_get(v_snd_2416_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_snd_2416_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2420_ = v_snd_2416_;
v_isShared_2421_ = v_isSharedCheck_2426_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_a_2418_);
lean_dec(v_snd_2416_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2426_;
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
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_a_2418_);
v___x_2423_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2422_;
}
v_reusejp_2422_:
{
lean_object* v___x_2424_; 
v___x_2424_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v___x_2423_, v_a_2417_);
lean_dec_ref(v___x_2423_);
return v___x_2424_;
}
}
}
else
{
lean_object* v_a_2427_; lean_object* v_a_2428_; lean_object* v___x_2430_; uint8_t v_isShared_2431_; uint8_t v_isSharedCheck_2439_; 
v_a_2427_ = lean_ctor_get(v___x_2400_, 1);
lean_inc(v_a_2427_);
lean_dec_ref_known(v___x_2400_, 2);
v_a_2428_ = lean_ctor_get(v_snd_2416_, 0);
v_isSharedCheck_2439_ = !lean_is_exclusive(v_snd_2416_);
if (v_isSharedCheck_2439_ == 0)
{
v___x_2430_ = v_snd_2416_;
v_isShared_2431_ = v_isSharedCheck_2439_;
goto v_resetjp_2429_;
}
else
{
lean_inc(v_a_2428_);
lean_dec(v_snd_2416_);
v___x_2430_ = lean_box(0);
v_isShared_2431_ = v_isSharedCheck_2439_;
goto v_resetjp_2429_;
}
v_resetjp_2429_:
{
lean_object* v___x_2433_; 
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 0, v_a_2428_);
v___x_2433_ = v___x_2414_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_a_2428_);
v___x_2433_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
lean_object* v___x_2435_; 
if (v_isShared_2431_ == 0)
{
lean_ctor_set(v___x_2430_, 0, v___x_2433_);
v___x_2435_ = v___x_2430_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2437_; 
v_reuseFailAlloc_2437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2437_, 0, v___x_2433_);
v___x_2435_ = v_reuseFailAlloc_2437_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
lean_object* v___x_2436_; 
v___x_2436_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v___x_2435_, v_a_2427_);
lean_dec_ref(v___x_2435_);
return v___x_2436_;
}
}
}
}
}
}
else
{
lean_object* v_a_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2410_; 
v_a_2402_ = lean_ctor_get(v___x_2400_, 1);
v_isSharedCheck_2410_ = !lean_is_exclusive(v___x_2400_);
if (v_isSharedCheck_2410_ == 0)
{
lean_object* v_unused_2411_; 
v_unused_2411_ = lean_ctor_get(v___x_2400_, 0);
lean_dec(v_unused_2411_);
v___x_2404_ = v___x_2400_;
v_isShared_2405_ = v_isSharedCheck_2410_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_a_2402_);
lean_dec(v___x_2400_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2410_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v___x_2406_; lean_object* v___x_2408_; 
v___x_2406_ = lean_box(0);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 0, v___x_2406_);
v___x_2408_ = v___x_2404_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2409_, 1, v_a_2402_);
v___x_2408_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
return v___x_2408_;
}
}
}
}
else
{
lean_object* v_a_2441_; lean_object* v_a_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2449_; 
v_a_2441_ = lean_ctor_get(v___x_2400_, 0);
v_a_2442_ = lean_ctor_get(v___x_2400_, 1);
v_isSharedCheck_2449_ = !lean_is_exclusive(v___x_2400_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2444_ = v___x_2400_;
v_isShared_2445_ = v_isSharedCheck_2449_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_a_2442_);
lean_inc(v_a_2441_);
lean_dec(v___x_2400_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2449_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
lean_object* v___x_2447_; 
if (v_isShared_2445_ == 0)
{
v___x_2447_ = v___x_2444_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v_a_2441_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_a_2442_);
v___x_2447_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
return v___x_2447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2___boxed(lean_object* v_env_2450_, lean_object* v_stx_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
lean_object* v_res_2454_; 
v_res_2454_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2(v_env_2450_, v_stx_2451_, v___y_2452_, v___y_2453_);
lean_dec_ref(v___y_2452_);
lean_dec_ref(v_env_2450_);
return v_res_2454_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(lean_object* v_env_2455_, lean_object* v_nm_2456_){
_start:
{
uint8_t v___x_2457_; uint8_t v___x_2458_; 
v___x_2457_ = 1;
v___x_2458_ = l_Lean_Environment_contains(v_env_2455_, v_nm_2456_, v___x_2457_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0___boxed(lean_object* v_env_2459_, lean_object* v_nm_2460_){
_start:
{
uint8_t v_res_2461_; lean_object* v_r_2462_; 
v_res_2461_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2459_, v_nm_2460_);
lean_dec(v_nm_2460_);
lean_dec_ref(v_env_2459_);
v_r_2462_ = lean_box(v_res_2461_);
return v_r_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1(lean_object* v_env_2463_, lean_object* v_declName_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_){
_start:
{
uint8_t v___x_2467_; lean_object* v_env_2468_; uint8_t v___x_2469_; 
v___x_2467_ = 0;
v_env_2468_ = l_Lean_Environment_setExporting(v_env_2463_, v___x_2467_);
v___x_2469_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2468_, v_declName_2464_);
if (v___x_2469_ == 0)
{
lean_object* v___x_2470_; uint8_t v___x_2471_; 
lean_inc(v_declName_2464_);
v___x_2470_ = l_Lean_mkPrivateName(v_env_2468_, v_declName_2464_);
v___x_2471_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2468_, v___x_2470_);
lean_dec(v___x_2470_);
if (v___x_2471_ == 0)
{
lean_object* v___x_2472_; 
v___x_2472_ = l_Lean_privateToUserName_x3f(v_declName_2464_);
if (!lean_is_scalar(v___x_2472_))
{
lean_object* v_val_2475_; uint8_t v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v_val_2475_ = lean_ctor_get(v___x_2472_, 0);
lean_inc(v_val_2475_);
lean_dec_ref_known(v___x_2472_, 1);
v___x_2476_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2468_, v_val_2475_);
lean_dec(v_val_2475_);
lean_dec_ref(v_env_2468_);
v___x_2477_ = lean_box(v___x_2476_);
v___x_2478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
lean_ctor_set(v___x_2478_, 1, v___y_2466_);
return v___x_2478_;
}
else
{
lean_object* v___x_2473_; lean_object* v___x_2474_; 
lean_dec_ref(v_env_2468_);
v___x_2473_ = lean_box(v___x_2471_);
v___x_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
lean_ctor_set(v___x_2474_, 1, v___y_2466_);
return v___x_2474_;
}
}
else
{
lean_object* v___x_2479_; lean_object* v___x_2480_; 
lean_dec_ref(v_env_2468_);
lean_dec(v_declName_2464_);
v___x_2479_ = lean_box(v___x_2471_);
v___x_2480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2479_);
lean_ctor_set(v___x_2480_, 1, v___y_2466_);
return v___x_2480_;
}
}
else
{
lean_object* v___x_2481_; lean_object* v___x_2482_; 
lean_dec_ref(v_env_2468_);
lean_dec(v_declName_2464_);
v___x_2481_ = lean_box(v___x_2469_);
v___x_2482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2481_);
lean_ctor_set(v___x_2482_, 1, v___y_2466_);
return v___x_2482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1___boxed(lean_object* v_env_2483_, lean_object* v_declName_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_){
_start:
{
lean_object* v_res_2487_; 
v_res_2487_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1(v_env_2483_, v_declName_2484_, v___y_2485_, v___y_2486_);
lean_dec_ref(v___y_2485_);
return v_res_2487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3(lean_object* v_currNamespace_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_){
_start:
{
lean_object* v___x_2491_; 
v___x_2491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2491_, 0, v_currNamespace_2488_);
lean_ctor_set(v___x_2491_, 1, v___y_2490_);
return v___x_2491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3___boxed(lean_object* v_currNamespace_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_){
_start:
{
lean_object* v_res_2495_; 
v_res_2495_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3(v_currNamespace_2492_, v___y_2493_, v___y_2494_);
lean_dec_ref(v___y_2493_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5(lean_object* v_env_2496_, lean_object* v_opts_2497_, lean_object* v_currNamespace_2498_, lean_object* v_openDecls_2499_, lean_object* v_n_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = l_Lean_ResolveName_resolveGlobalName(v_env_2496_, v_opts_2497_, v_currNamespace_2498_, v_openDecls_2499_, v_n_2500_);
v___x_2504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
lean_ctor_set(v___x_2504_, 1, v___y_2502_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5___boxed(lean_object* v_env_2505_, lean_object* v_opts_2506_, lean_object* v_currNamespace_2507_, lean_object* v_openDecls_2508_, lean_object* v_n_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5(v_env_2505_, v_opts_2506_, v_currNamespace_2507_, v_openDecls_2508_, v_n_2509_, v___y_2510_, v___y_2511_);
lean_dec_ref(v___y_2510_);
lean_dec_ref(v_opts_2506_);
lean_dec_ref(v_env_2505_);
return v_res_2512_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(lean_object* v_as_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_){
_start:
{
if (!lean_is_scalar(v_as_2513_))
{
lean_object* v_head_2519_; lean_object* v_tail_2520_; lean_object* v_fst_2521_; lean_object* v_snd_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v_scopes_2527_; lean_object* v___x_2528_; lean_object* v_opts_2529_; uint8_t v_hasTrace_2530_; 
v_head_2519_ = lean_ctor_get(v_as_2513_, 0);
lean_inc(v_head_2519_);
v_tail_2520_ = lean_ctor_get(v_as_2513_, 1);
lean_inc(v_tail_2520_);
lean_dec_ref_known(v_as_2513_, 2);
v_fst_2521_ = lean_ctor_get(v_head_2519_, 0);
lean_inc(v_fst_2521_);
v_snd_2522_ = lean_ctor_get(v_head_2519_, 1);
lean_inc(v_snd_2522_);
lean_dec(v_head_2519_);
v___x_2523_ = l_Lean_inheritedTraceOptions;
v___x_2524_ = lean_st_ref_get(v___x_2523_);
v___x_2525_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2526_ = lean_st_ref_get(v___y_2515_);
v_scopes_2527_ = lean_ctor_get(v___x_2526_, 2);
lean_inc(v_scopes_2527_);
lean_dec(v___x_2526_);
v___x_2528_ = l_List_head_x21___redArg(v___x_2525_, v_scopes_2527_);
lean_dec(v_scopes_2527_);
v_opts_2529_ = lean_ctor_get(v___x_2528_, 1);
lean_inc_ref(v_opts_2529_);
lean_dec(v___x_2528_);
v_hasTrace_2530_ = lean_ctor_get_uint8(v_opts_2529_, sizeof(void*)*1);
if (v_hasTrace_2530_ == 0)
{
lean_dec_ref(v_opts_2529_);
lean_dec(v___x_2524_);
lean_dec(v_snd_2522_);
lean_dec(v_fst_2521_);
v_as_2513_ = v_tail_2520_;
goto _start;
}
else
{
lean_object* v___x_2533_; lean_object* v___x_2534_; uint8_t v___x_2535_; 
v___x_2533_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12));
lean_inc(v_fst_2521_);
v___x_2534_ = l_Lean_Name_append(v___x_2533_, v_fst_2521_);
v___x_2535_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2524_, v_opts_2529_, v___x_2534_);
lean_dec(v___x_2534_);
lean_dec_ref(v_opts_2529_);
lean_dec(v___x_2524_);
if (v___x_2535_ == 0)
{
lean_dec(v_snd_2522_);
lean_dec(v_fst_2521_);
v_as_2513_ = v_tail_2520_;
goto _start;
}
else
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
v___x_2538_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2538_, 0, v_snd_2522_);
v___x_2539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2539_, 0, v___x_2538_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(v_fst_2521_, v___x_2539_, v___y_2514_, v___y_2515_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
if (v___y_2541_ == 0)
{
lean_dec(v___y_2540_);
v_as_2513_ = v_tail_2520_;
goto _start;
}
else
{
lean_dec(v_tail_2520_);
struct lean_results_1 _res = {v___y_2540_, v___y_2541_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2517_; uint8_t v_tag_2518_; 
v___x_2517_ = lean_box(0);
v_tag_2518_ = 0;
struct lean_results_1 _res = {v___x_2517_, v_tag_2518_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4___boxed(lean_object* v_as_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
lean_object* v_res_2548_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(v_as_2544_, v___y_2545_, v___y_2546_);
v_res_2548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2548_, 0, _res.v0);
}
lean_dec(v___y_2546_);
lean_dec_ref(v___y_2545_);
return v_res_2548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4(lean_object* v_env_2549_, lean_object* v_currNamespace_2550_, lean_object* v_openDecls_2551_, lean_object* v_n_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2555_ = l_Lean_ResolveName_resolveNamespace(v_env_2549_, v_currNamespace_2550_, v_openDecls_2551_, v_n_2552_);
v___x_2556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
lean_ctor_set(v___x_2556_, 1, v___y_2554_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4___boxed(lean_object* v_env_2557_, lean_object* v_currNamespace_2558_, lean_object* v_openDecls_2559_, lean_object* v_n_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4(v_env_2557_, v_currNamespace_2558_, v_openDecls_2559_, v_n_2560_, v___y_2561_, v___y_2562_);
lean_dec_ref(v___y_2561_);
lean_dec_ref(v_env_2557_);
return v_res_2563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(lean_object* v_x_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_){
_start:
{
lean_object* v___x_2569_; lean_object* v_env_2570_; lean_object* v___f_2571_; lean_object* v___f_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v_scopes_2575_; lean_object* v___x_2576_; lean_object* v_opts_2577_; lean_object* v___y_2578_; uint8_t v___y_2579_; 
v___x_2569_ = lean_st_ref_get(v___y_2567_);
v_env_2570_ = lean_ctor_get(v___x_2569_, 0);
lean_inc_ref_n(v_env_2570_, 3);
lean_dec(v___x_2569_);
v___f_2571_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2571_, 0, v_env_2570_);
v___f_2572_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_2572_, 0, v_env_2570_);
v___x_2573_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2574_ = lean_st_ref_get(v___y_2567_);
v_scopes_2575_ = lean_ctor_get(v___x_2574_, 2);
lean_inc(v_scopes_2575_);
lean_dec(v___x_2574_);
v___x_2576_ = l_List_head_x21___redArg(v___x_2573_, v_scopes_2575_);
lean_dec(v_scopes_2575_);
v_opts_2577_ = lean_ctor_get(v___x_2576_, 1);
lean_inc_ref(v_opts_2577_);
lean_dec(v___x_2576_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_2567_);
v___y_2578_ = _res.v0;
v___y_2579_ = _res.v1;
}
if (v___y_2579_ == 0)
{
lean_object* v_currNamespace_2580_; lean_object* v___f_2581_; lean_object* v___y_2582_; uint8_t v___y_2583_; 
v_currNamespace_2580_ = lean_ctor_get(v___y_2578_, 2);
lean_inc_n(v_currNamespace_2580_, 2);
lean_dec(v___y_2578_);
v___f_2581_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2581_, 0, v_currNamespace_2580_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_2567_);
v___y_2582_ = _res.v0;
v___y_2583_ = _res.v1;
}
if (v___y_2583_ == 0)
{
lean_object* v_openDecls_2584_; lean_object* v___f_2585_; lean_object* v___f_2586_; lean_object* v_methods_2587_; lean_object* v___y_2588_; uint8_t v___y_2589_; 
v_openDecls_2584_ = lean_ctor_get(v___y_2582_, 3);
lean_inc_n(v_openDecls_2584_, 2);
lean_dec(v___y_2582_);
lean_inc(v_currNamespace_2580_);
lean_inc_ref(v_env_2570_);
v___f_2585_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4___boxed), 6, 3);
lean_closure_set(v___f_2585_, 0, v_env_2570_);
lean_closure_set(v___f_2585_, 1, v_currNamespace_2580_);
lean_closure_set(v___f_2585_, 2, v_openDecls_2584_);
v___f_2586_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5___boxed), 7, 4);
lean_closure_set(v___f_2586_, 0, v_env_2570_);
lean_closure_set(v___f_2586_, 1, v_opts_2577_);
lean_closure_set(v___f_2586_, 2, v_currNamespace_2580_);
lean_closure_set(v___f_2586_, 3, v_openDecls_2584_);
v_methods_2587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_2587_, 0, v___f_2572_);
lean_ctor_set(v_methods_2587_, 1, v___f_2581_);
lean_ctor_set(v_methods_2587_, 2, v___f_2571_);
lean_ctor_set(v_methods_2587_, 3, v___f_2585_);
lean_ctor_set(v_methods_2587_, 4, v___f_2586_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2566_);
v___y_2588_ = _res.v0;
v___y_2589_ = _res.v1;
}
if (v___y_2589_ == 0)
{
lean_object* v___y_2590_; uint8_t v___y_2591_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_2566_);
v___y_2590_ = _res.v0;
v___y_2591_ = _res.v1;
}
if (v___y_2591_ == 0)
{
lean_object* v_currRecDepth_2592_; lean_object* v_quotContext_x3f_2593_; lean_object* v_a_2595_; 
v_currRecDepth_2592_ = lean_ctor_get(v___y_2566_, 2);
v_quotContext_x3f_2593_ = lean_ctor_get(v___y_2566_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2593_))
{
lean_object* v_val_2655_; 
v_val_2655_ = lean_ctor_get(v_quotContext_x3f_2593_, 0);
lean_inc(v_val_2655_);
v_a_2595_ = v_val_2655_;
goto v___jp_2594_;
}
else
{
lean_object* v___y_2653_; uint8_t v___y_2654_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_2567_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
v_a_2595_ = v___y_2653_;
goto v___jp_2594_;
}
v___jp_2594_:
{
lean_object* v___x_2596_; lean_object* v_maxRecDepth_2597_; lean_object* v___x_2598_; lean_object* v_nextMacroScope_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2596_ = lean_st_ref_get(v___y_2567_);
v_maxRecDepth_2597_ = lean_ctor_get(v___x_2596_, 5);
lean_inc(v_maxRecDepth_2597_);
lean_dec(v___x_2596_);
v___x_2598_ = lean_st_ref_get(v___y_2567_);
v_nextMacroScope_2599_ = lean_ctor_get(v___x_2598_, 4);
lean_inc(v_nextMacroScope_2599_);
lean_dec(v___x_2598_);
lean_inc(v_currRecDepth_2592_);
v___x_2600_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2600_, 0, v_methods_2587_);
lean_ctor_set(v___x_2600_, 1, v_a_2595_);
lean_ctor_set(v___x_2600_, 2, v___y_2590_);
lean_ctor_set(v___x_2600_, 3, v_currRecDepth_2592_);
lean_ctor_set(v___x_2600_, 4, v_maxRecDepth_2597_);
lean_ctor_set(v___x_2600_, 5, v___y_2588_);
v___x_2601_ = lean_box(0);
v___x_2602_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2602_, 0, v_nextMacroScope_2599_);
lean_ctor_set(v___x_2602_, 1, v___x_2601_);
lean_ctor_set(v___x_2602_, 2, v___x_2601_);
v___x_2603_ = lean_apply_2(v_x_2565_, v___x_2600_, v___x_2602_);
if (lean_ptr_tag(v___x_2603_) == 0)
{
lean_object* v_a_2604_; lean_object* v_a_2605_; lean_object* v_macroScope_2606_; lean_object* v_traceMsgs_2607_; lean_object* v_expandedMacroDecls_2608_; lean_object* v___x_2609_; lean_object* v___y_2610_; uint8_t v___y_2611_; 
v_a_2604_ = lean_ctor_get(v___x_2603_, 1);
lean_inc(v_a_2604_);
v_a_2605_ = lean_ctor_get(v___x_2603_, 0);
lean_inc(v_a_2605_);
lean_dec_ref_known(v___x_2603_, 2);
v_macroScope_2606_ = lean_ctor_get(v_a_2604_, 0);
lean_inc(v_macroScope_2606_);
v_traceMsgs_2607_ = lean_ctor_get(v_a_2604_, 1);
lean_inc(v_traceMsgs_2607_);
v_expandedMacroDecls_2608_ = lean_ctor_get(v_a_2604_, 2);
lean_inc(v_expandedMacroDecls_2608_);
lean_dec(v_a_2604_);
v___x_2609_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(v_expandedMacroDecls_2608_, v___x_2609_, v___y_2566_, v___y_2567_);
v___y_2610_ = _res.v0;
v___y_2611_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_2608_);
if (v___y_2611_ == 0)
{
lean_object* v___x_2612_; lean_object* v_env_2613_; lean_object* v_messages_2614_; lean_object* v_scopes_2615_; lean_object* v_usedQuotCtxts_2616_; lean_object* v_maxRecDepth_2617_; lean_object* v_ngen_2618_; lean_object* v_auxDeclNGen_2619_; lean_object* v_infoState_2620_; lean_object* v_traceState_2621_; lean_object* v_snapshotTasks_2622_; lean_object* v_prevLinterStates_2623_; lean_object* v_codeQualityEntryTasks_2624_; lean_object* v___x_2626_; uint8_t v_isShared_2627_; uint8_t v_isSharedCheck_2637_; 
lean_dec(v___y_2610_);
v___x_2612_ = lean_st_ref_take(v___y_2567_);
v_env_2613_ = lean_ctor_get(v___x_2612_, 0);
v_messages_2614_ = lean_ctor_get(v___x_2612_, 1);
v_scopes_2615_ = lean_ctor_get(v___x_2612_, 2);
v_usedQuotCtxts_2616_ = lean_ctor_get(v___x_2612_, 3);
v_maxRecDepth_2617_ = lean_ctor_get(v___x_2612_, 5);
v_ngen_2618_ = lean_ctor_get(v___x_2612_, 6);
v_auxDeclNGen_2619_ = lean_ctor_get(v___x_2612_, 7);
v_infoState_2620_ = lean_ctor_get(v___x_2612_, 8);
v_traceState_2621_ = lean_ctor_get(v___x_2612_, 9);
v_snapshotTasks_2622_ = lean_ctor_get(v___x_2612_, 10);
v_prevLinterStates_2623_ = lean_ctor_get(v___x_2612_, 11);
v_codeQualityEntryTasks_2624_ = lean_ctor_get(v___x_2612_, 12);
v_isSharedCheck_2637_ = !lean_is_exclusive(v___x_2612_);
if (v_isSharedCheck_2637_ == 0)
{
lean_object* v_unused_2638_; 
v_unused_2638_ = lean_ctor_get(v___x_2612_, 4);
lean_dec(v_unused_2638_);
v___x_2626_ = v___x_2612_;
v_isShared_2627_ = v_isSharedCheck_2637_;
goto v_resetjp_2625_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2624_);
lean_inc(v_prevLinterStates_2623_);
lean_inc(v_snapshotTasks_2622_);
lean_inc(v_traceState_2621_);
lean_inc(v_infoState_2620_);
lean_inc(v_auxDeclNGen_2619_);
lean_inc(v_ngen_2618_);
lean_inc(v_maxRecDepth_2617_);
lean_inc(v_usedQuotCtxts_2616_);
lean_inc(v_scopes_2615_);
lean_inc(v_messages_2614_);
lean_inc(v_env_2613_);
lean_dec(v___x_2612_);
v___x_2626_ = lean_box(0);
v_isShared_2627_ = v_isSharedCheck_2637_;
goto v_resetjp_2625_;
}
v_resetjp_2625_:
{
lean_object* v___x_2629_; 
if (v_isShared_2627_ == 0)
{
lean_ctor_set(v___x_2626_, 4, v_macroScope_2606_);
v___x_2629_ = v___x_2626_;
goto v_reusejp_2628_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v_env_2613_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v_messages_2614_);
lean_ctor_set(v_reuseFailAlloc_2636_, 2, v_scopes_2615_);
lean_ctor_set(v_reuseFailAlloc_2636_, 3, v_usedQuotCtxts_2616_);
lean_ctor_set(v_reuseFailAlloc_2636_, 4, v_macroScope_2606_);
lean_ctor_set(v_reuseFailAlloc_2636_, 5, v_maxRecDepth_2617_);
lean_ctor_set(v_reuseFailAlloc_2636_, 6, v_ngen_2618_);
lean_ctor_set(v_reuseFailAlloc_2636_, 7, v_auxDeclNGen_2619_);
lean_ctor_set(v_reuseFailAlloc_2636_, 8, v_infoState_2620_);
lean_ctor_set(v_reuseFailAlloc_2636_, 9, v_traceState_2621_);
lean_ctor_set(v_reuseFailAlloc_2636_, 10, v_snapshotTasks_2622_);
lean_ctor_set(v_reuseFailAlloc_2636_, 11, v_prevLinterStates_2623_);
lean_ctor_set(v_reuseFailAlloc_2636_, 12, v_codeQualityEntryTasks_2624_);
v___x_2629_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2628_;
}
v_reusejp_2628_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___y_2632_; uint8_t v___y_2633_; 
v___x_2630_ = lean_st_ref_put(v___y_2567_, v___x_2629_);
v___x_2631_ = l_List_reverse___redArg(v_traceMsgs_2607_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(v___x_2631_, v___y_2566_, v___y_2567_);
v___y_2632_ = _res.v0;
v___y_2633_ = _res.v1;
}
if (v___y_2633_ == 0)
{
uint8_t v_tag_2634_; 
lean_dec(v___y_2632_);
v_tag_2634_ = 0;
struct lean_results_1 _res = {v_a_2605_, v_tag_2634_};
return _res;
}
else
{
uint8_t v_tag_2635_; 
lean_dec(v_a_2605_);
v_tag_2635_ = 1;
struct lean_results_1 _res = {v___y_2632_, v_tag_2635_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2639_; 
lean_dec(v_traceMsgs_2607_);
lean_dec(v_macroScope_2606_);
lean_dec(v_a_2605_);
v_tag_2639_ = 1;
struct lean_results_1 _res = {v___y_2610_, v_tag_2639_};
return _res;
}
}
else
{
lean_object* v_a_2640_; 
v_a_2640_ = lean_ctor_get(v___x_2603_, 0);
lean_inc(v_a_2640_);
lean_dec_ref_known(v___x_2603_, 2);
if (!lean_is_scalar(v_a_2640_))
{
lean_object* v_a_2641_; lean_object* v_a_2642_; lean_object* v___x_2643_; uint8_t v___x_2644_; 
v_a_2641_ = lean_ctor_get(v_a_2640_, 0);
lean_inc(v_a_2641_);
v_a_2642_ = lean_ctor_get(v_a_2640_, 1);
lean_inc_ref(v_a_2642_);
lean_dec_ref_known(v_a_2640_, 2);
v___x_2643_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0));
v___x_2644_ = lean_string_dec_eq(v_a_2642_, v___x_2643_);
if (v___x_2644_ == 0)
{
lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___y_2647_; uint8_t v___y_2648_; 
v___x_2645_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2645_, 0, v_a_2642_);
v___x_2646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_a_2641_, v___x_2646_, v___y_2566_, v___y_2567_);
v___y_2647_ = _res.v0;
v___y_2648_ = _res.v1;
}
lean_dec(v_a_2641_);
struct lean_results_1 _res = {v___y_2647_, v___y_2648_};
return _res;
}
else
{
lean_dec_ref(v_a_2642_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(v_a_2641_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
}
}
}
else
{
uint8_t v_tag_2656_; 
lean_dec(v___y_2588_);
lean_dec_ref_known(v_methods_2587_, 5);
lean_dec_ref(v_x_2565_);
v_tag_2656_ = 1;
struct lean_results_1 _res = {v___y_2590_, v_tag_2656_};
return _res;
}
}
else
{
uint8_t v_tag_2657_; 
lean_dec_ref_known(v_methods_2587_, 5);
lean_dec_ref(v_x_2565_);
v_tag_2657_ = 1;
struct lean_results_1 _res = {v___y_2588_, v_tag_2657_};
return _res;
}
}
else
{
uint8_t v_tag_2658_; 
lean_dec_ref(v___f_2581_);
lean_dec(v_currNamespace_2580_);
lean_dec_ref(v_opts_2577_);
lean_dec_ref(v___f_2572_);
lean_dec_ref(v___f_2571_);
lean_dec_ref(v_env_2570_);
lean_dec_ref(v_x_2565_);
v_tag_2658_ = 1;
struct lean_results_1 _res = {v___y_2582_, v_tag_2658_};
return _res;
}
}
else
{
uint8_t v_tag_2659_; 
lean_dec_ref(v_opts_2577_);
lean_dec_ref(v___f_2572_);
lean_dec_ref(v___f_2571_);
lean_dec_ref(v_env_2570_);
lean_dec_ref(v_x_2565_);
v_tag_2659_ = 1;
struct lean_results_1 _res = {v___y_2578_, v_tag_2659_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___boxed(lean_object* v_x_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
lean_object* v_res_2664_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(v_x_2660_, v___y_2661_, v___y_2662_);
v_res_2664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2664_, 0, _res.v0);
}
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
return v_res_2664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabElab(lean_object* v_x_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_){
_start:
{
lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; lean_object* v___y_2726_; lean_object* v___x_2751_; uint8_t v___x_2752_; 
v___x_2708_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_2709_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_2751_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__3));
lean_inc(v_x_2704_);
v___x_2752_ = l_Lean_Syntax_isOfKind(v_x_2704_, v___x_2751_);
if (v___x_2752_ == 0)
{
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_2755_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; uint8_t v___y_2806_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v___y_2818_; lean_object* v___y_2819_; lean_object* v___y_2820_; lean_object* v___y_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; size_t v___y_2827_; lean_object* v___y_2828_; uint8_t v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; size_t v___y_2900_; lean_object* v___y_2901_; uint8_t v___y_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; size_t v___y_2940_; lean_object* v___y_2941_; uint8_t v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v___y_2975_; size_t v___y_2976_; lean_object* v___y_2977_; uint8_t v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; size_t v___y_3011_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v_expectedType_x3f_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v_prio_x3f_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v___y_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v___y_3100_; lean_object* v___y_3101_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v_name_x3f_3105_; lean_object* v___y_3106_; lean_object* v___y_3107_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v_prec_x3f_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v_attrs_x3f_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v_doc_x3f_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___x_3198_; uint8_t v___x_3199_; 
v___x_2755_ = lean_unsigned_to_nat(0u);
v___x_3198_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_2755_);
v___x_3199_ = l_Lean_Syntax_isNone(v___x_3198_);
if (v___x_3199_ == 0)
{
lean_object* v___x_3200_; uint8_t v___x_3201_; 
v___x_3200_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3198_);
v___x_3201_ = l_Lean_Syntax_matchesNull(v___x_3198_, v___x_3200_);
if (v___x_3201_ == 0)
{
lean_dec(v___x_3198_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_doc_x3f_3204_; lean_object* v___x_3205_; uint8_t v___x_3206_; 
v_doc_x3f_3204_ = l_Lean_Syntax_getArg(v___x_3198_, v___x_2755_);
lean_dec(v___x_3198_);
v___x_3205_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__6));
lean_inc(v_doc_x3f_3204_);
v___x_3206_ = l_Lean_Syntax_isOfKind(v_doc_x3f_3204_, v___x_3205_);
if (v___x_3206_ == 0)
{
lean_dec(v_doc_x3f_3204_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3209_; 
v___x_3209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3209_, 0, v_doc_x3f_3204_);
v_doc_x3f_3180_ = v___x_3209_;
v___y_3181_ = v_a_2705_;
v___y_3182_ = v_a_2706_;
goto v___jp_3179_;
}
}
}
else
{
lean_object* v___x_3210_; 
lean_dec(v___x_3198_);
v___x_3210_ = lean_box(0);
v_doc_x3f_3180_ = v___x_3210_;
v___y_3181_ = v_a_2705_;
v___y_3182_ = v_a_2706_;
goto v___jp_3179_;
}
v___jp_2756_:
{
lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; 
lean_inc_ref_n(v___y_2767_, 2);
v___x_2773_ = l_Array_append___redArg(v___y_2767_, v___y_2772_);
lean_dec_ref(v___y_2772_);
lean_inc_n(v___y_2769_, 3);
lean_inc_n(v___y_2766_, 6);
v___x_2774_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2774_, 0, v___y_2766_);
lean_ctor_set(v___x_2774_, 1, v___y_2769_);
lean_ctor_set(v___x_2774_, 2, v___x_2773_);
v___x_2775_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2775_, 0, v___y_2766_);
lean_ctor_set(v___x_2775_, 1, v___y_2769_);
lean_ctor_set(v___x_2775_, 2, v___y_2767_);
lean_inc_ref(v___x_2775_);
lean_inc(v___y_2757_);
v___x_2776_ = l_Lean_Syntax_node1(v___y_2766_, v___y_2757_, v___x_2775_);
lean_inc_ref(v___y_2771_);
v___x_2777_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2777_, 0, v___y_2766_);
lean_ctor_set(v___x_2777_, 1, v___y_2771_);
lean_inc_ref(v___y_2770_);
v___x_2778_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___y_2766_);
lean_ctor_set(v___x_2778_, 1, v___y_2770_);
v___x_2779_ = l_Lean_Syntax_node2(v___y_2766_, v___y_2769_, v___x_2778_, v___y_2758_);
if (lean_obj_tag(v___y_2760_) == 1)
{
lean_object* v_val_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; 
v_val_2780_ = lean_ctor_get(v___y_2760_, 0);
lean_inc(v_val_2780_);
lean_dec_ref_known(v___y_2760_, 1);
v___x_2781_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__0));
lean_inc(v___y_2766_);
v___x_2782_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2782_, 0, v___y_2766_);
lean_ctor_set(v___x_2782_, 1, v___x_2781_);
v___x_2783_ = l_Array_mkArray2___redArg(v___x_2782_, v_val_2780_);
v___y_2711_ = v___x_2774_;
v___y_2712_ = v___y_2759_;
v___y_2713_ = v___x_2775_;
v___y_2714_ = v___y_2761_;
v___y_2715_ = v___y_2762_;
v___y_2716_ = v___y_2763_;
v___y_2717_ = v___y_2764_;
v___y_2718_ = v___y_2766_;
v___y_2719_ = v___y_2765_;
v___y_2720_ = v___x_2776_;
v___y_2721_ = v___y_2767_;
v___y_2722_ = v___x_2779_;
v___y_2723_ = v___y_2768_;
v___y_2724_ = v___y_2769_;
v___y_2725_ = v___x_2777_;
v___y_2726_ = v___x_2783_;
goto v___jp_2710_;
}
else
{
lean_object* v___x_2784_; 
lean_dec(v___y_2760_);
v___x_2784_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2711_ = v___x_2774_;
v___y_2712_ = v___y_2759_;
v___y_2713_ = v___x_2775_;
v___y_2714_ = v___y_2761_;
v___y_2715_ = v___y_2762_;
v___y_2716_ = v___y_2763_;
v___y_2717_ = v___y_2764_;
v___y_2718_ = v___y_2766_;
v___y_2719_ = v___y_2765_;
v___y_2720_ = v___x_2776_;
v___y_2721_ = v___y_2767_;
v___y_2722_ = v___x_2779_;
v___y_2723_ = v___y_2768_;
v___y_2724_ = v___y_2769_;
v___y_2725_ = v___x_2777_;
v___y_2726_ = v___x_2784_;
goto v___jp_2710_;
}
}
v___jp_2785_:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2800_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0));
v___x_2801_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__0));
if (lean_obj_tag(v___y_2789_) == 1)
{
lean_object* v_val_2802_; lean_object* v___x_2803_; 
v_val_2802_ = lean_ctor_get(v___y_2789_, 0);
lean_inc(v_val_2802_);
lean_dec_ref_known(v___y_2789_, 1);
v___x_2803_ = l_Array_mkArray1___redArg(v_val_2802_);
v___y_2757_ = v___y_2786_;
v___y_2758_ = v___y_2787_;
v___y_2759_ = v___y_2788_;
v___y_2760_ = v___y_2790_;
v___y_2761_ = v___x_2801_;
v___y_2762_ = v___y_2791_;
v___y_2763_ = v___y_2792_;
v___y_2764_ = v___y_2793_;
v___y_2765_ = v___y_2794_;
v___y_2766_ = v___y_2795_;
v___y_2767_ = v___y_2796_;
v___y_2768_ = v___y_2797_;
v___y_2769_ = v___y_2798_;
v___y_2770_ = v___y_2799_;
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2803_;
goto v___jp_2756_;
}
else
{
lean_object* v___x_2804_; 
lean_dec(v___y_2789_);
v___x_2804_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2757_ = v___y_2786_;
v___y_2758_ = v___y_2787_;
v___y_2759_ = v___y_2788_;
v___y_2760_ = v___y_2790_;
v___y_2761_ = v___x_2801_;
v___y_2762_ = v___y_2791_;
v___y_2763_ = v___y_2792_;
v___y_2764_ = v___y_2793_;
v___y_2765_ = v___y_2794_;
v___y_2766_ = v___y_2795_;
v___y_2767_ = v___y_2796_;
v___y_2768_ = v___y_2797_;
v___y_2769_ = v___y_2798_;
v___y_2770_ = v___y_2799_;
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2804_;
goto v___jp_2756_;
}
}
v___jp_2805_:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; size_t v_sz_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___y_2864_; uint8_t v___y_2865_; 
lean_inc_ref_n(v___y_2823_, 2);
v___x_2829_ = l_Array_append___redArg(v___y_2823_, v___y_2828_);
lean_dec_ref(v___y_2828_);
lean_inc_n(v___y_2826_, 3);
lean_inc_n(v___y_2821_, 9);
v___x_2830_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2830_, 0, v___y_2821_);
lean_ctor_set(v___x_2830_, 1, v___y_2826_);
lean_ctor_set(v___x_2830_, 2, v___x_2829_);
v___x_2831_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__5));
v___x_2832_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__1));
v___x_2833_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2833_, 0, v___y_2821_);
lean_ctor_set(v___x_2833_, 1, v___x_2832_);
v___x_2834_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__6));
v___x_2835_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2835_, 0, v___y_2821_);
lean_ctor_set(v___x_2835_, 1, v___x_2834_);
v___x_2836_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_2837_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2837_, 0, v___y_2821_);
lean_ctor_set(v___x_2837_, 1, v___x_2836_);
v___x_2838_ = l_Nat_reprFast(v___y_2812_);
lean_dec(v___y_2812_);
v___x_2839_ = lean_box(2);
v___x_2840_ = l_Lean_Syntax_mkNumLit(v___x_2838_, v___x_2839_);
v___x_2841_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__3));
v___x_2842_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2842_, 0, v___y_2821_);
lean_ctor_set(v___x_2842_, 1, v___x_2841_);
v___x_2843_ = l_Lean_Syntax_node5(v___y_2821_, v___x_2831_, v___x_2833_, v___x_2835_, v___x_2837_, v___x_2840_, v___x_2842_);
v___x_2844_ = l_Lean_Syntax_node1(v___y_2821_, v___y_2826_, v___x_2843_);
v_sz_2845_ = lean_array_size(v___y_2813_);
v___x_2846_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(v_sz_2845_, v___y_2827_, v___y_2813_);
v___x_2847_ = l_Array_append___redArg(v___y_2823_, v___x_2846_);
lean_dec_ref(v___x_2846_);
v___x_2848_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2848_, 0, v___y_2821_);
lean_ctor_set(v___x_2848_, 1, v___y_2826_);
lean_ctor_set(v___x_2848_, 2, v___x_2847_);
v___x_2849_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_2850_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2850_, 0, v___y_2821_);
lean_ctor_set(v___x_2850_, 1, v___x_2849_);
v___x_2851_ = lean_unsigned_to_nat(10u);
v___x_2852_ = lean_mk_empty_array_with_capacity(v___x_2851_);
v___x_2853_ = lean_array_push(v___x_2852_, v___y_2819_);
v___x_2854_ = lean_array_push(v___x_2853_, v___y_2808_);
v___x_2855_ = lean_array_push(v___x_2854_, v___y_2807_);
v___x_2856_ = lean_array_push(v___x_2855_, v___y_2810_);
v___x_2857_ = lean_array_push(v___x_2856_, v___y_2816_);
v___x_2858_ = lean_array_push(v___x_2857_, v___x_2830_);
v___x_2859_ = lean_array_push(v___x_2858_, v___x_2844_);
v___x_2860_ = lean_array_push(v___x_2859_, v___x_2848_);
v___x_2861_ = lean_array_push(v___x_2860_, v___x_2850_);
lean_inc(v___y_2814_);
v___x_2862_ = lean_array_push(v___x_2861_, v___y_2814_);
lean_inc(v___y_2809_);
v___x_2863_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2863_, 0, v___y_2821_);
lean_ctor_set(v___x_2863_, 1, v___y_2809_);
lean_ctor_set(v___x_2863_, 2, v___x_2862_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabSyntax(v___x_2863_, v___y_2825_, v___y_2820_);
v___y_2864_ = _res.v0;
v___y_2865_ = _res.v1;
}
if (v___y_2865_ == 0)
{
lean_object* v___x_2866_; lean_object* v___y_2867_; uint8_t v___y_2868_; 
v___x_2866_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2839_);
lean_ctor_set(v___x_2866_, 1, v___y_2864_);
lean_ctor_set(v___x_2866_, 2, v___y_2824_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2825_);
v___y_2867_ = _res.v0;
v___y_2868_ = _res.v1;
}
if (v___y_2868_ == 0)
{
lean_object* v___x_2869_; lean_object* v___y_2870_; uint8_t v___y_2871_; 
v___x_2869_ = l_Lean_SourceInfo_fromRef(v___y_2867_, v___y_2806_);
lean_dec(v___y_2867_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_2825_);
v___y_2870_ = _res.v0;
v___y_2871_ = _res.v1;
}
if (v___y_2871_ == 0)
{
lean_object* v_quotContext_x3f_2872_; 
lean_dec(v___y_2870_);
v_quotContext_x3f_2872_ = lean_ctor_get(v___y_2825_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2872_))
{
v___y_2786_ = v___y_2811_;
v___y_2787_ = v___y_2814_;
v___y_2788_ = v___y_2815_;
v___y_2789_ = v___y_2817_;
v___y_2790_ = v___y_2818_;
v___y_2791_ = v___y_2820_;
v___y_2792_ = v___x_2866_;
v___y_2793_ = v___x_2841_;
v___y_2794_ = v___y_2822_;
v___y_2795_ = v___x_2869_;
v___y_2796_ = v___y_2823_;
v___y_2797_ = v___y_2825_;
v___y_2798_ = v___y_2826_;
v___y_2799_ = v___x_2849_;
goto v___jp_2785_;
}
else
{
lean_object* v___y_2873_; uint8_t v___y_2874_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_2820_);
v___y_2873_ = _res.v0;
v___y_2874_ = _res.v1;
}
lean_dec(v___y_2873_);
v___y_2786_ = v___y_2811_;
v___y_2787_ = v___y_2814_;
v___y_2788_ = v___y_2815_;
v___y_2789_ = v___y_2817_;
v___y_2790_ = v___y_2818_;
v___y_2791_ = v___y_2820_;
v___y_2792_ = v___x_2866_;
v___y_2793_ = v___x_2841_;
v___y_2794_ = v___y_2822_;
v___y_2795_ = v___x_2869_;
v___y_2796_ = v___y_2823_;
v___y_2797_ = v___y_2825_;
v___y_2798_ = v___y_2826_;
v___y_2799_ = v___x_2849_;
goto v___jp_2785_;
}
}
else
{
uint8_t v_tag_2875_; 
lean_dec(v___x_2869_);
lean_dec_ref_known(v___x_2866_, 3);
lean_dec(v___y_2822_);
lean_dec(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec(v___y_2814_);
v_tag_2875_ = 1;
struct lean_results_1 _res = {v___y_2870_, v_tag_2875_};
return _res;
}
}
else
{
uint8_t v_tag_2876_; 
lean_dec_ref_known(v___x_2866_, 3);
lean_dec(v___y_2822_);
lean_dec(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec(v___y_2814_);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v___y_2867_, v_tag_2876_};
return _res;
}
}
else
{
uint8_t v_tag_2877_; 
lean_dec_ref(v___y_2824_);
lean_dec(v___y_2822_);
lean_dec(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec(v___y_2814_);
v_tag_2877_ = 1;
struct lean_results_1 _res = {v___y_2864_, v_tag_2877_};
return _res;
}
}
v___jp_2878_:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; 
lean_inc_ref(v___y_2896_);
v___x_2902_ = l_Array_append___redArg(v___y_2896_, v___y_2901_);
lean_dec_ref(v___y_2901_);
lean_inc(v___y_2899_);
lean_inc(v___y_2893_);
v___x_2903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2903_, 0, v___y_2893_);
lean_ctor_set(v___x_2903_, 1, v___y_2899_);
lean_ctor_set(v___x_2903_, 2, v___x_2902_);
if (lean_obj_tag(v___y_2894_) == 1)
{
lean_object* v_val_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
v_val_2904_ = lean_ctor_get(v___y_2894_, 0);
lean_inc(v_val_2904_);
lean_dec_ref_known(v___y_2894_, 1);
v___x_2905_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__8));
v___x_2906_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__1));
lean_inc_n(v___y_2893_, 5);
v___x_2907_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2907_, 0, v___y_2893_);
lean_ctor_set(v___x_2907_, 1, v___x_2906_);
v___x_2908_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__9));
v___x_2909_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2909_, 0, v___y_2893_);
lean_ctor_set(v___x_2909_, 1, v___x_2908_);
v___x_2910_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_2911_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2911_, 0, v___y_2893_);
lean_ctor_set(v___x_2911_, 1, v___x_2910_);
v___x_2912_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__3));
v___x_2913_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2913_, 0, v___y_2893_);
lean_ctor_set(v___x_2913_, 1, v___x_2912_);
v___x_2914_ = l_Lean_Syntax_node5(v___y_2893_, v___x_2905_, v___x_2907_, v___x_2909_, v___x_2911_, v_val_2904_, v___x_2913_);
v___x_2915_ = l_Array_mkArray1___redArg(v___x_2914_);
v___y_2806_ = v___y_2879_;
v___y_2807_ = v___y_2880_;
v___y_2808_ = v___y_2881_;
v___y_2809_ = v___y_2882_;
v___y_2810_ = v___y_2883_;
v___y_2811_ = v___y_2884_;
v___y_2812_ = v___y_2885_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___x_2903_;
v___y_2817_ = v___y_2889_;
v___y_2818_ = v___y_2890_;
v___y_2819_ = v___y_2891_;
v___y_2820_ = v___y_2892_;
v___y_2821_ = v___y_2893_;
v___y_2822_ = v___y_2895_;
v___y_2823_ = v___y_2896_;
v___y_2824_ = v___y_2898_;
v___y_2825_ = v___y_2897_;
v___y_2826_ = v___y_2899_;
v___y_2827_ = v___y_2900_;
v___y_2828_ = v___x_2915_;
goto v___jp_2805_;
}
else
{
lean_object* v___x_2916_; 
lean_dec(v___y_2894_);
v___x_2916_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2806_ = v___y_2879_;
v___y_2807_ = v___y_2880_;
v___y_2808_ = v___y_2881_;
v___y_2809_ = v___y_2882_;
v___y_2810_ = v___y_2883_;
v___y_2811_ = v___y_2884_;
v___y_2812_ = v___y_2885_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___x_2903_;
v___y_2817_ = v___y_2889_;
v___y_2818_ = v___y_2890_;
v___y_2819_ = v___y_2891_;
v___y_2820_ = v___y_2892_;
v___y_2821_ = v___y_2893_;
v___y_2822_ = v___y_2895_;
v___y_2823_ = v___y_2896_;
v___y_2824_ = v___y_2898_;
v___y_2825_ = v___y_2897_;
v___y_2826_ = v___y_2899_;
v___y_2827_ = v___y_2900_;
v___y_2828_ = v___x_2916_;
goto v___jp_2805_;
}
}
v___jp_2917_:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; 
lean_inc_ref(v___y_2935_);
v___x_2942_ = l_Array_append___redArg(v___y_2935_, v___y_2941_);
lean_dec_ref(v___y_2941_);
lean_inc(v___y_2938_);
lean_inc(v___y_2932_);
v___x_2943_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2943_, 0, v___y_2932_);
lean_ctor_set(v___x_2943_, 1, v___y_2938_);
lean_ctor_set(v___x_2943_, 2, v___x_2942_);
v___x_2944_ = l_Lean_SourceInfo_fromRef(v___y_2921_, v___x_2752_);
lean_dec(v___y_2921_);
lean_inc_ref(v___y_2939_);
v___x_2945_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2944_);
lean_ctor_set(v___x_2945_, 1, v___y_2939_);
if (lean_obj_tag(v___y_2925_) == 1)
{
lean_object* v_val_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
v_val_2946_ = lean_ctor_get(v___y_2925_, 0);
lean_inc(v_val_2946_);
lean_dec_ref_known(v___y_2925_, 1);
v___x_2947_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__11));
v___x_2948_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
lean_inc_n(v___y_2932_, 2);
v___x_2949_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___y_2932_);
lean_ctor_set(v___x_2949_, 1, v___x_2948_);
v___x_2950_ = l_Lean_Syntax_node2(v___y_2932_, v___x_2947_, v___x_2949_, v_val_2946_);
v___x_2951_ = l_Array_mkArray1___redArg(v___x_2950_);
v___y_2879_ = v___y_2918_;
v___y_2880_ = v___y_2919_;
v___y_2881_ = v___x_2943_;
v___y_2882_ = v___y_2920_;
v___y_2883_ = v___x_2945_;
v___y_2884_ = v___y_2922_;
v___y_2885_ = v___y_2923_;
v___y_2886_ = v___y_2924_;
v___y_2887_ = v___y_2926_;
v___y_2888_ = v___y_2927_;
v___y_2889_ = v___y_2928_;
v___y_2890_ = v___y_2929_;
v___y_2891_ = v___y_2930_;
v___y_2892_ = v___y_2931_;
v___y_2893_ = v___y_2932_;
v___y_2894_ = v___y_2934_;
v___y_2895_ = v___y_2933_;
v___y_2896_ = v___y_2935_;
v___y_2897_ = v___y_2937_;
v___y_2898_ = v___y_2936_;
v___y_2899_ = v___y_2938_;
v___y_2900_ = v___y_2940_;
v___y_2901_ = v___x_2951_;
goto v___jp_2878_;
}
else
{
lean_object* v___x_2952_; 
lean_dec(v___y_2925_);
v___x_2952_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2879_ = v___y_2918_;
v___y_2880_ = v___y_2919_;
v___y_2881_ = v___x_2943_;
v___y_2882_ = v___y_2920_;
v___y_2883_ = v___x_2945_;
v___y_2884_ = v___y_2922_;
v___y_2885_ = v___y_2923_;
v___y_2886_ = v___y_2924_;
v___y_2887_ = v___y_2926_;
v___y_2888_ = v___y_2927_;
v___y_2889_ = v___y_2928_;
v___y_2890_ = v___y_2929_;
v___y_2891_ = v___y_2930_;
v___y_2892_ = v___y_2931_;
v___y_2893_ = v___y_2932_;
v___y_2894_ = v___y_2934_;
v___y_2895_ = v___y_2933_;
v___y_2896_ = v___y_2935_;
v___y_2897_ = v___y_2937_;
v___y_2898_ = v___y_2936_;
v___y_2899_ = v___y_2938_;
v___y_2900_ = v___y_2940_;
v___y_2901_ = v___x_2952_;
goto v___jp_2878_;
}
}
v___jp_2953_:
{
lean_object* v___x_2978_; lean_object* v___x_2979_; 
lean_inc_ref(v___y_2971_);
v___x_2978_ = l_Array_append___redArg(v___y_2971_, v___y_2977_);
lean_dec_ref(v___y_2977_);
lean_inc(v___y_2974_);
lean_inc(v___y_2968_);
v___x_2979_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2979_, 0, v___y_2968_);
lean_ctor_set(v___x_2979_, 1, v___y_2974_);
lean_ctor_set(v___x_2979_, 2, v___x_2978_);
if (lean_obj_tag(v___y_2967_) == 1)
{
lean_object* v_val_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; 
v_val_2980_ = lean_ctor_get(v___y_2967_, 0);
lean_inc(v_val_2980_);
lean_dec_ref_known(v___y_2967_, 1);
v___x_2981_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref(v___y_2963_);
v___x_2982_ = l_Lean_Name_mkStr4(v___x_2708_, v___x_2709_, v___y_2963_, v___x_2981_);
v___x_2983_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
lean_inc_n(v___y_2968_, 4);
v___x_2984_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2984_, 0, v___y_2968_);
lean_ctor_set(v___x_2984_, 1, v___x_2983_);
lean_inc_ref(v___y_2971_);
v___x_2985_ = l_Array_append___redArg(v___y_2971_, v_val_2980_);
lean_dec(v_val_2980_);
lean_inc(v___y_2974_);
v___x_2986_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2986_, 0, v___y_2968_);
lean_ctor_set(v___x_2986_, 1, v___y_2974_);
lean_ctor_set(v___x_2986_, 2, v___x_2985_);
v___x_2987_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_2988_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2988_, 0, v___y_2968_);
lean_ctor_set(v___x_2988_, 1, v___x_2987_);
v___x_2989_ = l_Lean_Syntax_node3(v___y_2968_, v___x_2982_, v___x_2984_, v___x_2986_, v___x_2988_);
v___x_2990_ = l_Array_mkArray1___redArg(v___x_2989_);
v___y_2918_ = v___y_2954_;
v___y_2919_ = v___y_2955_;
v___y_2920_ = v___y_2956_;
v___y_2921_ = v___y_2957_;
v___y_2922_ = v___y_2958_;
v___y_2923_ = v___y_2959_;
v___y_2924_ = v___y_2960_;
v___y_2925_ = v___y_2961_;
v___y_2926_ = v___y_2962_;
v___y_2927_ = v___y_2963_;
v___y_2928_ = v___y_2964_;
v___y_2929_ = v___y_2965_;
v___y_2930_ = v___x_2979_;
v___y_2931_ = v___y_2966_;
v___y_2932_ = v___y_2968_;
v___y_2933_ = v___y_2970_;
v___y_2934_ = v___y_2969_;
v___y_2935_ = v___y_2971_;
v___y_2936_ = v___y_2973_;
v___y_2937_ = v___y_2972_;
v___y_2938_ = v___y_2974_;
v___y_2939_ = v___y_2975_;
v___y_2940_ = v___y_2976_;
v___y_2941_ = v___x_2990_;
goto v___jp_2917_;
}
else
{
lean_object* v___x_2991_; 
lean_dec(v___y_2967_);
v___x_2991_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2918_ = v___y_2954_;
v___y_2919_ = v___y_2955_;
v___y_2920_ = v___y_2956_;
v___y_2921_ = v___y_2957_;
v___y_2922_ = v___y_2958_;
v___y_2923_ = v___y_2959_;
v___y_2924_ = v___y_2960_;
v___y_2925_ = v___y_2961_;
v___y_2926_ = v___y_2962_;
v___y_2927_ = v___y_2963_;
v___y_2928_ = v___y_2964_;
v___y_2929_ = v___y_2965_;
v___y_2930_ = v___x_2979_;
v___y_2931_ = v___y_2966_;
v___y_2932_ = v___y_2968_;
v___y_2933_ = v___y_2970_;
v___y_2934_ = v___y_2969_;
v___y_2935_ = v___y_2971_;
v___y_2936_ = v___y_2973_;
v___y_2937_ = v___y_2972_;
v___y_2938_ = v___y_2974_;
v___y_2939_ = v___y_2975_;
v___y_2940_ = v___y_2976_;
v___y_2941_ = v___x_2991_;
goto v___jp_2917_;
}
}
v___jp_2992_:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; 
v___x_3012_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__12));
v___x_3013_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__13));
v___x_3014_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_3015_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v___y_3002_) == 1)
{
lean_object* v_val_3016_; lean_object* v___x_3017_; 
v_val_3016_ = lean_ctor_get(v___y_3002_, 0);
lean_inc(v_val_3016_);
v___x_3017_ = l_Array_mkArray1___redArg(v_val_3016_);
v___y_2954_ = v___y_2993_;
v___y_2955_ = v___y_2994_;
v___y_2956_ = v___x_3013_;
v___y_2957_ = v___y_2995_;
v___y_2958_ = v___y_2996_;
v___y_2959_ = v___y_2997_;
v___y_2960_ = v___y_2998_;
v___y_2961_ = v___y_2999_;
v___y_2962_ = v___y_3000_;
v___y_2963_ = v___y_3001_;
v___y_2964_ = v___y_3002_;
v___y_2965_ = v___y_3003_;
v___y_2966_ = v___y_3004_;
v___y_2967_ = v___y_3006_;
v___y_2968_ = v___y_3005_;
v___y_2969_ = v___y_3008_;
v___y_2970_ = v___y_3007_;
v___y_2971_ = v___x_3015_;
v___y_2972_ = v___y_3010_;
v___y_2973_ = v___y_3009_;
v___y_2974_ = v___x_3014_;
v___y_2975_ = v___x_3012_;
v___y_2976_ = v___y_3011_;
v___y_2977_ = v___x_3017_;
goto v___jp_2953_;
}
else
{
lean_object* v___x_3018_; 
v___x_3018_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2954_ = v___y_2993_;
v___y_2955_ = v___y_2994_;
v___y_2956_ = v___x_3013_;
v___y_2957_ = v___y_2995_;
v___y_2958_ = v___y_2996_;
v___y_2959_ = v___y_2997_;
v___y_2960_ = v___y_2998_;
v___y_2961_ = v___y_2999_;
v___y_2962_ = v___y_3000_;
v___y_2963_ = v___y_3001_;
v___y_2964_ = v___y_3002_;
v___y_2965_ = v___y_3003_;
v___y_2966_ = v___y_3004_;
v___y_2967_ = v___y_3006_;
v___y_2968_ = v___y_3005_;
v___y_2969_ = v___y_3008_;
v___y_2970_ = v___y_3007_;
v___y_2971_ = v___x_3015_;
v___y_2972_ = v___y_3010_;
v___y_2973_ = v___y_3009_;
v___y_2974_ = v___x_3014_;
v___y_2975_ = v___x_3012_;
v___y_2976_ = v___y_3011_;
v___y_2977_ = v___x_3018_;
goto v___jp_2953_;
}
}
v___jp_3019_:
{
lean_object* v___x_3036_; lean_object* v_args_3037_; lean_object* v___x_3038_; lean_object* v___y_3039_; uint8_t v___y_3040_; 
v___x_3036_ = l_Lean_Syntax_getArg(v___y_3030_, v___y_3021_);
lean_dec(v___y_3030_);
v_args_3037_ = l_Lean_Syntax_getArgs(v___y_3028_);
lean_dec(v___y_3028_);
v___x_3038_ = lean_alloc_closure((void*)(l_Lean_evalOptPrio___boxed), 3, 1);
lean_closure_set(v___x_3038_, 0, v___y_3032_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(v___x_3038_, v___y_3034_, v___y_3035_);
v___y_3039_ = _res.v0;
v___y_3040_ = _res.v1;
}
if (v___y_3040_ == 0)
{
size_t v_sz_3041_; size_t v___x_3042_; lean_object* v___y_3043_; uint8_t v___y_3044_; 
v_sz_3041_ = lean_array_size(v_args_3037_);
v___x_3042_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(v_sz_3041_, v___x_3042_, v_args_3037_, v___y_3034_, v___y_3035_);
v___y_3043_ = _res.v0;
v___y_3044_ = _res.v1;
}
if (v___y_3044_ == 0)
{
lean_object* v___x_3045_; lean_object* v_fst_3046_; lean_object* v_snd_3047_; lean_object* v___y_3048_; uint8_t v___y_3049_; 
v___x_3045_ = l_Array_unzip___redArg(v___y_3043_);
lean_dec(v___y_3043_);
v_fst_3046_ = lean_ctor_get(v___x_3045_, 0);
lean_inc(v_fst_3046_);
v_snd_3047_ = lean_ctor_get(v___x_3045_, 1);
lean_inc(v_snd_3047_);
lean_dec_ref(v___x_3045_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_3034_);
v___y_3048_ = _res.v0;
v___y_3049_ = _res.v1;
}
if (v___y_3049_ == 0)
{
uint8_t v___x_3050_; lean_object* v___x_3051_; lean_object* v___y_3052_; uint8_t v___y_3053_; 
v___x_3050_ = 0;
v___x_3051_ = l_Lean_SourceInfo_fromRef(v___y_3048_, v___x_3050_);
lean_dec(v___y_3048_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_3034_);
v___y_3052_ = _res.v0;
v___y_3053_ = _res.v1;
}
if (v___y_3053_ == 0)
{
lean_object* v_quotContext_x3f_3054_; 
lean_dec(v___y_3052_);
v_quotContext_x3f_3054_ = lean_ctor_get(v___y_3034_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3054_))
{
v___y_2993_ = v___x_3050_;
v___y_2994_ = v___y_3020_;
v___y_2995_ = v___y_3022_;
v___y_2996_ = v___y_3023_;
v___y_2997_ = v___y_3039_;
v___y_2998_ = v_fst_3046_;
v___y_2999_ = v___y_3024_;
v___y_3000_ = v___y_3025_;
v___y_3001_ = v___y_3026_;
v___y_3002_ = v___y_3027_;
v___y_3003_ = v_expectedType_x3f_3033_;
v___y_3004_ = v___y_3035_;
v___y_3005_ = v___x_3051_;
v___y_3006_ = v___y_3029_;
v___y_3007_ = v___x_3036_;
v___y_3008_ = v___y_3031_;
v___y_3009_ = v_snd_3047_;
v___y_3010_ = v___y_3034_;
v___y_3011_ = v___x_3042_;
goto v___jp_2992_;
}
else
{
lean_object* v___y_3055_; uint8_t v___y_3056_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_3035_);
v___y_3055_ = _res.v0;
v___y_3056_ = _res.v1;
}
lean_dec(v___y_3055_);
v___y_2993_ = v___x_3050_;
v___y_2994_ = v___y_3020_;
v___y_2995_ = v___y_3022_;
v___y_2996_ = v___y_3023_;
v___y_2997_ = v___y_3039_;
v___y_2998_ = v_fst_3046_;
v___y_2999_ = v___y_3024_;
v___y_3000_ = v___y_3025_;
v___y_3001_ = v___y_3026_;
v___y_3002_ = v___y_3027_;
v___y_3003_ = v_expectedType_x3f_3033_;
v___y_3004_ = v___y_3035_;
v___y_3005_ = v___x_3051_;
v___y_3006_ = v___y_3029_;
v___y_3007_ = v___x_3036_;
v___y_3008_ = v___y_3031_;
v___y_3009_ = v_snd_3047_;
v___y_3010_ = v___y_3034_;
v___y_3011_ = v___x_3042_;
goto v___jp_2992_;
}
}
else
{
uint8_t v_tag_3057_; 
lean_dec(v___x_3051_);
lean_dec(v_snd_3047_);
lean_dec(v_fst_3046_);
lean_dec(v___y_3039_);
lean_dec(v___x_3036_);
lean_dec(v_expectedType_x3f_3033_);
lean_dec(v___y_3031_);
lean_dec(v___y_3029_);
lean_dec(v___y_3027_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec(v___y_3022_);
lean_dec(v___y_3020_);
v_tag_3057_ = 1;
struct lean_results_1 _res = {v___y_3052_, v_tag_3057_};
return _res;
}
}
else
{
uint8_t v_tag_3058_; 
lean_dec(v_snd_3047_);
lean_dec(v_fst_3046_);
lean_dec(v___y_3039_);
lean_dec(v___x_3036_);
lean_dec(v_expectedType_x3f_3033_);
lean_dec(v___y_3031_);
lean_dec(v___y_3029_);
lean_dec(v___y_3027_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec(v___y_3022_);
lean_dec(v___y_3020_);
v_tag_3058_ = 1;
struct lean_results_1 _res = {v___y_3048_, v_tag_3058_};
return _res;
}
}
else
{
uint8_t v_tag_3059_; 
lean_dec(v___y_3039_);
lean_dec(v___x_3036_);
lean_dec(v_expectedType_x3f_3033_);
lean_dec(v___y_3031_);
lean_dec(v___y_3029_);
lean_dec(v___y_3027_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec(v___y_3022_);
lean_dec(v___y_3020_);
v_tag_3059_ = 1;
struct lean_results_1 _res = {v___y_3043_, v_tag_3059_};
return _res;
}
}
else
{
uint8_t v_tag_3060_; 
lean_dec_ref(v_args_3037_);
lean_dec(v___x_3036_);
lean_dec(v_expectedType_x3f_3033_);
lean_dec(v___y_3031_);
lean_dec(v___y_3029_);
lean_dec(v___y_3027_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec(v___y_3022_);
lean_dec(v___y_3020_);
v_tag_3060_ = 1;
struct lean_results_1 _res = {v___y_3039_, v_tag_3060_};
return _res;
}
}
v___jp_3061_:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; uint8_t v___x_3079_; 
v___x_3076_ = lean_unsigned_to_nat(8u);
v___x_3077_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3076_);
v___x_3078_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__15));
lean_inc(v___x_3077_);
v___x_3079_ = l_Lean_Syntax_isOfKind(v___x_3077_, v___x_3078_);
if (v___x_3079_ == 0)
{
lean_dec(v___x_3077_);
lean_dec(v_prio_x3f_3073_);
lean_dec(v___y_3072_);
lean_dec(v___y_3070_);
lean_dec(v___y_3069_);
lean_dec(v___y_3065_);
lean_dec(v___y_3064_);
lean_dec(v___y_3062_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; uint8_t v___x_3086_; 
v___x_3082_ = lean_unsigned_to_nat(7u);
v___x_3083_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3082_);
lean_dec(v_x_2704_);
v___x_3084_ = l_Lean_Syntax_getArg(v___x_3077_, v___y_3063_);
v___x_3085_ = l_Lean_Syntax_getArg(v___x_3077_, v___y_3068_);
v___x_3086_ = l_Lean_Syntax_isNone(v___x_3085_);
if (v___x_3086_ == 0)
{
uint8_t v___x_3087_; 
lean_inc(v___x_3085_);
v___x_3087_ = l_Lean_Syntax_matchesNull(v___x_3085_, v___y_3068_);
if (v___x_3087_ == 0)
{
lean_dec(v___x_3085_);
lean_dec(v___x_3084_);
lean_dec(v___x_3083_);
lean_dec(v___x_3077_);
lean_dec(v_prio_x3f_3073_);
lean_dec(v___y_3072_);
lean_dec(v___y_3070_);
lean_dec(v___y_3069_);
lean_dec(v___y_3065_);
lean_dec(v___y_3064_);
lean_dec(v___y_3062_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_expectedType_x3f_3090_; lean_object* v___x_3091_; 
v_expectedType_x3f_3090_ = l_Lean_Syntax_getArg(v___x_3085_, v___y_3063_);
lean_dec(v___x_3085_);
v___x_3091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3091_, 0, v_expectedType_x3f_3090_);
v___y_3020_ = v___y_3062_;
v___y_3021_ = v___y_3066_;
v___y_3022_ = v___y_3065_;
v___y_3023_ = v___y_3067_;
v___y_3024_ = v___y_3070_;
v___y_3025_ = v___x_3084_;
v___y_3026_ = v___y_3071_;
v___y_3027_ = v___y_3072_;
v___y_3028_ = v___x_3083_;
v___y_3029_ = v___y_3064_;
v___y_3030_ = v___x_3077_;
v___y_3031_ = v___y_3069_;
v___y_3032_ = v_prio_x3f_3073_;
v_expectedType_x3f_3033_ = v___x_3091_;
v___y_3034_ = v___y_3074_;
v___y_3035_ = v___y_3075_;
goto v___jp_3019_;
}
}
else
{
lean_object* v___x_3092_; 
lean_dec(v___x_3085_);
v___x_3092_ = lean_box(0);
v___y_3020_ = v___y_3062_;
v___y_3021_ = v___y_3066_;
v___y_3022_ = v___y_3065_;
v___y_3023_ = v___y_3067_;
v___y_3024_ = v___y_3070_;
v___y_3025_ = v___x_3084_;
v___y_3026_ = v___y_3071_;
v___y_3027_ = v___y_3072_;
v___y_3028_ = v___x_3083_;
v___y_3029_ = v___y_3064_;
v___y_3030_ = v___x_3077_;
v___y_3031_ = v___y_3069_;
v___y_3032_ = v_prio_x3f_3073_;
v_expectedType_x3f_3033_ = v___x_3092_;
v___y_3034_ = v___y_3074_;
v___y_3035_ = v___y_3075_;
goto v___jp_3019_;
}
}
}
v___jp_3093_:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; uint8_t v___x_3110_; 
v___x_3108_ = lean_unsigned_to_nat(6u);
v___x_3109_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3108_);
v___x_3110_ = l_Lean_Syntax_isNone(v___x_3109_);
if (v___x_3110_ == 0)
{
uint8_t v___x_3111_; 
lean_inc(v___x_3109_);
v___x_3111_ = l_Lean_Syntax_matchesNull(v___x_3109_, v___y_3094_);
if (v___x_3111_ == 0)
{
lean_dec(v___x_3109_);
lean_dec(v_name_x3f_3105_);
lean_dec(v___y_3104_);
lean_dec(v___y_3102_);
lean_dec(v___y_3099_);
lean_dec(v___y_3098_);
lean_dec(v___y_3095_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3114_; lean_object* v___x_3115_; uint8_t v___x_3116_; 
v___x_3114_ = l_Lean_Syntax_getArg(v___x_3109_, v___x_2755_);
lean_dec(v___x_3109_);
v___x_3115_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__5));
lean_inc(v___x_3114_);
v___x_3116_ = l_Lean_Syntax_isOfKind(v___x_3114_, v___x_3115_);
if (v___x_3116_ == 0)
{
lean_dec(v___x_3114_);
lean_dec(v_name_x3f_3105_);
lean_dec(v___y_3104_);
lean_dec(v___y_3102_);
lean_dec(v___y_3099_);
lean_dec(v___y_3098_);
lean_dec(v___y_3095_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_prio_x3f_3119_; lean_object* v___x_3120_; 
v_prio_x3f_3119_ = l_Lean_Syntax_getArg(v___x_3114_, v___y_3096_);
lean_dec(v___x_3114_);
v___x_3120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3120_, 0, v_prio_x3f_3119_);
v___y_3062_ = v___y_3095_;
v___y_3063_ = v___y_3094_;
v___y_3064_ = v___y_3099_;
v___y_3065_ = v___y_3098_;
v___y_3066_ = v___y_3097_;
v___y_3067_ = v___y_3100_;
v___y_3068_ = v___y_3101_;
v___y_3069_ = v_name_x3f_3105_;
v___y_3070_ = v___y_3102_;
v___y_3071_ = v___y_3103_;
v___y_3072_ = v___y_3104_;
v_prio_x3f_3073_ = v___x_3120_;
v___y_3074_ = v___y_3106_;
v___y_3075_ = v___y_3107_;
goto v___jp_3061_;
}
}
}
else
{
lean_object* v___x_3121_; 
lean_dec(v___x_3109_);
v___x_3121_ = lean_box(0);
v___y_3062_ = v___y_3095_;
v___y_3063_ = v___y_3094_;
v___y_3064_ = v___y_3099_;
v___y_3065_ = v___y_3098_;
v___y_3066_ = v___y_3097_;
v___y_3067_ = v___y_3100_;
v___y_3068_ = v___y_3101_;
v___y_3069_ = v_name_x3f_3105_;
v___y_3070_ = v___y_3102_;
v___y_3071_ = v___y_3103_;
v___y_3072_ = v___y_3104_;
v_prio_x3f_3073_ = v___x_3121_;
v___y_3074_ = v___y_3106_;
v___y_3075_ = v___y_3107_;
goto v___jp_3061_;
}
}
v___jp_3122_:
{
lean_object* v___x_3136_; lean_object* v___x_3137_; uint8_t v___x_3138_; 
v___x_3136_ = lean_unsigned_to_nat(5u);
v___x_3137_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3136_);
v___x_3138_ = l_Lean_Syntax_isNone(v___x_3137_);
if (v___x_3138_ == 0)
{
uint8_t v___x_3139_; 
lean_inc(v___x_3137_);
v___x_3139_ = l_Lean_Syntax_matchesNull(v___x_3137_, v___y_3124_);
if (v___x_3139_ == 0)
{
lean_dec(v___x_3137_);
lean_dec(v_prec_x3f_3133_);
lean_dec(v___y_3132_);
lean_dec(v___y_3127_);
lean_dec(v___y_3126_);
lean_dec(v___y_3123_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3142_; lean_object* v___x_3143_; uint8_t v___x_3144_; 
v___x_3142_ = l_Lean_Syntax_getArg(v___x_3137_, v___x_2755_);
lean_dec(v___x_3137_);
v___x_3143_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__8));
lean_inc(v___x_3142_);
v___x_3144_ = l_Lean_Syntax_isOfKind(v___x_3142_, v___x_3143_);
if (v___x_3144_ == 0)
{
lean_dec(v___x_3142_);
lean_dec(v_prec_x3f_3133_);
lean_dec(v___y_3132_);
lean_dec(v___y_3127_);
lean_dec(v___y_3126_);
lean_dec(v___y_3123_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_name_x3f_3147_; lean_object* v___x_3148_; 
v_name_x3f_3147_ = l_Lean_Syntax_getArg(v___x_3142_, v___y_3125_);
lean_dec(v___x_3142_);
v___x_3148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3148_, 0, v_name_x3f_3147_);
v___y_3094_ = v___y_3124_;
v___y_3095_ = v___y_3123_;
v___y_3096_ = v___y_3125_;
v___y_3097_ = v___y_3128_;
v___y_3098_ = v___y_3127_;
v___y_3099_ = v___y_3126_;
v___y_3100_ = v___y_3129_;
v___y_3101_ = v___y_3130_;
v___y_3102_ = v_prec_x3f_3133_;
v___y_3103_ = v___y_3131_;
v___y_3104_ = v___y_3132_;
v_name_x3f_3105_ = v___x_3148_;
v___y_3106_ = v___y_3134_;
v___y_3107_ = v___y_3135_;
goto v___jp_3093_;
}
}
}
else
{
lean_object* v___x_3149_; 
lean_dec(v___x_3137_);
v___x_3149_ = lean_box(0);
v___y_3094_ = v___y_3124_;
v___y_3095_ = v___y_3123_;
v___y_3096_ = v___y_3125_;
v___y_3097_ = v___y_3128_;
v___y_3098_ = v___y_3127_;
v___y_3099_ = v___y_3126_;
v___y_3100_ = v___y_3129_;
v___y_3101_ = v___y_3130_;
v___y_3102_ = v_prec_x3f_3133_;
v___y_3103_ = v___y_3131_;
v___y_3104_ = v___y_3132_;
v_name_x3f_3105_ = v___x_3149_;
v___y_3106_ = v___y_3134_;
v___y_3107_ = v___y_3135_;
goto v___jp_3093_;
}
}
v___jp_3150_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; uint8_t v___x_3160_; 
v___x_3156_ = lean_unsigned_to_nat(2u);
v___x_3157_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3156_);
v___x_3158_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_3159_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__3));
lean_inc(v___x_3157_);
v___x_3160_ = l_Lean_Syntax_isOfKind(v___x_3157_, v___x_3159_);
if (v___x_3160_ == 0)
{
lean_dec(v___x_3157_);
lean_dec(v_attrs_x3f_3153_);
lean_dec(v___y_3152_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3163_; lean_object* v_tk_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; uint8_t v___x_3167_; 
v___x_3163_ = lean_unsigned_to_nat(3u);
v_tk_3164_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3163_);
v___x_3165_ = lean_unsigned_to_nat(4u);
v___x_3166_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3165_);
v___x_3167_ = l_Lean_Syntax_isNone(v___x_3166_);
if (v___x_3167_ == 0)
{
uint8_t v___x_3168_; 
lean_inc(v___x_3166_);
v___x_3168_ = l_Lean_Syntax_matchesNull(v___x_3166_, v___y_3151_);
if (v___x_3168_ == 0)
{
lean_dec(v___x_3166_);
lean_dec(v_tk_3164_);
lean_dec(v___x_3157_);
lean_dec(v_attrs_x3f_3153_);
lean_dec(v___y_3152_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3171_; lean_object* v___x_3172_; uint8_t v___x_3173_; 
v___x_3171_ = l_Lean_Syntax_getArg(v___x_3166_, v___x_2755_);
lean_dec(v___x_3166_);
v___x_3172_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__11));
lean_inc(v___x_3171_);
v___x_3173_ = l_Lean_Syntax_isOfKind(v___x_3171_, v___x_3172_);
if (v___x_3173_ == 0)
{
lean_dec(v___x_3171_);
lean_dec(v_tk_3164_);
lean_dec(v___x_3157_);
lean_dec(v_attrs_x3f_3153_);
lean_dec(v___y_3152_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v_prec_x3f_3176_; lean_object* v___x_3177_; 
v_prec_x3f_3176_ = l_Lean_Syntax_getArg(v___x_3171_, v___y_3151_);
lean_dec(v___x_3171_);
v___x_3177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3177_, 0, v_prec_x3f_3176_);
v___y_3123_ = v___x_3157_;
v___y_3124_ = v___y_3151_;
v___y_3125_ = v___x_3163_;
v___y_3126_ = v_attrs_x3f_3153_;
v___y_3127_ = v_tk_3164_;
v___y_3128_ = v___x_3165_;
v___y_3129_ = v___x_3159_;
v___y_3130_ = v___x_3156_;
v___y_3131_ = v___x_3158_;
v___y_3132_ = v___y_3152_;
v_prec_x3f_3133_ = v___x_3177_;
v___y_3134_ = v___y_3154_;
v___y_3135_ = v___y_3155_;
goto v___jp_3122_;
}
}
}
else
{
lean_object* v___x_3178_; 
lean_dec(v___x_3166_);
v___x_3178_ = lean_box(0);
v___y_3123_ = v___x_3157_;
v___y_3124_ = v___y_3151_;
v___y_3125_ = v___x_3163_;
v___y_3126_ = v_attrs_x3f_3153_;
v___y_3127_ = v_tk_3164_;
v___y_3128_ = v___x_3165_;
v___y_3129_ = v___x_3159_;
v___y_3130_ = v___x_3156_;
v___y_3131_ = v___x_3158_;
v___y_3132_ = v___y_3152_;
v_prec_x3f_3133_ = v___x_3178_;
v___y_3134_ = v___y_3154_;
v___y_3135_ = v___y_3155_;
goto v___jp_3122_;
}
}
}
v___jp_3179_:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v___x_3183_ = lean_unsigned_to_nat(1u);
v___x_3184_ = l_Lean_Syntax_getArg(v_x_2704_, v___x_3183_);
v___x_3185_ = l_Lean_Syntax_isNone(v___x_3184_);
if (v___x_3185_ == 0)
{
uint8_t v___x_3186_; 
lean_inc(v___x_3184_);
v___x_3186_ = l_Lean_Syntax_matchesNull(v___x_3184_, v___x_3183_);
if (v___x_3186_ == 0)
{
lean_dec(v___x_3184_);
lean_dec(v_doc_x3f_3180_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3189_; lean_object* v___x_3190_; uint8_t v___x_3191_; 
v___x_3189_ = l_Lean_Syntax_getArg(v___x_3184_, v___x_2755_);
lean_dec(v___x_3184_);
v___x_3190_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__4));
lean_inc(v___x_3189_);
v___x_3191_ = l_Lean_Syntax_isOfKind(v___x_3189_, v___x_3190_);
if (v___x_3191_ == 0)
{
lean_dec(v___x_3189_);
lean_dec(v_doc_x3f_3180_);
lean_dec(v_x_2704_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
}
else
{
lean_object* v___x_3194_; lean_object* v_attrs_x3f_3195_; lean_object* v___x_3196_; 
v___x_3194_ = l_Lean_Syntax_getArg(v___x_3189_, v___x_3183_);
lean_dec(v___x_3189_);
v_attrs_x3f_3195_ = l_Lean_Syntax_getArgs(v___x_3194_);
lean_dec(v___x_3194_);
v___x_3196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3196_, 0, v_attrs_x3f_3195_);
v___y_3151_ = v___x_3183_;
v___y_3152_ = v_doc_x3f_3180_;
v_attrs_x3f_3153_ = v___x_3196_;
v___y_3154_ = v___y_3181_;
v___y_3155_ = v___y_3182_;
goto v___jp_3150_;
}
}
}
else
{
lean_object* v___x_3197_; 
lean_dec(v___x_3184_);
v___x_3197_ = lean_box(0);
v___y_3151_ = v___x_3183_;
v___y_3152_ = v_doc_x3f_3180_;
v_attrs_x3f_3153_ = v___x_3197_;
v___y_3154_ = v___y_3181_;
v___y_3155_ = v___y_3182_;
goto v___jp_3150_;
}
}
}
v___jp_2710_:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
lean_inc_ref(v___y_2721_);
v___x_2727_ = l_Array_append___redArg(v___y_2721_, v___y_2726_);
lean_dec_ref(v___y_2726_);
lean_inc_n(v___y_2724_, 4);
lean_inc_n(v___y_2718_, 11);
v___x_2728_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2728_, 0, v___y_2718_);
lean_ctor_set(v___x_2728_, 1, v___y_2724_);
lean_ctor_set(v___x_2728_, 2, v___x_2727_);
v___x_2729_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
lean_inc_ref_n(v___y_2712_, 3);
v___x_2730_ = l_Lean_Name_mkStr4(v___x_2708_, v___x_2709_, v___y_2712_, v___x_2729_);
v___x_2731_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_2732_ = l_Lean_Name_mkStr4(v___x_2708_, v___x_2709_, v___y_2712_, v___x_2731_);
v___x_2733_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_2734_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2734_, 0, v___y_2718_);
lean_ctor_set(v___x_2734_, 1, v___x_2733_);
v___x_2735_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__0));
v___x_2736_ = l_Lean_Name_mkStr4(v___x_2708_, v___x_2709_, v___y_2712_, v___x_2735_);
v___x_2737_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__1));
v___x_2738_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2738_, 0, v___y_2718_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
lean_inc_ref(v___y_2717_);
v___x_2739_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___y_2718_);
lean_ctor_set(v___x_2739_, 1, v___y_2717_);
v___x_2740_ = l_Lean_Syntax_node3(v___y_2718_, v___x_2736_, v___x_2738_, v___y_2716_, v___x_2739_);
v___x_2741_ = l_Lean_Syntax_node1(v___y_2718_, v___y_2724_, v___x_2740_);
v___x_2742_ = l_Lean_Syntax_node1(v___y_2718_, v___y_2724_, v___x_2741_);
v___x_2743_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_2744_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2744_, 0, v___y_2718_);
lean_ctor_set(v___x_2744_, 1, v___x_2743_);
v___x_2745_ = l_Lean_Syntax_node4(v___y_2718_, v___x_2732_, v___x_2734_, v___x_2742_, v___x_2744_, v___y_2719_);
v___x_2746_ = l_Lean_Syntax_node1(v___y_2718_, v___y_2724_, v___x_2745_);
v___x_2747_ = l_Lean_Syntax_node1(v___y_2718_, v___x_2730_, v___x_2746_);
lean_inc(v___y_2713_);
lean_inc(v___y_2714_);
v___x_2748_ = l_Lean_Syntax_node8(v___y_2718_, v___y_2714_, v___y_2711_, v___y_2713_, v___y_2720_, v___y_2725_, v___y_2713_, v___y_2722_, v___x_2728_, v___x_2747_);
return l_Lean_Elab_Command_elabCommand(v___x_2748_, v___y_2723_, v___y_2715_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElab___boxed(lean_object* v_x_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_){
_start:
{
lean_object* v_res_3215_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabElab(v_x_3211_, v_a_3212_, v_a_3213_);
v_res_3215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3215_, 0, _res.v0);
}
lean_dec(v_a_3213_);
lean_dec_ref(v_a_3212_);
return v_res_3215_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1(lean_object* v_00_u03b1_3216_, lean_object* v_x_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_){
_start:
{
lean_object* v___x_3220_; 
v___x_3220_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v_x_3217_, v___y_3219_);
return v___x_3220_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3221_, lean_object* v_x_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_){
_start:
{
lean_object* v_res_3225_; 
v_res_3225_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1(v_00_u03b1_3221_, v_x_3222_, v___y_3223_, v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec_ref(v_x_3222_);
return v_res_3225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5(lean_object* v_00_u03b1_3226_, lean_object* v_ref_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(v_ref_3227_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___boxed(lean_object* v_00_u03b1_3233_, lean_object* v_ref_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v_res_3238_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5(v_00_u03b1_3233_, v_ref_3234_, v___y_3235_, v___y_3236_);
v_res_3238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3238_, 0, _res.v0);
}
lean_dec(v___y_3236_);
lean_dec_ref(v___y_3235_);
return v_res_3238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0(lean_object* v_00_u03b1_3239_, lean_object* v_x_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(v_x_3240_, v___y_3241_, v___y_3242_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___boxed(lean_object* v_00_u03b1_3246_, lean_object* v_x_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_){
_start:
{
lean_object* v_res_3251_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0(v_00_u03b1_3246_, v_x_3247_, v___y_3248_, v___y_3249_);
v_res_3251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3251_, 0, _res.v0);
}
lean_dec(v___y_3249_);
lean_dec_ref(v___y_3248_);
return v_res_3251_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3(lean_object* v_as_3252_, lean_object* v_as_x27_3253_, lean_object* v_b_3254_, lean_object* v_a_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(v_as_x27_3253_, v_b_3254_, v___y_3256_, v___y_3257_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___boxed(lean_object* v_as_3261_, lean_object* v_as_x27_3262_, lean_object* v_b_3263_, lean_object* v_a_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_){
_start:
{
lean_object* v_res_3268_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3(v_as_3261_, v_as_x27_3262_, v_b_3263_, v_a_3264_, v___y_3265_, v___y_3266_);
v_res_3268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3268_, 0, _res.v0);
}
lean_dec(v___y_3266_);
lean_dec_ref(v___y_3265_);
lean_dec(v_as_x27_3262_);
lean_dec(v_as_3261_);
return v_res_3268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_3269_, lean_object* v_m_3270_, lean_object* v_a_3271_){
_start:
{
lean_object* v___x_3272_; 
v___x_3272_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(v_m_3270_, v_a_3271_);
return v___x_3272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_3273_, lean_object* v_m_3274_, lean_object* v_a_3275_){
_start:
{
lean_object* v_res_3276_; 
v_res_3276_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5(v_00_u03b2_3273_, v_m_3274_, v_a_3275_);
lean_dec(v_a_3275_);
lean_dec_ref(v_m_3274_);
return v_res_3276_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7(lean_object* v_00_u03b2_3277_, lean_object* v_x_3278_, lean_object* v_x_3279_){
_start:
{
uint8_t v___x_3280_; 
v___x_3280_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(v_x_3278_, v_x_3279_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___boxed(lean_object* v_00_u03b2_3281_, lean_object* v_x_3282_, lean_object* v_x_3283_){
_start:
{
uint8_t v_res_3284_; lean_object* v_r_3285_; 
v_res_3284_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7(v_00_u03b2_3281_, v_x_3282_, v_x_3283_);
lean_dec_ref(v_x_3283_);
lean_dec_ref(v_x_3282_);
v_r_3285_ = lean_box(v_res_3284_);
return v_r_3285_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10(lean_object* v_00_u03b2_3286_, lean_object* v_a_3287_, lean_object* v_x_3288_){
_start:
{
lean_object* v___x_3289_; 
v___x_3289_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(v_a_3287_, v_x_3288_);
return v___x_3289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___boxed(lean_object* v_00_u03b2_3290_, lean_object* v_a_3291_, lean_object* v_x_3292_){
_start:
{
lean_object* v_res_3293_; 
v_res_3293_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10(v_00_u03b2_3290_, v_a_3291_, v_x_3292_);
lean_dec(v_x_3292_);
lean_dec(v_a_3291_);
return v_res_3293_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10(lean_object* v_00_u03b2_3294_, lean_object* v_x_3295_, size_t v_x_3296_, lean_object* v_x_3297_){
_start:
{
uint8_t v___x_3298_; 
v___x_3298_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(v_x_3295_, v_x_3296_, v_x_3297_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b2_3299_, lean_object* v_x_3300_, lean_object* v_x_3301_, lean_object* v_x_3302_){
_start:
{
size_t v_x_17912__boxed_3303_; uint8_t v_res_3304_; lean_object* v_r_3305_; 
v_x_17912__boxed_3303_ = lean_unbox_usize(v_x_3301_);
lean_dec(v_x_3301_);
v_res_3304_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10(v_00_u03b2_3299_, v_x_3300_, v_x_17912__boxed_3303_, v_x_3302_);
lean_dec_ref(v_x_3302_);
lean_dec_ref(v_x_3300_);
v_r_3305_ = lean_box(v_res_3304_);
return v_r_3305_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13(lean_object* v_00_u03b2_3306_, lean_object* v_keys_3307_, lean_object* v_vals_3308_, lean_object* v_heq_3309_, lean_object* v_k_3310_, uint8_t v_miss_3311_, size_t v_i_3312_){
_start:
{
uint8_t v___x_3313_; 
v___x_3313_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(v_keys_3307_, v_k_3310_, v_miss_3311_, v_i_3312_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___boxed(lean_object* v_00_u03b2_3314_, lean_object* v_keys_3315_, lean_object* v_vals_3316_, lean_object* v_heq_3317_, lean_object* v_k_3318_, lean_object* v_miss_3319_, lean_object* v_i_3320_){
_start:
{
uint8_t v_miss_boxed_3321_; size_t v_i_boxed_3322_; uint8_t v_res_3323_; lean_object* v_r_3324_; 
v_miss_boxed_3321_ = lean_unbox(v_miss_3319_);
v_i_boxed_3322_ = lean_unbox_usize(v_i_3320_);
lean_dec(v_i_3320_);
v_res_3323_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13(v_00_u03b2_3314_, v_keys_3315_, v_vals_3316_, v_heq_3317_, v_k_3318_, v_miss_boxed_3321_, v_i_boxed_3322_);
lean_dec_ref(v_k_3318_);
lean_dec_ref(v_vals_3316_);
lean_dec_ref(v_keys_3315_);
v_r_3324_ = lean_box(v_res_3323_);
return v_r_3324_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1(){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; 
v___x_3332_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_3333_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__3));
v___x_3334_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1));
v___x_3335_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabElab___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3332_, v___x_3333_, v___x_3334_, v___x_3335_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___boxed(lean_object* v_a_3338_){
_start:
{
lean_object* v_res_3339_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1();
v_res_3339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3339_, 0, _res.v0);
}
return v_res_3339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3(){
_start:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3366_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1));
v___x_3367_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3366_, v___x_3367_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___boxed(lean_object* v_a_3370_){
_start:
{
lean_object* v_res_3371_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3();
v_res_3371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3371_, 0, _res.v0);
}
return v_res_3371_;
}
}
lean_object* runtime_initialize_Lean_Elab_MacroArgUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_AuxDef(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Do_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ElabRules(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_MacroArgUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_AuxDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ElabRules(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_MacroArgUtil(uint8_t builtin);
lean_object* initialize_Lean_Elab_AuxDef(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ElabRules(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_MacroArgUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_AuxDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ElabRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ElabRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ElabRules(builtin);
}
#ifdef __cplusplus
}
#endif
