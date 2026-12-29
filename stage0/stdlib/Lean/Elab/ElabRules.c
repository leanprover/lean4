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
lean_object* l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Elab_Command_elabSyntax(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_evalOptPrio___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_expandMacroArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Array_mkArray5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_expandNoKindMacroRulesAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Elab_Command_resolveSyntaxKind(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_checkRuleAltKind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Lean_Parser_Command_visibility_ofAttrKind(lean_object*);
lean_object* l_Lean_Elab_Command_adaptRulesExpander(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2_value;
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elab_rules"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Command_elabElabRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_elabElabRules___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Command_elabElabRules___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___closed__0_value;
static const lean_closure_object l_Lean_Elab_Command_elabElabRules___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_elabElabRules___lam__2___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabElabRules___closed__0_value)} };
static const lean_object* l_Lean_Elab_Command_elabElabRules___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabElabRules___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "elabElabRules"};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__32_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabElabRulesAux___closed__33_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_ctor_object l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 97, 52, 186, 206, 196, 221, 235)}};
static const lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(lean_object*);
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
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(lean_object* v_val_1_, uint8_t v_canonical_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = l_Lean_Elab_Command_getRef___redArg(v___y_3_);
if (lean_ptr_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_14_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
v_isSharedCheck_14_ = !lean_is_exclusive(v___x_5_);
if (v_isSharedCheck_14_ == 0)
{
v___x_8_ = v___x_5_;
v_isShared_9_ = v_isSharedCheck_14_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_a_6_);
lean_dec(v___x_5_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_14_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v___x_10_; lean_object* v___x_12_; 
v___x_10_ = l_Lean_mkIdentFrom(v_a_6_, v_val_1_, v_canonical_2_);
lean_dec(v_a_6_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 0, v___x_10_);
v___x_12_ = v___x_8_;
goto v_reusejp_11_;
}
else
{
lean_object* v_reuseFailAlloc_13_; 
v_reuseFailAlloc_13_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_13_, 0, v___x_10_);
v___x_12_ = v_reuseFailAlloc_13_;
goto v_reusejp_11_;
}
v_reusejp_11_:
{
return v___x_12_;
}
}
}
else
{
lean_object* v_a_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_22_; 
lean_dec(v_val_1_);
v_a_15_ = lean_ctor_get(v___x_5_, 0);
v_isSharedCheck_22_ = !lean_is_exclusive(v___x_5_);
if (v_isSharedCheck_22_ == 0)
{
v___x_17_ = v___x_5_;
v_isShared_18_ = v_isSharedCheck_22_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_a_15_);
lean_dec(v___x_5_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_22_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_21_; 
v_reuseFailAlloc_21_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_21_, 0, v_a_15_);
v___x_20_ = v_reuseFailAlloc_21_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
return v___x_20_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg___boxed(lean_object* v_val_23_, lean_object* v_canonical_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
uint8_t v_canonical_boxed_27_; lean_object* v_res_28_; 
v_canonical_boxed_27_ = lean_unbox(v_canonical_24_);
v_res_28_ = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(v_val_23_, v_canonical_boxed_27_, v___y_25_);
lean_dec_ref(v___y_25_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0(lean_object* v_val_29_, uint8_t v_canonical_30_, lean_object* v___y_31_, lean_object* v___y_32_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(v_val_29_, v_canonical_30_, v___y_31_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___boxed(lean_object* v_val_35_, lean_object* v_canonical_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
uint8_t v_canonical_boxed_40_; lean_object* v_res_41_; 
v_canonical_boxed_40_ = lean_unbox(v_canonical_36_);
v_res_41_ = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0(v_val_35_, v_canonical_boxed_40_, v___y_37_, v___y_38_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(lean_object* v___y_42_){
_start:
{
lean_object* v___x_44_; lean_object* v_env_45_; lean_object* v___x_46_; lean_object* v_mainModule_47_; lean_object* v___x_48_; 
v___x_44_ = lean_st_ref_get(v___y_42_);
v_env_45_ = lean_ctor_get(v___x_44_, 0);
lean_inc_ref(v_env_45_);
lean_dec(v___x_44_);
v___x_46_ = l_Lean_Environment_header(v_env_45_);
lean_dec_ref(v_env_45_);
v_mainModule_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_mainModule_47_);
lean_dec_ref(v___x_46_);
v___x_48_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_48_, 0, v_mainModule_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg___boxed(lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_49_);
lean_dec(v___y_49_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1(lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_53_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___boxed(lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1(v___y_56_, v___y_57_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0(lean_object* v_k_79_, lean_object* v_attrKind_80_, lean_object* v_attrs_x3f_81_, lean_object* v_kind_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
uint8_t v___x_86_; lean_object* v___x_87_; 
v___x_86_ = 0;
v___x_87_ = l_Lean_mkIdentFromRef___at___00Lean_Elab_Command_elabElabRulesAux_spec__0___redArg(v_k_79_, v___x_86_, v___y_83_);
if (lean_ptr_tag(v___x_87_) == 0)
{
lean_object* v_a_88_; lean_object* v___x_89_; 
v_a_88_ = lean_ctor_get(v___x_87_, 0);
lean_inc(v_a_88_);
lean_dec_ref_known(v___x_87_, 1);
v___x_89_ = l_Lean_Elab_Command_getRef___redArg(v___y_83_);
if (lean_ptr_tag(v___x_89_) == 0)
{
lean_object* v_a_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_126_; 
v_a_90_ = lean_ctor_get(v___x_89_, 0);
v_isSharedCheck_126_ = !lean_is_exclusive(v___x_89_);
if (v_isSharedCheck_126_ == 0)
{
v___x_92_ = v___x_89_;
v_isShared_93_ = v_isSharedCheck_126_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_a_90_);
lean_dec(v___x_89_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_126_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___x_94_; lean_object* v___x_115_; 
v___x_94_ = l_Lean_SourceInfo_fromRef(v_a_90_, v___x_86_);
lean_dec(v_a_90_);
v___x_115_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_83_);
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_quotContext_x3f_116_; 
lean_dec_ref_known(v___x_115_, 1);
v_quotContext_x3f_116_ = lean_ctor_get(v___y_83_, 5);
if (!lean_is_scalar(v_quotContext_x3f_116_))
{
goto v___jp_95_;
}
else
{
lean_object* v___x_117_; 
v___x_117_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_84_);
lean_dec_ref(v___x_117_);
goto v___jp_95_;
}
}
else
{
lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_125_; 
lean_dec(v___x_94_);
lean_del_object(v___x_92_);
lean_dec(v_a_88_);
lean_dec(v_kind_82_);
lean_dec(v_attrKind_80_);
v_a_118_ = lean_ctor_get(v___x_115_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_115_);
if (v_isSharedCheck_125_ == 0)
{
v___x_120_ = v___x_115_;
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_dec(v___x_115_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_123_; 
if (v_isShared_121_ == 0)
{
v___x_123_ = v___x_120_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_a_118_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
v___jp_95_:
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_96_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__4));
v___x_97_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__7));
v___x_98_ = l_Lean_mkIdent(v_kind_82_);
v___x_99_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
lean_inc_n(v___x_94_, 2);
v___x_100_ = l_Lean_Syntax_node1(v___x_94_, v___x_99_, v_a_88_);
v___x_101_ = l_Lean_Syntax_node2(v___x_94_, v___x_97_, v___x_98_, v___x_100_);
v___x_102_ = l_Lean_Syntax_node2(v___x_94_, v___x_96_, v_attrKind_80_, v___x_101_);
if (!lean_is_scalar(v_attrs_x3f_81_))
{
lean_object* v_val_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_113_; 
v_val_109_ = lean_ctor_get(v_attrs_x3f_81_, 0);
v___x_110_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_val_109_);
v___x_111_ = lean_array_push(v___x_110_, v___x_102_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 0, v___x_111_);
v___x_113_ = v___x_92_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v___x_111_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
else
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_107_; 
v___x_103_ = lean_unsigned_to_nat(1u);
v___x_104_ = lean_mk_empty_array_with_capacity(v___x_103_);
v___x_105_ = lean_array_push(v___x_104_, v___x_102_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 0, v___x_105_);
v___x_107_ = v___x_92_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v___x_105_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
}
}
else
{
lean_object* v_a_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_134_; 
lean_dec(v_a_88_);
lean_dec(v_kind_82_);
lean_dec(v_attrKind_80_);
v_a_127_ = lean_ctor_get(v___x_89_, 0);
v_isSharedCheck_134_ = !lean_is_exclusive(v___x_89_);
if (v_isSharedCheck_134_ == 0)
{
v___x_129_ = v___x_89_;
v_isShared_130_ = v_isSharedCheck_134_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_a_127_);
lean_dec(v___x_89_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_134_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
lean_object* v___x_132_; 
if (v_isShared_130_ == 0)
{
v___x_132_ = v___x_129_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v_a_127_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
return v___x_132_;
}
}
}
}
else
{
lean_object* v_a_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_142_; 
lean_dec(v_kind_82_);
lean_dec(v_attrKind_80_);
v_a_135_ = lean_ctor_get(v___x_87_, 0);
v_isSharedCheck_142_ = !lean_is_exclusive(v___x_87_);
if (v_isSharedCheck_142_ == 0)
{
v___x_137_ = v___x_87_;
v_isShared_138_ = v_isSharedCheck_142_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_a_135_);
lean_dec(v___x_87_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_142_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_140_; 
if (v_isShared_138_ == 0)
{
v___x_140_ = v___x_137_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v_a_135_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
return v___x_140_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___lam__0___boxed(lean_object* v_k_143_, lean_object* v_attrKind_144_, lean_object* v_attrs_x3f_145_, lean_object* v_kind_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_143_, v_attrKind_144_, v_attrs_x3f_145_, v_kind_146_, v___y_147_, v___y_148_);
lean_dec(v___y_148_);
lean_dec_ref(v___y_147_);
lean_dec(v_attrs_x3f_145_);
return v_res_150_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_151_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_152_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__0);
v___x_153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
return v___x_153_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_154_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1);
v___x_155_ = lean_unsigned_to_nat(0u);
v___x_156_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v___x_155_);
lean_ctor_set(v___x_156_, 2, v___x_155_);
lean_ctor_set(v___x_156_, 3, v___x_155_);
lean_ctor_set(v___x_156_, 4, v___x_154_);
lean_ctor_set(v___x_156_, 5, v___x_154_);
lean_ctor_set(v___x_156_, 6, v___x_154_);
lean_ctor_set(v___x_156_, 7, v___x_154_);
lean_ctor_set(v___x_156_, 8, v___x_154_);
lean_ctor_set(v___x_156_, 9, v___x_154_);
lean_ctor_set(v___x_156_, 10, v___x_154_);
return v___x_156_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_157_ = lean_unsigned_to_nat(32u);
v___x_158_ = lean_mk_empty_array_with_capacity(v___x_157_);
v___x_159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
return v___x_159_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_160_ = ((size_t)5ULL);
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = lean_unsigned_to_nat(32u);
v___x_163_ = lean_mk_empty_array_with_capacity(v___x_162_);
v___x_164_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__3);
v___x_165_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v___x_163_);
lean_ctor_set(v___x_165_, 2, v___x_161_);
lean_ctor_set(v___x_165_, 3, v___x_161_);
lean_ctor_set_usize(v___x_165_, 4, v___x_160_);
return v___x_165_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_166_ = lean_box(1);
v___x_167_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__4);
v___x_168_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__1);
v___x_169_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v___x_167_);
lean_ctor_set(v___x_169_, 2, v___x_166_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(lean_object* v_msgData_170_, lean_object* v___y_171_){
_start:
{
lean_object* v___x_173_; lean_object* v_env_174_; uint8_t v___x_175_; lean_object* v_env_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v_scopes_179_; lean_object* v___x_180_; lean_object* v_opts_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_173_ = lean_st_ref_get(v___y_171_);
v_env_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc_ref(v_env_174_);
lean_dec(v___x_173_);
v___x_175_ = 0;
v_env_176_ = l_Lean_Environment_setRecordingDeps(v_env_174_, v___x_175_);
v___x_177_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_178_ = lean_st_ref_get(v___y_171_);
v_scopes_179_ = lean_ctor_get(v___x_178_, 2);
lean_inc(v_scopes_179_);
lean_dec(v___x_178_);
v___x_180_ = l_List_head_x21___redArg(v___x_177_, v_scopes_179_);
lean_dec(v_scopes_179_);
v_opts_181_ = lean_ctor_get(v___x_180_, 1);
lean_inc_ref(v_opts_181_);
lean_dec(v___x_180_);
v___x_182_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__2);
v___x_183_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___closed__5);
v___x_184_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_184_, 0, v_env_176_);
lean_ctor_set(v___x_184_, 1, v___x_182_);
lean_ctor_set(v___x_184_, 2, v___x_183_);
lean_ctor_set(v___x_184_, 3, v_opts_181_);
v___x_185_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v_msgData_170_);
v___x_186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg___boxed(lean_object* v_msgData_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msgData_187_, v___y_188_);
lean_dec(v___y_188_);
return v_res_190_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_box(1);
v___x_192_ = l_Lean_MessageData_ofFormat(v___x_191_);
return v___x_192_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3(void){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__2));
v___x_197_ = l_Lean_MessageData_ofFormat(v___x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7(lean_object* v_x_198_, lean_object* v_x_199_){
_start:
{
if (!lean_is_scalar(v_x_199_))
{
lean_object* v_head_200_; lean_object* v_tail_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_223_; 
v_head_200_ = lean_ctor_get(v_x_199_, 0);
v_tail_201_ = lean_ctor_get(v_x_199_, 1);
v_isSharedCheck_223_ = !lean_is_exclusive(v_x_199_);
if (v_isSharedCheck_223_ == 0)
{
v___x_203_ = v_x_199_;
v_isShared_204_ = v_isSharedCheck_223_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_tail_201_);
lean_inc(v_head_200_);
lean_dec(v_x_199_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_223_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v_before_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_221_; 
v_before_205_ = lean_ctor_get(v_head_200_, 0);
v_isSharedCheck_221_ = !lean_is_exclusive(v_head_200_);
if (v_isSharedCheck_221_ == 0)
{
lean_object* v_unused_222_; 
v_unused_222_ = lean_ctor_get(v_head_200_, 1);
lean_dec(v_unused_222_);
v___x_207_ = v_head_200_;
v_isShared_208_ = v_isSharedCheck_221_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_before_205_);
lean_dec(v_head_200_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_221_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_209_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0);
if (v_isShared_208_ == 0)
{
lean_ctor_set_tag(v___x_207_, 7);
lean_ctor_set(v___x_207_, 1, v___x_209_);
lean_ctor_set(v___x_207_, 0, v_x_198_);
v___x_211_ = v___x_207_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_x_198_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v___x_209_);
v___x_211_ = v_reuseFailAlloc_220_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_212_; lean_object* v___x_214_; 
v___x_212_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__3);
if (v_isShared_204_ == 0)
{
lean_ctor_set_tag(v___x_203_, 7);
lean_ctor_set(v___x_203_, 1, v___x_212_);
lean_ctor_set(v___x_203_, 0, v___x_211_);
v___x_214_ = v___x_203_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v___x_212_);
v___x_214_ = v_reuseFailAlloc_219_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_215_ = l_Lean_MessageData_ofSyntax(v_before_205_);
v___x_216_ = l_Lean_indentD(v___x_215_);
v___x_217_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_214_);
lean_ctor_set(v___x_217_, 1, v___x_216_);
v_x_198_ = v___x_217_;
v_x_199_ = v_tail_201_;
goto _start;
}
}
}
}
}
else
{
return v_x_198_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(lean_object* v_opts_224_, lean_object* v_opt_225_){
_start:
{
lean_object* v_name_226_; lean_object* v_defValue_227_; lean_object* v_map_228_; lean_object* v___x_229_; 
v_name_226_ = lean_ctor_get(v_opt_225_, 0);
v_defValue_227_ = lean_ctor_get(v_opt_225_, 1);
v_map_228_ = lean_ctor_get(v_opts_224_, 0);
v___x_229_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_228_, v_name_226_);
if (!lean_is_scalar(v___x_229_))
{
lean_object* v_val_231_; 
v_val_231_ = lean_ctor_get(v___x_229_, 0);
lean_inc(v_val_231_);
lean_dec_ref_known(v___x_229_, 1);
if (lean_obj_tag(v_val_231_) == 1)
{
uint8_t v_v_232_; 
v_v_232_ = lean_ctor_get_uint8(v_val_231_, 0);
lean_dec_ref_known(v_val_231_, 0);
return v_v_232_;
}
else
{
uint8_t v___x_233_; 
lean_dec(v_val_231_);
v___x_233_ = lean_unbox(v_defValue_227_);
return v___x_233_;
}
}
else
{
uint8_t v___x_230_; 
v___x_230_ = lean_unbox(v_defValue_227_);
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6___boxed(lean_object* v_opts_234_, lean_object* v_opt_235_){
_start:
{
uint8_t v_res_236_; lean_object* v_r_237_; 
v_res_236_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(v_opts_234_, v_opt_235_);
lean_dec_ref(v_opt_235_);
lean_dec_ref(v_opts_234_);
v_r_237_ = lean_box(v_res_236_);
return v_r_237_;
}
}
static lean_object* _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__1));
v___x_242_ = l_Lean_MessageData_ofFormat(v___x_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(lean_object* v_msgData_243_, lean_object* v_macroStack_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v_scopes_249_; lean_object* v___x_250_; lean_object* v_opts_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_247_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_248_ = lean_st_ref_get(v___y_245_);
v_scopes_249_ = lean_ctor_get(v___x_248_, 2);
lean_inc(v_scopes_249_);
lean_dec(v___x_248_);
v___x_250_ = l_List_head_x21___redArg(v___x_247_, v_scopes_249_);
lean_dec(v_scopes_249_);
v_opts_251_ = lean_ctor_get(v___x_250_, 1);
lean_inc_ref(v_opts_251_);
lean_dec(v___x_250_);
v___x_252_ = l_Lean_Elab_pp_macroStack;
v___x_253_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__6(v_opts_251_, v___x_252_);
lean_dec_ref(v_opts_251_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
lean_dec(v_macroStack_244_);
v___x_254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_254_, 0, v_msgData_243_);
return v___x_254_;
}
else
{
if (!lean_is_scalar(v_macroStack_244_))
{
lean_object* v_head_256_; lean_object* v_after_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_272_; 
v_head_256_ = lean_ctor_get(v_macroStack_244_, 0);
lean_inc(v_head_256_);
v_after_257_ = lean_ctor_get(v_head_256_, 1);
v_isSharedCheck_272_ = !lean_is_exclusive(v_head_256_);
if (v_isSharedCheck_272_ == 0)
{
lean_object* v_unused_273_; 
v_unused_273_ = lean_ctor_get(v_head_256_, 0);
lean_dec(v_unused_273_);
v___x_259_ = v_head_256_;
v_isShared_260_ = v_isSharedCheck_272_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_after_257_);
lean_dec(v_head_256_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_272_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_261_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7___closed__0);
if (v_isShared_260_ == 0)
{
lean_ctor_set_tag(v___x_259_, 7);
lean_ctor_set(v___x_259_, 1, v___x_261_);
lean_ctor_set(v___x_259_, 0, v_msgData_243_);
v___x_263_ = v___x_259_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_msgData_243_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v___x_261_);
v___x_263_ = v_reuseFailAlloc_271_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v_msgData_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_264_ = lean_obj_once(&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2, &l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___closed__2);
v___x_265_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
v___x_266_ = l_Lean_MessageData_ofSyntax(v_after_257_);
v___x_267_ = l_Lean_indentD(v___x_266_);
v_msgData_268_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msgData_268_, 0, v___x_265_);
lean_ctor_set(v_msgData_268_, 1, v___x_267_);
v___x_269_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5_spec__7(v_msgData_268_, v_macroStack_244_);
v___x_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
return v___x_270_;
}
}
}
else
{
lean_object* v___x_255_; 
v___x_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_255_, 0, v_msgData_243_);
return v___x_255_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg___boxed(lean_object* v_msgData_274_, lean_object* v_macroStack_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(v_msgData_274_, v_macroStack_275_, v___y_276_);
lean_dec(v___y_276_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(lean_object* v_msg_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = l_Lean_Elab_Command_getRef___redArg(v___y_280_);
if (lean_ptr_tag(v___x_283_) == 0)
{
lean_object* v_a_284_; lean_object* v_macroStack_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v_a_288_; lean_object* v___x_289_; lean_object* v_a_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_298_; 
v_a_284_ = lean_ctor_get(v___x_283_, 0);
lean_inc(v_a_284_);
lean_dec_ref_known(v___x_283_, 1);
v_macroStack_285_ = lean_ctor_get(v___y_280_, 4);
v___x_286_ = l_Lean_Elab_getBetterRef(v_a_284_, v_macroStack_285_);
lean_dec(v_a_284_);
v___x_287_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msg_279_, v___y_281_);
v_a_288_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_a_288_);
lean_dec_ref(v___x_287_);
lean_inc(v_macroStack_285_);
v___x_289_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(v_a_288_, v_macroStack_285_, v___y_281_);
v_a_290_ = lean_ctor_get(v___x_289_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_298_ == 0)
{
v___x_292_ = v___x_289_;
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_a_290_);
lean_dec(v___x_289_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_296_; 
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_286_);
lean_ctor_set(v___x_294_, 1, v_a_290_);
if (v_isShared_293_ == 0)
{
lean_ctor_set_tag(v___x_292_, 1);
lean_ctor_set(v___x_292_, 0, v___x_294_);
v___x_296_ = v___x_292_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
else
{
lean_object* v_a_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_306_; 
lean_dec_ref(v_msg_279_);
v_a_299_ = lean_ctor_get(v___x_283_, 0);
v_isSharedCheck_306_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_306_ == 0)
{
v___x_301_ = v___x_283_;
v_isShared_302_ = v_isSharedCheck_306_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_a_299_);
lean_dec(v___x_283_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_306_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_304_; 
if (v_isShared_302_ == 0)
{
v___x_304_ = v___x_301_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_a_299_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg___boxed(lean_object* v_msg_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v_msg_307_, v___y_308_, v___y_309_);
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(lean_object* v_ref_312_, lean_object* v_msg_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Lean_Elab_Command_getRef___redArg(v___y_314_);
if (lean_ptr_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v_fileName_319_; lean_object* v_fileMap_320_; lean_object* v_currRecDepth_321_; lean_object* v_cmdPos_322_; lean_object* v_macroStack_323_; lean_object* v_quotContext_x3f_324_; lean_object* v_currMacroScope_325_; lean_object* v_snap_x3f_326_; lean_object* v_cancelTk_x3f_327_; uint8_t v_suppressElabErrors_328_; uint8_t v_checkDeprecated_329_; lean_object* v_ref_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_317_, 1);
v_fileName_319_ = lean_ctor_get(v___y_314_, 0);
v_fileMap_320_ = lean_ctor_get(v___y_314_, 1);
v_currRecDepth_321_ = lean_ctor_get(v___y_314_, 2);
v_cmdPos_322_ = lean_ctor_get(v___y_314_, 3);
v_macroStack_323_ = lean_ctor_get(v___y_314_, 4);
v_quotContext_x3f_324_ = lean_ctor_get(v___y_314_, 5);
v_currMacroScope_325_ = lean_ctor_get(v___y_314_, 6);
v_snap_x3f_326_ = lean_ctor_get(v___y_314_, 8);
v_cancelTk_x3f_327_ = lean_ctor_get(v___y_314_, 9);
v_suppressElabErrors_328_ = lean_ctor_get_uint8(v___y_314_, sizeof(void*)*10);
v_checkDeprecated_329_ = lean_ctor_get_uint8(v___y_314_, sizeof(void*)*10 + 1);
v_ref_330_ = l_Lean_replaceRef(v_ref_312_, v_a_318_);
lean_dec(v_a_318_);
lean_inc(v_cancelTk_x3f_327_);
lean_inc(v_snap_x3f_326_);
lean_inc(v_currMacroScope_325_);
lean_inc(v_quotContext_x3f_324_);
lean_inc(v_macroStack_323_);
lean_inc(v_cmdPos_322_);
lean_inc(v_currRecDepth_321_);
lean_inc_ref(v_fileMap_320_);
lean_inc_ref(v_fileName_319_);
v___x_331_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_331_, 0, v_fileName_319_);
lean_ctor_set(v___x_331_, 1, v_fileMap_320_);
lean_ctor_set(v___x_331_, 2, v_currRecDepth_321_);
lean_ctor_set(v___x_331_, 3, v_cmdPos_322_);
lean_ctor_set(v___x_331_, 4, v_macroStack_323_);
lean_ctor_set(v___x_331_, 5, v_quotContext_x3f_324_);
lean_ctor_set(v___x_331_, 6, v_currMacroScope_325_);
lean_ctor_set(v___x_331_, 7, v_ref_330_);
lean_ctor_set(v___x_331_, 8, v_snap_x3f_326_);
lean_ctor_set(v___x_331_, 9, v_cancelTk_x3f_327_);
lean_ctor_set_uint8(v___x_331_, sizeof(void*)*10, v_suppressElabErrors_328_);
lean_ctor_set_uint8(v___x_331_, sizeof(void*)*10 + 1, v_checkDeprecated_329_);
v___x_332_ = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v_msg_313_, v___x_331_, v___y_315_);
lean_dec_ref_known(v___x_331_, 10);
return v___x_332_;
}
else
{
lean_object* v_a_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_340_; 
lean_dec_ref(v_msg_313_);
v_a_333_ = lean_ctor_get(v___x_317_, 0);
v_isSharedCheck_340_ = !lean_is_exclusive(v___x_317_);
if (v_isSharedCheck_340_ == 0)
{
v___x_335_ = v___x_317_;
v_isShared_336_ = v_isSharedCheck_340_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_a_333_);
lean_dec(v___x_317_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_340_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_338_; 
if (v_isShared_336_ == 0)
{
v___x_338_ = v___x_335_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_a_333_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg___boxed(lean_object* v_ref_341_, lean_object* v_msg_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_ref_341_, v_msg_342_, v___y_343_, v___y_344_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v_ref_341_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(lean_object* v_k_348_, size_t v_sz_349_, size_t v_i_350_, lean_object* v_bs_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
uint8_t v___x_355_; 
v___x_355_ = lean_usize_dec_lt(v_i_350_, v_sz_349_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; 
lean_dec(v_k_348_);
v___x_356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_356_, 0, v_bs_351_);
return v___x_356_;
}
else
{
lean_object* v___x_357_; lean_object* v_v_358_; lean_object* v___x_359_; lean_object* v_bs_x27_360_; lean_object* v___x_361_; 
v___x_357_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0));
v_v_358_ = lean_array_uget(v_bs_351_, v_i_350_);
v___x_359_ = lean_unsigned_to_nat(0u);
v_bs_x27_360_ = lean_array_uset(v_bs_351_, v_i_350_, v___x_359_);
lean_inc(v_k_348_);
v___x_361_ = l_Lean_Elab_Command_checkRuleAltKind(v___x_357_, v_k_348_, v_v_358_, v___y_352_, v___y_353_);
if (lean_ptr_tag(v___x_361_) == 0)
{
lean_object* v_a_362_; size_t v___x_363_; size_t v___x_364_; lean_object* v___x_365_; 
v_a_362_ = lean_ctor_get(v___x_361_, 0);
lean_inc(v_a_362_);
lean_dec_ref_known(v___x_361_, 1);
v___x_363_ = ((size_t)1ULL);
v___x_364_ = lean_usize_add(v_i_350_, v___x_363_);
v___x_365_ = lean_array_uset(v_bs_x27_360_, v_i_350_, v_a_362_);
v_i_350_ = v___x_364_;
v_bs_351_ = v___x_365_;
goto _start;
}
else
{
lean_object* v_a_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_374_; 
lean_dec_ref(v_bs_x27_360_);
lean_dec(v_k_348_);
v_a_367_ = lean_ctor_get(v___x_361_, 0);
v_isSharedCheck_374_ = !lean_is_exclusive(v___x_361_);
if (v_isSharedCheck_374_ == 0)
{
v___x_369_ = v___x_361_;
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_a_367_);
lean_dec(v___x_361_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_372_; 
if (v_isShared_370_ == 0)
{
v___x_372_ = v___x_369_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_a_367_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___boxed(lean_object* v_k_375_, lean_object* v_sz_376_, lean_object* v_i_377_, lean_object* v_bs_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
size_t v_sz_boxed_382_; size_t v_i_boxed_383_; lean_object* v_res_384_; 
v_sz_boxed_382_ = lean_unbox_usize(v_sz_376_);
lean_dec(v_sz_376_);
v_i_boxed_383_ = lean_unbox_usize(v_i_377_);
lean_dec(v_i_377_);
v_res_384_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(v_k_375_, v_sz_boxed_382_, v_i_boxed_383_, v_bs_378_, v___y_379_, v___y_380_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
return v_res_384_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5(void){
_start:
{
lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_390_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__4));
v___x_391_ = l_String_toRawSubstring_x27(v___x_390_);
return v___x_391_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__9(void){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_396_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__8));
v___x_397_ = l_String_toRawSubstring_x27(v___x_396_);
return v___x_397_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__15));
v___x_405_ = l_String_toRawSubstring_x27(v___x_404_);
return v___x_405_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_421_ = l_String_toRawSubstring_x27(v___x_420_);
return v___x_421_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36(void){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = l_Array_mkArray0___redArg();
return v___x_432_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__39(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__38));
v___x_437_ = l_String_toRawSubstring_x27(v___x_436_);
return v___x_437_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__42(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__41));
v___x_441_ = l_String_toRawSubstring_x27(v___x_440_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__46(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__45));
v___x_447_ = l_String_toRawSubstring_x27(v___x_446_);
return v___x_447_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__49(void){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_450_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__48));
v___x_451_ = l_String_toRawSubstring_x27(v___x_450_);
return v___x_451_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__52(void){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__51));
v___x_455_ = l_String_toRawSubstring_x27(v___x_454_);
return v___x_455_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__55(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__54));
v___x_460_ = l_String_toRawSubstring_x27(v___x_459_);
return v___x_460_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__62(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__61));
v___x_470_ = l_Lean_stringToMessageData(v___x_469_);
return v___x_470_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__64(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__63));
v___x_473_ = l_Lean_stringToMessageData(v___x_472_);
return v___x_473_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__76(void){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__75));
v___x_491_ = l_Lean_stringToMessageData(v___x_490_);
return v___x_491_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__78(void){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__77));
v___x_494_ = l_Lean_stringToMessageData(v___x_493_);
return v___x_494_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabElabRulesAux___closed__82(void){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__81));
v___x_500_ = l_Lean_stringToMessageData(v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux(lean_object* v_doc_x3f_501_, lean_object* v_attrs_x3f_502_, lean_object* v_attrKind_503_, lean_object* v_k_504_, lean_object* v_cat_x3f_505_, lean_object* v_expty_x3f_506_, lean_object* v_alts_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
size_t v_sz_511_; size_t v___x_512_; lean_object* v___x_513_; 
v_sz_511_ = lean_array_size(v_alts_507_);
v___x_512_ = ((size_t)0ULL);
lean_inc(v_k_504_);
v___x_513_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2(v_k_504_, v_sz_511_, v___x_512_, v_alts_507_, v_a_508_, v_a_509_);
if (lean_ptr_tag(v___x_513_) == 0)
{
lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_1530_; 
v_a_514_ = lean_ctor_get(v___x_513_, 0);
v_isSharedCheck_1530_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_516_ = v___x_513_;
v_isShared_517_ = v_isSharedCheck_1530_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_dec(v___x_513_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_1530_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v_a_645_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v_a_797_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v_a_910_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; uint8_t v___y_925_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___y_957_; lean_object* v___y_958_; lean_object* v___y_959_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_1077_; lean_object* v___y_1078_; lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v_a_1081_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1103_; lean_object* v___y_1104_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v_a_1195_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v_a_1328_; lean_object* v_catName_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; 
if (lean_obj_tag(v_cat_x3f_505_) == 1)
{
lean_object* v_val_1517_; lean_object* v___x_1518_; 
v_val_1517_ = lean_ctor_get(v_cat_x3f_505_, 0);
v___x_1518_ = l_Lean_TSyntax_getId(v_val_1517_);
v_catName_1339_ = v___x_1518_;
v___y_1340_ = v_a_508_;
v___y_1341_ = v_a_509_;
goto v___jp_1338_;
}
else
{
if (lean_obj_tag(v_expty_x3f_506_) == 1)
{
lean_object* v___x_1519_; 
v___x_1519_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__58));
v_catName_1339_ = v___x_1519_;
v___y_1340_ = v_a_508_;
v___y_1341_ = v_a_509_;
goto v___jp_1338_;
}
else
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v_a_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1529_; 
lean_del_object(v___x_516_);
lean_dec(v_a_514_);
lean_dec(v_expty_x3f_506_);
lean_dec(v_k_504_);
lean_dec(v_attrKind_503_);
lean_dec(v_doc_x3f_501_);
v___x_1520_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__82, &l_Lean_Elab_Command_elabElabRulesAux___closed__82_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__82);
v___x_1521_ = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v___x_1520_, v_a_508_, v_a_509_);
v_a_1522_ = lean_ctor_get(v___x_1521_, 0);
v_isSharedCheck_1529_ = !lean_is_exclusive(v___x_1521_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1524_ = v___x_1521_;
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_a_1522_);
lean_dec(v___x_1521_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1527_; 
if (v_isShared_1525_ == 0)
{
v___x_1527_ = v___x_1524_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v_a_1522_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
return v___x_1527_;
}
}
}
}
v___jp_518_:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_inc_ref_n(v___y_530_, 4);
v___x_532_ = l_Array_append___redArg(v___y_530_, v___y_531_);
lean_dec_ref(v___y_531_);
lean_inc_n(v___y_519_, 10);
lean_inc_n(v___y_528_, 35);
v___x_533_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_533_, 0, v___y_528_);
lean_ctor_set(v___x_533_, 1, v___y_519_);
lean_ctor_set(v___x_533_, 2, v___x_532_);
v___x_534_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_535_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_536_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_527_, 11);
v___x_537_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_536_);
v___x_538_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_539_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_539_, 0, v___y_528_);
lean_ctor_set(v___x_539_, 1, v___x_538_);
v___x_540_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_541_ = l_Lean_Syntax_SepArray_ofElems(v___x_540_, v___y_529_);
lean_dec_ref(v___y_529_);
v___x_542_ = l_Array_append___redArg(v___y_530_, v___x_541_);
lean_dec_ref(v___x_541_);
v___x_543_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_543_, 0, v___y_528_);
lean_ctor_set(v___x_543_, 1, v___y_519_);
lean_ctor_set(v___x_543_, 2, v___x_542_);
v___x_544_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_545_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_545_, 0, v___y_528_);
lean_ctor_set(v___x_545_, 1, v___x_544_);
v___x_546_ = l_Lean_Syntax_node3(v___y_528_, v___x_537_, v___x_539_, v___x_543_, v___x_545_);
v___x_547_ = l_Lean_Syntax_node1(v___y_528_, v___y_519_, v___x_546_);
lean_inc_ref(v___y_523_);
v___x_548_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_548_, 0, v___y_528_);
lean_ctor_set(v___x_548_, 1, v___y_523_);
v___x_549_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_550_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_521_, 3);
lean_inc_n(v___y_520_, 3);
v___x_551_ = l_Lean_addMacroScope(v___y_520_, v___x_550_, v___y_521_);
v___x_552_ = lean_box(0);
v___x_553_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_553_, 0, v___y_528_);
lean_ctor_set(v___x_553_, 1, v___x_549_);
lean_ctor_set(v___x_553_, 2, v___x_551_);
lean_ctor_set(v___x_553_, 3, v___x_552_);
v___x_554_ = l_Lean_mkIdent(v_k_504_);
v___x_555_ = l_Lean_Syntax_node2(v___y_528_, v___y_519_, v___x_553_, v___x_554_);
v___x_556_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_557_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_557_, 0, v___y_528_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
v___x_558_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__9, &l_Lean_Elab_Command_elabElabRulesAux___closed__9_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__9);
v___x_559_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__10));
v___x_560_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__11));
lean_inc_ref_n(v___y_522_, 2);
v___x_561_ = l_Lean_Name_mkStr4(v___y_527_, v___y_522_, v___x_559_, v___x_560_);
lean_inc(v___x_561_);
v___x_562_ = l_Lean_addMacroScope(v___y_520_, v___x_561_, v___y_521_);
v___x_563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_561_);
lean_ctor_set(v___x_563_, 1, v___x_552_);
v___x_564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
lean_ctor_set(v___x_564_, 1, v___x_552_);
v___x_565_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_565_, 0, v___y_528_);
lean_ctor_set(v___x_565_, 1, v___x_558_);
lean_ctor_set(v___x_565_, 2, v___x_562_);
lean_ctor_set(v___x_565_, 3, v___x_564_);
v___x_566_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_567_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_567_, 0, v___y_528_);
lean_ctor_set(v___x_567_, 1, v___x_566_);
v___x_568_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_569_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_568_);
v___x_570_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_570_, 0, v___y_528_);
lean_ctor_set(v___x_570_, 1, v___x_568_);
v___x_571_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_572_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_571_);
v___x_573_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_574_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_575_ = l_Lean_addMacroScope(v___y_520_, v___x_574_, v___y_521_);
v___x_576_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_576_, 0, v___y_528_);
lean_ctor_set(v___x_576_, 1, v___x_573_);
lean_ctor_set(v___x_576_, 2, v___x_575_);
lean_ctor_set(v___x_576_, 3, v___x_552_);
lean_inc_ref(v___x_576_);
v___x_577_ = l_Lean_Syntax_node2(v___y_528_, v___y_519_, v___x_576_, v___y_524_);
v___x_578_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_578_, 0, v___y_528_);
lean_ctor_set(v___x_578_, 1, v___y_519_);
lean_ctor_set(v___x_578_, 2, v___y_530_);
v___x_579_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_580_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_580_, 0, v___y_528_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
v___x_581_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_582_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_581_);
v___x_583_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_583_, 0, v___y_528_);
lean_ctor_set(v___x_583_, 1, v___x_581_);
v___x_584_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_585_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_584_);
lean_inc_ref_n(v___x_578_, 3);
v___x_586_ = l_Lean_Syntax_node2(v___y_528_, v___x_585_, v___x_578_, v___x_576_);
v___x_587_ = l_Lean_Syntax_node1(v___y_528_, v___y_519_, v___x_586_);
v___x_588_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_589_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_589_, 0, v___y_528_);
lean_ctor_set(v___x_589_, 1, v___x_588_);
v___x_590_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_591_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_590_);
v___x_592_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_593_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_592_);
v___x_594_ = l_Array_append___redArg(v___y_530_, v_a_514_);
lean_dec(v_a_514_);
v___x_595_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_596_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_596_, 0, v___y_528_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
v___x_597_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_598_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_597_);
v___x_599_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_600_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_600_, 0, v___y_528_);
lean_ctor_set(v___x_600_, 1, v___x_599_);
v___x_601_ = l_Lean_Syntax_node1(v___y_528_, v___x_598_, v___x_600_);
v___x_602_ = l_Lean_Syntax_node1(v___y_528_, v___y_519_, v___x_601_);
v___x_603_ = l_Lean_Syntax_node1(v___y_528_, v___y_519_, v___x_602_);
v___x_604_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_605_ = l_Lean_Name_mkStr4(v___y_527_, v___x_534_, v___x_535_, v___x_604_);
v___x_606_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_607_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_607_, 0, v___y_528_);
lean_ctor_set(v___x_607_, 1, v___x_606_);
v___x_608_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_609_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_610_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_611_ = l_Lean_addMacroScope(v___y_520_, v___x_610_, v___y_521_);
v___x_612_ = l_Lean_Name_mkStr3(v___y_527_, v___y_522_, v___x_608_);
v___x_613_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
lean_ctor_set(v___x_613_, 1, v___x_552_);
v___x_614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
lean_ctor_set(v___x_614_, 1, v___x_552_);
v___x_615_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_615_, 0, v___y_528_);
lean_ctor_set(v___x_615_, 1, v___x_609_);
lean_ctor_set(v___x_615_, 2, v___x_611_);
lean_ctor_set(v___x_615_, 3, v___x_614_);
v___x_616_ = l_Lean_Syntax_node2(v___y_528_, v___x_605_, v___x_607_, v___x_615_);
lean_inc_ref(v___x_580_);
v___x_617_ = l_Lean_Syntax_node4(v___y_528_, v___x_593_, v___x_596_, v___x_603_, v___x_580_, v___x_616_);
v___x_618_ = lean_array_push(v___x_594_, v___x_617_);
v___x_619_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_619_, 0, v___y_528_);
lean_ctor_set(v___x_619_, 1, v___y_519_);
lean_ctor_set(v___x_619_, 2, v___x_618_);
v___x_620_ = l_Lean_Syntax_node1(v___y_528_, v___x_591_, v___x_619_);
v___x_621_ = l_Lean_Syntax_node6(v___y_528_, v___x_582_, v___x_583_, v___x_578_, v___x_578_, v___x_587_, v___x_589_, v___x_620_);
v___x_622_ = l_Lean_Syntax_node4(v___y_528_, v___x_572_, v___x_577_, v___x_578_, v___x_580_, v___x_621_);
v___x_623_ = l_Lean_Syntax_node2(v___y_528_, v___x_569_, v___x_570_, v___x_622_);
v___x_624_ = lean_unsigned_to_nat(9u);
v___x_625_ = lean_mk_empty_array_with_capacity(v___x_624_);
v___x_626_ = lean_array_push(v___x_625_, v___x_533_);
v___x_627_ = lean_array_push(v___x_626_, v___x_547_);
v___x_628_ = lean_array_push(v___x_627_, v___y_525_);
v___x_629_ = lean_array_push(v___x_628_, v___x_548_);
v___x_630_ = lean_array_push(v___x_629_, v___x_555_);
v___x_631_ = lean_array_push(v___x_630_, v___x_557_);
v___x_632_ = lean_array_push(v___x_631_, v___x_565_);
v___x_633_ = lean_array_push(v___x_632_, v___x_567_);
v___x_634_ = lean_array_push(v___x_633_, v___x_623_);
lean_inc(v___y_526_);
v___x_635_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_635_, 0, v___y_528_);
lean_ctor_set(v___x_635_, 1, v___y_526_);
lean_ctor_set(v___x_635_, 2, v___x_634_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 0, v___x_635_);
v___x_637_ = v___x_516_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
v___jp_639_:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_646_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_647_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_648_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_649_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_650_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_651_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_501_) == 1)
{
lean_object* v_val_652_; lean_object* v___x_653_; 
v_val_652_ = lean_ctor_get(v_doc_x3f_501_, 0);
lean_inc(v_val_652_);
lean_dec_ref_known(v_doc_x3f_501_, 1);
v___x_653_ = l_Array_mkArray1___redArg(v_val_652_);
v___y_519_ = v___x_650_;
v___y_520_ = v_a_645_;
v___y_521_ = v___y_640_;
v___y_522_ = v___x_647_;
v___y_523_ = v___x_648_;
v___y_524_ = v___y_643_;
v___y_525_ = v___y_644_;
v___y_526_ = v___x_649_;
v___y_527_ = v___x_646_;
v___y_528_ = v___y_641_;
v___y_529_ = v___y_642_;
v___y_530_ = v___x_651_;
v___y_531_ = v___x_653_;
goto v___jp_518_;
}
else
{
lean_object* v___x_654_; 
lean_dec(v_doc_x3f_501_);
v___x_654_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_519_ = v___x_650_;
v___y_520_ = v_a_645_;
v___y_521_ = v___y_640_;
v___y_522_ = v___x_647_;
v___y_523_ = v___x_648_;
v___y_524_ = v___y_643_;
v___y_525_ = v___y_644_;
v___y_526_ = v___x_649_;
v___y_527_ = v___x_646_;
v___y_528_ = v___y_641_;
v___y_529_ = v___y_642_;
v___y_530_ = v___x_651_;
v___y_531_ = v___x_654_;
goto v___jp_518_;
}
}
v___jp_655_:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
lean_inc_ref_n(v___y_661_, 4);
v___x_669_ = l_Array_append___redArg(v___y_661_, v___y_668_);
lean_dec_ref(v___y_668_);
lean_inc_n(v___y_666_, 12);
lean_inc_n(v___y_665_, 42);
v___x_670_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_670_, 0, v___y_665_);
lean_ctor_set(v___x_670_, 1, v___y_666_);
lean_ctor_set(v___x_670_, 2, v___x_669_);
v___x_671_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_672_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_673_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_662_, 13);
v___x_674_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_673_);
v___x_675_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_676_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_676_, 0, v___y_665_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
v___x_677_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_678_ = l_Lean_Syntax_SepArray_ofElems(v___x_677_, v___y_658_);
lean_dec_ref(v___y_658_);
v___x_679_ = l_Array_append___redArg(v___y_661_, v___x_678_);
lean_dec_ref(v___x_678_);
v___x_680_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_680_, 0, v___y_665_);
lean_ctor_set(v___x_680_, 1, v___y_666_);
lean_ctor_set(v___x_680_, 2, v___x_679_);
v___x_681_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_682_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_682_, 0, v___y_665_);
lean_ctor_set(v___x_682_, 1, v___x_681_);
v___x_683_ = l_Lean_Syntax_node3(v___y_665_, v___x_674_, v___x_676_, v___x_680_, v___x_682_);
v___x_684_ = l_Lean_Syntax_node1(v___y_665_, v___y_666_, v___x_683_);
lean_inc_ref(v___y_657_);
v___x_685_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_685_, 0, v___y_665_);
lean_ctor_set(v___x_685_, 1, v___y_657_);
v___x_686_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_687_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_664_, 5);
lean_inc_n(v___y_663_, 5);
v___x_688_ = l_Lean_addMacroScope(v___y_663_, v___x_687_, v___y_664_);
v___x_689_ = lean_box(0);
v___x_690_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_690_, 0, v___y_665_);
lean_ctor_set(v___x_690_, 1, v___x_686_);
lean_ctor_set(v___x_690_, 2, v___x_688_);
lean_ctor_set(v___x_690_, 3, v___x_689_);
v___x_691_ = l_Lean_mkIdent(v_k_504_);
v___x_692_ = l_Lean_Syntax_node2(v___y_665_, v___y_666_, v___x_690_, v___x_691_);
v___x_693_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_694_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_694_, 0, v___y_665_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
v___x_695_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__39, &l_Lean_Elab_Command_elabElabRulesAux___closed__39_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__39);
v___x_696_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__40));
lean_inc_ref_n(v___y_667_, 3);
v___x_697_ = l_Lean_Name_mkStr4(v___y_662_, v___y_667_, v___x_672_, v___x_696_);
lean_inc(v___x_697_);
v___x_698_ = l_Lean_addMacroScope(v___y_663_, v___x_697_, v___y_664_);
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_697_);
lean_ctor_set(v___x_699_, 1, v___x_689_);
v___x_700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
lean_ctor_set(v___x_700_, 1, v___x_689_);
v___x_701_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_701_, 0, v___y_665_);
lean_ctor_set(v___x_701_, 1, v___x_695_);
lean_ctor_set(v___x_701_, 2, v___x_698_);
lean_ctor_set(v___x_701_, 3, v___x_700_);
v___x_702_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_703_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_703_, 0, v___y_665_);
lean_ctor_set(v___x_703_, 1, v___x_702_);
v___x_704_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_705_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_704_);
v___x_706_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_706_, 0, v___y_665_);
lean_ctor_set(v___x_706_, 1, v___x_704_);
v___x_707_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_708_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_707_);
v___x_709_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_710_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_711_ = l_Lean_addMacroScope(v___y_663_, v___x_710_, v___y_664_);
v___x_712_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_712_, 0, v___y_665_);
lean_ctor_set(v___x_712_, 1, v___x_709_);
lean_ctor_set(v___x_712_, 2, v___x_711_);
lean_ctor_set(v___x_712_, 3, v___x_689_);
v___x_713_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__42, &l_Lean_Elab_Command_elabElabRulesAux___closed__42_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__42);
v___x_714_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__43));
v___x_715_ = l_Lean_addMacroScope(v___y_663_, v___x_714_, v___y_664_);
v___x_716_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_716_, 0, v___y_665_);
lean_ctor_set(v___x_716_, 1, v___x_713_);
lean_ctor_set(v___x_716_, 2, v___x_715_);
lean_ctor_set(v___x_716_, 3, v___x_689_);
lean_inc_ref(v___x_716_);
lean_inc_ref(v___x_712_);
v___x_717_ = l_Lean_Syntax_node2(v___y_665_, v___y_666_, v___x_712_, v___x_716_);
v___x_718_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_718_, 0, v___y_665_);
lean_ctor_set(v___x_718_, 1, v___y_666_);
lean_ctor_set(v___x_718_, 2, v___y_661_);
v___x_719_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_720_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_720_, 0, v___y_665_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v___x_721_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__44));
v___x_722_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_721_);
v___x_723_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__46, &l_Lean_Elab_Command_elabElabRulesAux___closed__46_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__46);
v___x_724_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__47));
v___x_725_ = l_Lean_Name_mkStr4(v___y_662_, v___y_667_, v___x_672_, v___x_724_);
lean_inc(v___x_725_);
v___x_726_ = l_Lean_addMacroScope(v___y_663_, v___x_725_, v___y_664_);
v___x_727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_727_, 0, v___x_725_);
lean_ctor_set(v___x_727_, 1, v___x_689_);
v___x_728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
lean_ctor_set(v___x_728_, 1, v___x_689_);
v___x_729_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_729_, 0, v___y_665_);
lean_ctor_set(v___x_729_, 1, v___x_723_);
lean_ctor_set(v___x_729_, 2, v___x_726_);
lean_ctor_set(v___x_729_, 3, v___x_728_);
v___x_730_ = l_Lean_Syntax_node1(v___y_665_, v___y_666_, v___y_659_);
v___x_731_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_732_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_731_);
v___x_733_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_733_, 0, v___y_665_);
lean_ctor_set(v___x_733_, 1, v___x_731_);
v___x_734_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_735_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_734_);
lean_inc_ref_n(v___x_718_, 4);
v___x_736_ = l_Lean_Syntax_node2(v___y_665_, v___x_735_, v___x_718_, v___x_712_);
v___x_737_ = l_Lean_Syntax_node1(v___y_665_, v___y_666_, v___x_736_);
v___x_738_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_739_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_739_, 0, v___y_665_);
lean_ctor_set(v___x_739_, 1, v___x_738_);
v___x_740_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_741_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_740_);
v___x_742_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_743_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_742_);
v___x_744_ = l_Array_append___redArg(v___y_661_, v_a_514_);
lean_dec(v_a_514_);
v___x_745_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_746_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_746_, 0, v___y_665_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
v___x_747_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_748_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_747_);
v___x_749_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_750_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_750_, 0, v___y_665_);
lean_ctor_set(v___x_750_, 1, v___x_749_);
v___x_751_ = l_Lean_Syntax_node1(v___y_665_, v___x_748_, v___x_750_);
v___x_752_ = l_Lean_Syntax_node1(v___y_665_, v___y_666_, v___x_751_);
v___x_753_ = l_Lean_Syntax_node1(v___y_665_, v___y_666_, v___x_752_);
v___x_754_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_755_ = l_Lean_Name_mkStr4(v___y_662_, v___x_671_, v___x_672_, v___x_754_);
v___x_756_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_757_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_757_, 0, v___y_665_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v___x_758_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_759_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_760_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_761_ = l_Lean_addMacroScope(v___y_663_, v___x_760_, v___y_664_);
v___x_762_ = l_Lean_Name_mkStr3(v___y_662_, v___y_667_, v___x_758_);
v___x_763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_763_, 0, v___x_762_);
lean_ctor_set(v___x_763_, 1, v___x_689_);
v___x_764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v___x_689_);
v___x_765_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_765_, 0, v___y_665_);
lean_ctor_set(v___x_765_, 1, v___x_759_);
lean_ctor_set(v___x_765_, 2, v___x_761_);
lean_ctor_set(v___x_765_, 3, v___x_764_);
v___x_766_ = l_Lean_Syntax_node2(v___y_665_, v___x_755_, v___x_757_, v___x_765_);
lean_inc_ref_n(v___x_720_, 2);
v___x_767_ = l_Lean_Syntax_node4(v___y_665_, v___x_743_, v___x_746_, v___x_753_, v___x_720_, v___x_766_);
v___x_768_ = lean_array_push(v___x_744_, v___x_767_);
v___x_769_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_769_, 0, v___y_665_);
lean_ctor_set(v___x_769_, 1, v___y_666_);
lean_ctor_set(v___x_769_, 2, v___x_768_);
v___x_770_ = l_Lean_Syntax_node1(v___y_665_, v___x_741_, v___x_769_);
v___x_771_ = l_Lean_Syntax_node6(v___y_665_, v___x_732_, v___x_733_, v___x_718_, v___x_718_, v___x_737_, v___x_739_, v___x_770_);
lean_inc(v___x_708_);
v___x_772_ = l_Lean_Syntax_node4(v___y_665_, v___x_708_, v___x_730_, v___x_718_, v___x_720_, v___x_771_);
lean_inc_ref(v___x_706_);
lean_inc(v___x_705_);
v___x_773_ = l_Lean_Syntax_node2(v___y_665_, v___x_705_, v___x_706_, v___x_772_);
v___x_774_ = l_Lean_Syntax_node2(v___y_665_, v___y_666_, v___x_716_, v___x_773_);
v___x_775_ = l_Lean_Syntax_node2(v___y_665_, v___x_722_, v___x_729_, v___x_774_);
v___x_776_ = l_Lean_Syntax_node4(v___y_665_, v___x_708_, v___x_717_, v___x_718_, v___x_720_, v___x_775_);
v___x_777_ = l_Lean_Syntax_node2(v___y_665_, v___x_705_, v___x_706_, v___x_776_);
v___x_778_ = lean_unsigned_to_nat(9u);
v___x_779_ = lean_mk_empty_array_with_capacity(v___x_778_);
v___x_780_ = lean_array_push(v___x_779_, v___x_670_);
v___x_781_ = lean_array_push(v___x_780_, v___x_684_);
v___x_782_ = lean_array_push(v___x_781_, v___y_660_);
v___x_783_ = lean_array_push(v___x_782_, v___x_685_);
v___x_784_ = lean_array_push(v___x_783_, v___x_692_);
v___x_785_ = lean_array_push(v___x_784_, v___x_694_);
v___x_786_ = lean_array_push(v___x_785_, v___x_701_);
v___x_787_ = lean_array_push(v___x_786_, v___x_703_);
v___x_788_ = lean_array_push(v___x_787_, v___x_777_);
lean_inc(v___y_656_);
v___x_789_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_789_, 0, v___y_665_);
lean_ctor_set(v___x_789_, 1, v___y_656_);
lean_ctor_set(v___x_789_, 2, v___x_788_);
v___x_790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_790_, 0, v___x_789_);
return v___x_790_;
}
v___jp_791_:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_798_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_799_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_800_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_801_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_802_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_803_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_501_) == 1)
{
lean_object* v_val_804_; lean_object* v___x_805_; 
v_val_804_ = lean_ctor_get(v_doc_x3f_501_, 0);
lean_inc(v_val_804_);
lean_dec_ref_known(v_doc_x3f_501_, 1);
v___x_805_ = l_Array_mkArray1___redArg(v_val_804_);
v___y_656_ = v___x_801_;
v___y_657_ = v___x_800_;
v___y_658_ = v___y_793_;
v___y_659_ = v___y_795_;
v___y_660_ = v___y_796_;
v___y_661_ = v___x_803_;
v___y_662_ = v___x_798_;
v___y_663_ = v_a_797_;
v___y_664_ = v___y_792_;
v___y_665_ = v___y_794_;
v___y_666_ = v___x_802_;
v___y_667_ = v___x_799_;
v___y_668_ = v___x_805_;
goto v___jp_655_;
}
else
{
lean_object* v___x_806_; 
lean_dec(v_doc_x3f_501_);
v___x_806_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_656_ = v___x_801_;
v___y_657_ = v___x_800_;
v___y_658_ = v___y_793_;
v___y_659_ = v___y_795_;
v___y_660_ = v___y_796_;
v___y_661_ = v___x_803_;
v___y_662_ = v___x_798_;
v___y_663_ = v_a_797_;
v___y_664_ = v___y_792_;
v___y_665_ = v___y_794_;
v___y_666_ = v___x_802_;
v___y_667_ = v___x_799_;
v___y_668_ = v___x_806_;
goto v___jp_655_;
}
}
v___jp_807_:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
lean_inc_ref_n(v___y_808_, 3);
v___x_820_ = l_Array_append___redArg(v___y_808_, v___y_819_);
lean_dec_ref(v___y_819_);
lean_inc_n(v___y_818_, 7);
lean_inc_n(v___y_812_, 26);
v___x_821_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_821_, 0, v___y_812_);
lean_ctor_set(v___x_821_, 1, v___y_818_);
lean_ctor_set(v___x_821_, 2, v___x_820_);
v___x_822_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_823_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_824_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_811_, 8);
v___x_825_ = l_Lean_Name_mkStr4(v___y_811_, v___x_822_, v___x_823_, v___x_824_);
v___x_826_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_827_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_827_, 0, v___y_812_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_829_ = l_Lean_Syntax_SepArray_ofElems(v___x_828_, v___y_815_);
lean_dec_ref(v___y_815_);
v___x_830_ = l_Array_append___redArg(v___y_808_, v___x_829_);
lean_dec_ref(v___x_829_);
v___x_831_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_831_, 0, v___y_812_);
lean_ctor_set(v___x_831_, 1, v___y_818_);
lean_ctor_set(v___x_831_, 2, v___x_830_);
v___x_832_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_833_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_833_, 0, v___y_812_);
lean_ctor_set(v___x_833_, 1, v___x_832_);
v___x_834_ = l_Lean_Syntax_node3(v___y_812_, v___x_825_, v___x_827_, v___x_831_, v___x_833_);
v___x_835_ = l_Lean_Syntax_node1(v___y_812_, v___y_818_, v___x_834_);
lean_inc_ref(v___y_816_);
v___x_836_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_836_, 0, v___y_812_);
lean_ctor_set(v___x_836_, 1, v___y_816_);
v___x_837_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_838_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_809_, 2);
lean_inc_n(v___y_814_, 2);
v___x_839_ = l_Lean_addMacroScope(v___y_814_, v___x_838_, v___y_809_);
v___x_840_ = lean_box(0);
v___x_841_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_841_, 0, v___y_812_);
lean_ctor_set(v___x_841_, 1, v___x_837_);
lean_ctor_set(v___x_841_, 2, v___x_839_);
lean_ctor_set(v___x_841_, 3, v___x_840_);
v___x_842_ = l_Lean_mkIdent(v_k_504_);
v___x_843_ = l_Lean_Syntax_node2(v___y_812_, v___y_818_, v___x_841_, v___x_842_);
v___x_844_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_845_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_845_, 0, v___y_812_);
lean_ctor_set(v___x_845_, 1, v___x_844_);
v___x_846_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__49, &l_Lean_Elab_Command_elabElabRulesAux___closed__49_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__49);
v___x_847_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__50));
lean_inc_ref_n(v___y_813_, 2);
v___x_848_ = l_Lean_Name_mkStr4(v___y_811_, v___y_813_, v___x_847_, v___x_847_);
lean_inc(v___x_848_);
v___x_849_ = l_Lean_addMacroScope(v___y_814_, v___x_848_, v___y_809_);
v___x_850_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_840_);
v___x_851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v___x_840_);
v___x_852_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_852_, 0, v___y_812_);
lean_ctor_set(v___x_852_, 1, v___x_846_);
lean_ctor_set(v___x_852_, 2, v___x_849_);
lean_ctor_set(v___x_852_, 3, v___x_851_);
v___x_853_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_854_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_854_, 0, v___y_812_);
lean_ctor_set(v___x_854_, 1, v___x_853_);
v___x_855_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_856_ = l_Lean_Name_mkStr4(v___y_811_, v___x_822_, v___x_823_, v___x_855_);
v___x_857_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_857_, 0, v___y_812_);
lean_ctor_set(v___x_857_, 1, v___x_855_);
v___x_858_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_859_ = l_Lean_Name_mkStr4(v___y_811_, v___x_822_, v___x_823_, v___x_858_);
v___x_860_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_861_ = l_Lean_Name_mkStr4(v___y_811_, v___x_822_, v___x_823_, v___x_860_);
v___x_862_ = l_Array_append___redArg(v___y_808_, v_a_514_);
lean_dec(v_a_514_);
v___x_863_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_864_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_864_, 0, v___y_812_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
v___x_865_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_866_ = l_Lean_Name_mkStr4(v___y_811_, v___x_822_, v___x_823_, v___x_865_);
v___x_867_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_868_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_868_, 0, v___y_812_);
lean_ctor_set(v___x_868_, 1, v___x_867_);
v___x_869_ = l_Lean_Syntax_node1(v___y_812_, v___x_866_, v___x_868_);
v___x_870_ = l_Lean_Syntax_node1(v___y_812_, v___y_818_, v___x_869_);
v___x_871_ = l_Lean_Syntax_node1(v___y_812_, v___y_818_, v___x_870_);
v___x_872_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_873_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_873_, 0, v___y_812_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_875_ = l_Lean_Name_mkStr4(v___y_811_, v___x_822_, v___x_823_, v___x_874_);
v___x_876_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_877_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_877_, 0, v___y_812_);
lean_ctor_set(v___x_877_, 1, v___x_876_);
v___x_878_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_879_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_880_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_881_ = l_Lean_addMacroScope(v___y_814_, v___x_880_, v___y_809_);
v___x_882_ = l_Lean_Name_mkStr3(v___y_811_, v___y_813_, v___x_878_);
v___x_883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_882_);
lean_ctor_set(v___x_883_, 1, v___x_840_);
v___x_884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_884_, 0, v___x_883_);
lean_ctor_set(v___x_884_, 1, v___x_840_);
v___x_885_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_885_, 0, v___y_812_);
lean_ctor_set(v___x_885_, 1, v___x_879_);
lean_ctor_set(v___x_885_, 2, v___x_881_);
lean_ctor_set(v___x_885_, 3, v___x_884_);
v___x_886_ = l_Lean_Syntax_node2(v___y_812_, v___x_875_, v___x_877_, v___x_885_);
v___x_887_ = l_Lean_Syntax_node4(v___y_812_, v___x_861_, v___x_864_, v___x_871_, v___x_873_, v___x_886_);
v___x_888_ = lean_array_push(v___x_862_, v___x_887_);
v___x_889_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_889_, 0, v___y_812_);
lean_ctor_set(v___x_889_, 1, v___y_818_);
lean_ctor_set(v___x_889_, 2, v___x_888_);
v___x_890_ = l_Lean_Syntax_node1(v___y_812_, v___x_859_, v___x_889_);
v___x_891_ = l_Lean_Syntax_node2(v___y_812_, v___x_856_, v___x_857_, v___x_890_);
v___x_892_ = lean_unsigned_to_nat(9u);
v___x_893_ = lean_mk_empty_array_with_capacity(v___x_892_);
v___x_894_ = lean_array_push(v___x_893_, v___x_821_);
v___x_895_ = lean_array_push(v___x_894_, v___x_835_);
v___x_896_ = lean_array_push(v___x_895_, v___y_817_);
v___x_897_ = lean_array_push(v___x_896_, v___x_836_);
v___x_898_ = lean_array_push(v___x_897_, v___x_843_);
v___x_899_ = lean_array_push(v___x_898_, v___x_845_);
v___x_900_ = lean_array_push(v___x_899_, v___x_852_);
v___x_901_ = lean_array_push(v___x_900_, v___x_854_);
v___x_902_ = lean_array_push(v___x_901_, v___x_891_);
lean_inc(v___y_810_);
v___x_903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_903_, 0, v___y_812_);
lean_ctor_set(v___x_903_, 1, v___y_810_);
lean_ctor_set(v___x_903_, 2, v___x_902_);
v___x_904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
return v___x_904_;
}
v___jp_905_:
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_911_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_912_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_913_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_914_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_915_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_916_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_501_) == 1)
{
lean_object* v_val_917_; lean_object* v___x_918_; 
v_val_917_ = lean_ctor_get(v_doc_x3f_501_, 0);
lean_inc(v_val_917_);
lean_dec_ref_known(v_doc_x3f_501_, 1);
v___x_918_ = l_Array_mkArray1___redArg(v_val_917_);
v___y_808_ = v___x_916_;
v___y_809_ = v___y_906_;
v___y_810_ = v___x_914_;
v___y_811_ = v___x_911_;
v___y_812_ = v___y_907_;
v___y_813_ = v___x_912_;
v___y_814_ = v_a_910_;
v___y_815_ = v___y_908_;
v___y_816_ = v___x_913_;
v___y_817_ = v___y_909_;
v___y_818_ = v___x_915_;
v___y_819_ = v___x_918_;
goto v___jp_807_;
}
else
{
lean_object* v___x_919_; 
lean_dec(v_doc_x3f_501_);
v___x_919_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_808_ = v___x_916_;
v___y_809_ = v___y_906_;
v___y_810_ = v___x_914_;
v___y_811_ = v___x_911_;
v___y_812_ = v___y_907_;
v___y_813_ = v___x_912_;
v___y_814_ = v_a_910_;
v___y_815_ = v___y_908_;
v___y_816_ = v___x_913_;
v___y_817_ = v___y_909_;
v___y_818_ = v___x_915_;
v___y_819_ = v___x_919_;
goto v___jp_807_;
}
}
v___jp_920_:
{
lean_object* v___x_926_; 
lean_inc(v___y_924_);
lean_inc(v_k_504_);
v___x_926_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_504_, v_attrKind_503_, v_attrs_x3f_502_, v___y_924_, v___y_921_, v___y_923_);
if (lean_ptr_tag(v___x_926_) == 0)
{
lean_object* v_a_927_; lean_object* v___x_928_; 
v_a_927_ = lean_ctor_get(v___x_926_, 0);
lean_inc(v_a_927_);
lean_dec_ref_known(v___x_926_, 1);
v___x_928_ = l_Lean_Elab_Command_getRef___redArg(v___y_921_);
if (lean_ptr_tag(v___x_928_) == 0)
{
lean_object* v_a_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v_a_929_ = lean_ctor_get(v___x_928_, 0);
lean_inc(v_a_929_);
lean_dec_ref_known(v___x_928_, 1);
v___x_930_ = l_Lean_SourceInfo_fromRef(v_a_929_, v___y_925_);
lean_dec(v_a_929_);
v___x_931_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_921_);
if (lean_ptr_tag(v___x_931_) == 0)
{
lean_object* v_quotContext_x3f_932_; 
v_quotContext_x3f_932_ = lean_ctor_get(v___y_921_, 5);
if (!lean_is_scalar(v_quotContext_x3f_932_))
{
lean_object* v_a_936_; lean_object* v_val_937_; 
v_a_936_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___x_931_, 1);
v_val_937_ = lean_ctor_get(v_quotContext_x3f_932_, 0);
lean_inc(v_val_937_);
v___y_906_ = v_a_936_;
v___y_907_ = v___x_930_;
v___y_908_ = v_a_927_;
v___y_909_ = v___y_922_;
v_a_910_ = v_val_937_;
goto v___jp_905_;
}
else
{
lean_object* v_a_933_; lean_object* v___x_934_; lean_object* v_a_935_; 
v_a_933_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_933_);
lean_dec_ref_known(v___x_931_, 1);
v___x_934_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_923_);
v_a_935_ = lean_ctor_get(v___x_934_, 0);
lean_inc(v_a_935_);
lean_dec_ref(v___x_934_);
v___y_906_ = v_a_933_;
v___y_907_ = v___x_930_;
v___y_908_ = v_a_927_;
v___y_909_ = v___y_922_;
v_a_910_ = v_a_935_;
goto v___jp_905_;
}
}
else
{
lean_object* v_a_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_945_; 
lean_dec(v___x_930_);
lean_dec(v_a_927_);
lean_dec(v___y_922_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_938_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_945_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_945_ == 0)
{
v___x_940_ = v___x_931_;
v_isShared_941_ = v_isSharedCheck_945_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_a_938_);
lean_dec(v___x_931_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_945_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v___x_943_; 
if (v_isShared_941_ == 0)
{
v___x_943_ = v___x_940_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v_a_938_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
}
}
else
{
lean_dec(v_a_927_);
lean_dec(v___y_922_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
return v___x_928_;
}
}
else
{
lean_object* v_a_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_953_; 
lean_dec(v___y_922_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_946_ = lean_ctor_get(v___x_926_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_926_);
if (v_isSharedCheck_953_ == 0)
{
v___x_948_ = v___x_926_;
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_a_946_);
lean_dec(v___x_926_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_951_; 
if (v_isShared_949_ == 0)
{
v___x_951_ = v___x_948_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_a_946_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
}
}
}
v___jp_954_:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
lean_inc_ref_n(v___y_964_, 4);
v___x_967_ = l_Array_append___redArg(v___y_964_, v___y_966_);
lean_dec_ref(v___y_966_);
lean_inc_n(v___y_963_, 10);
lean_inc_n(v___y_958_, 36);
v___x_968_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_968_, 0, v___y_958_);
lean_ctor_set(v___x_968_, 1, v___y_963_);
lean_ctor_set(v___x_968_, 2, v___x_967_);
v___x_969_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_970_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_971_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_955_, 11);
v___x_972_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_971_);
v___x_973_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_974_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_974_, 0, v___y_958_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
v___x_975_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_976_ = l_Lean_Syntax_SepArray_ofElems(v___x_975_, v___y_962_);
lean_dec_ref(v___y_962_);
v___x_977_ = l_Array_append___redArg(v___y_964_, v___x_976_);
lean_dec_ref(v___x_976_);
v___x_978_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_978_, 0, v___y_958_);
lean_ctor_set(v___x_978_, 1, v___y_963_);
lean_ctor_set(v___x_978_, 2, v___x_977_);
v___x_979_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_980_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_980_, 0, v___y_958_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v___x_981_ = l_Lean_Syntax_node3(v___y_958_, v___x_972_, v___x_974_, v___x_978_, v___x_980_);
v___x_982_ = l_Lean_Syntax_node1(v___y_958_, v___y_963_, v___x_981_);
lean_inc_ref(v___y_957_);
v___x_983_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_983_, 0, v___y_958_);
lean_ctor_set(v___x_983_, 1, v___y_957_);
v___x_984_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_985_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_959_, 4);
lean_inc_n(v___y_961_, 4);
v___x_986_ = l_Lean_addMacroScope(v___y_961_, v___x_985_, v___y_959_);
v___x_987_ = lean_box(0);
v___x_988_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_988_, 0, v___y_958_);
lean_ctor_set(v___x_988_, 1, v___x_984_);
lean_ctor_set(v___x_988_, 2, v___x_986_);
lean_ctor_set(v___x_988_, 3, v___x_987_);
v___x_989_ = l_Lean_mkIdent(v_k_504_);
v___x_990_ = l_Lean_Syntax_node2(v___y_958_, v___y_963_, v___x_988_, v___x_989_);
v___x_991_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_992_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_992_, 0, v___y_958_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
v___x_993_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__9, &l_Lean_Elab_Command_elabElabRulesAux___closed__9_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__9);
v___x_994_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__10));
v___x_995_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__11));
lean_inc_ref_n(v___y_960_, 2);
v___x_996_ = l_Lean_Name_mkStr4(v___y_955_, v___y_960_, v___x_994_, v___x_995_);
lean_inc(v___x_996_);
v___x_997_ = l_Lean_addMacroScope(v___y_961_, v___x_996_, v___y_959_);
v___x_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_996_);
lean_ctor_set(v___x_998_, 1, v___x_987_);
v___x_999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_999_, 0, v___x_998_);
lean_ctor_set(v___x_999_, 1, v___x_987_);
v___x_1000_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1000_, 0, v___y_958_);
lean_ctor_set(v___x_1000_, 1, v___x_993_);
lean_ctor_set(v___x_1000_, 2, v___x_997_);
lean_ctor_set(v___x_1000_, 3, v___x_999_);
v___x_1001_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1002_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___y_958_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_1004_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1003_);
v___x_1005_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___y_958_);
lean_ctor_set(v___x_1005_, 1, v___x_1003_);
v___x_1006_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_1007_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1006_);
v___x_1008_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_1009_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_1010_ = l_Lean_addMacroScope(v___y_961_, v___x_1009_, v___y_959_);
v___x_1011_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1011_, 0, v___y_958_);
lean_ctor_set(v___x_1011_, 1, v___x_1008_);
lean_ctor_set(v___x_1011_, 2, v___x_1010_);
lean_ctor_set(v___x_1011_, 3, v___x_987_);
v___x_1012_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__52, &l_Lean_Elab_Command_elabElabRulesAux___closed__52_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__52);
v___x_1013_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__53));
v___x_1014_ = l_Lean_addMacroScope(v___y_961_, v___x_1013_, v___y_959_);
v___x_1015_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1015_, 0, v___y_958_);
lean_ctor_set(v___x_1015_, 1, v___x_1012_);
lean_ctor_set(v___x_1015_, 2, v___x_1014_);
lean_ctor_set(v___x_1015_, 3, v___x_987_);
lean_inc_ref(v___x_1011_);
v___x_1016_ = l_Lean_Syntax_node2(v___y_958_, v___y_963_, v___x_1011_, v___x_1015_);
v___x_1017_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1017_, 0, v___y_958_);
lean_ctor_set(v___x_1017_, 1, v___y_963_);
lean_ctor_set(v___x_1017_, 2, v___y_964_);
v___x_1018_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_1019_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___y_958_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
v___x_1020_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_1021_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1020_);
v___x_1022_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___y_958_);
lean_ctor_set(v___x_1022_, 1, v___x_1020_);
v___x_1023_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_1024_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1023_);
lean_inc_ref_n(v___x_1017_, 3);
v___x_1025_ = l_Lean_Syntax_node2(v___y_958_, v___x_1024_, v___x_1017_, v___x_1011_);
v___x_1026_ = l_Lean_Syntax_node1(v___y_958_, v___y_963_, v___x_1025_);
v___x_1027_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_1028_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___y_958_);
lean_ctor_set(v___x_1028_, 1, v___x_1027_);
v___x_1029_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_1030_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1029_);
v___x_1031_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_1032_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1031_);
v___x_1033_ = l_Array_append___redArg(v___y_964_, v_a_514_);
lean_dec(v_a_514_);
v___x_1034_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_1035_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___y_958_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v___x_1036_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_1037_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1036_);
v___x_1038_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_1039_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___y_958_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = l_Lean_Syntax_node1(v___y_958_, v___x_1037_, v___x_1039_);
v___x_1041_ = l_Lean_Syntax_node1(v___y_958_, v___y_963_, v___x_1040_);
v___x_1042_ = l_Lean_Syntax_node1(v___y_958_, v___y_963_, v___x_1041_);
v___x_1043_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_1044_ = l_Lean_Name_mkStr4(v___y_955_, v___x_969_, v___x_970_, v___x_1043_);
v___x_1045_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_1046_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1046_, 0, v___y_958_);
lean_ctor_set(v___x_1046_, 1, v___x_1045_);
v___x_1047_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_1048_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_1049_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_1050_ = l_Lean_addMacroScope(v___y_961_, v___x_1049_, v___y_959_);
v___x_1051_ = l_Lean_Name_mkStr3(v___y_955_, v___y_960_, v___x_1047_);
v___x_1052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
lean_ctor_set(v___x_1052_, 1, v___x_987_);
v___x_1053_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v___x_987_);
v___x_1054_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1054_, 0, v___y_958_);
lean_ctor_set(v___x_1054_, 1, v___x_1048_);
lean_ctor_set(v___x_1054_, 2, v___x_1050_);
lean_ctor_set(v___x_1054_, 3, v___x_1053_);
v___x_1055_ = l_Lean_Syntax_node2(v___y_958_, v___x_1044_, v___x_1046_, v___x_1054_);
lean_inc_ref(v___x_1019_);
v___x_1056_ = l_Lean_Syntax_node4(v___y_958_, v___x_1032_, v___x_1035_, v___x_1042_, v___x_1019_, v___x_1055_);
v___x_1057_ = lean_array_push(v___x_1033_, v___x_1056_);
v___x_1058_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1058_, 0, v___y_958_);
lean_ctor_set(v___x_1058_, 1, v___y_963_);
lean_ctor_set(v___x_1058_, 2, v___x_1057_);
v___x_1059_ = l_Lean_Syntax_node1(v___y_958_, v___x_1030_, v___x_1058_);
v___x_1060_ = l_Lean_Syntax_node6(v___y_958_, v___x_1021_, v___x_1022_, v___x_1017_, v___x_1017_, v___x_1026_, v___x_1028_, v___x_1059_);
v___x_1061_ = l_Lean_Syntax_node4(v___y_958_, v___x_1007_, v___x_1016_, v___x_1017_, v___x_1019_, v___x_1060_);
v___x_1062_ = l_Lean_Syntax_node2(v___y_958_, v___x_1004_, v___x_1005_, v___x_1061_);
v___x_1063_ = lean_unsigned_to_nat(9u);
v___x_1064_ = lean_mk_empty_array_with_capacity(v___x_1063_);
v___x_1065_ = lean_array_push(v___x_1064_, v___x_968_);
v___x_1066_ = lean_array_push(v___x_1065_, v___x_982_);
v___x_1067_ = lean_array_push(v___x_1066_, v___y_965_);
v___x_1068_ = lean_array_push(v___x_1067_, v___x_983_);
v___x_1069_ = lean_array_push(v___x_1068_, v___x_990_);
v___x_1070_ = lean_array_push(v___x_1069_, v___x_992_);
v___x_1071_ = lean_array_push(v___x_1070_, v___x_1000_);
v___x_1072_ = lean_array_push(v___x_1071_, v___x_1002_);
v___x_1073_ = lean_array_push(v___x_1072_, v___x_1062_);
lean_inc(v___y_956_);
v___x_1074_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1074_, 0, v___y_958_);
lean_ctor_set(v___x_1074_, 1, v___y_956_);
lean_ctor_set(v___x_1074_, 2, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1074_);
return v___x_1075_;
}
v___jp_1076_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1082_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1083_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_1084_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_1085_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_1086_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1087_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_501_) == 1)
{
lean_object* v_val_1088_; lean_object* v___x_1089_; 
v_val_1088_ = lean_ctor_get(v_doc_x3f_501_, 0);
lean_inc(v_val_1088_);
lean_dec_ref_known(v_doc_x3f_501_, 1);
v___x_1089_ = l_Array_mkArray1___redArg(v_val_1088_);
v___y_955_ = v___x_1082_;
v___y_956_ = v___x_1085_;
v___y_957_ = v___x_1084_;
v___y_958_ = v___y_1077_;
v___y_959_ = v___y_1078_;
v___y_960_ = v___x_1083_;
v___y_961_ = v_a_1081_;
v___y_962_ = v___y_1079_;
v___y_963_ = v___x_1086_;
v___y_964_ = v___x_1087_;
v___y_965_ = v___y_1080_;
v___y_966_ = v___x_1089_;
goto v___jp_954_;
}
else
{
lean_object* v___x_1090_; 
lean_dec(v_doc_x3f_501_);
v___x_1090_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_955_ = v___x_1082_;
v___y_956_ = v___x_1085_;
v___y_957_ = v___x_1084_;
v___y_958_ = v___y_1077_;
v___y_959_ = v___y_1078_;
v___y_960_ = v___x_1083_;
v___y_961_ = v_a_1081_;
v___y_962_ = v___y_1079_;
v___y_963_ = v___x_1086_;
v___y_964_ = v___x_1087_;
v___y_965_ = v___y_1080_;
v___y_966_ = v___x_1090_;
goto v___jp_954_;
}
}
v___jp_1091_:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
lean_inc_ref_n(v___y_1092_, 3);
v___x_1105_ = l_Array_append___redArg(v___y_1092_, v___y_1104_);
lean_dec_ref(v___y_1104_);
lean_inc_n(v___y_1102_, 7);
lean_inc_n(v___y_1101_, 26);
v___x_1106_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1106_, 0, v___y_1101_);
lean_ctor_set(v___x_1106_, 1, v___y_1102_);
lean_ctor_set(v___x_1106_, 2, v___x_1105_);
v___x_1107_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_1108_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1109_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_1097_, 8);
v___x_1110_ = l_Lean_Name_mkStr4(v___y_1097_, v___x_1107_, v___x_1108_, v___x_1109_);
v___x_1111_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_1112_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___y_1101_);
lean_ctor_set(v___x_1112_, 1, v___x_1111_);
v___x_1113_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_1114_ = l_Lean_Syntax_SepArray_ofElems(v___x_1113_, v___y_1096_);
lean_dec_ref(v___y_1096_);
v___x_1115_ = l_Array_append___redArg(v___y_1092_, v___x_1114_);
lean_dec_ref(v___x_1114_);
v___x_1116_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1116_, 0, v___y_1101_);
lean_ctor_set(v___x_1116_, 1, v___y_1102_);
lean_ctor_set(v___x_1116_, 2, v___x_1115_);
v___x_1117_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_1118_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1118_, 0, v___y_1101_);
lean_ctor_set(v___x_1118_, 1, v___x_1117_);
v___x_1119_ = l_Lean_Syntax_node3(v___y_1101_, v___x_1110_, v___x_1112_, v___x_1116_, v___x_1118_);
v___x_1120_ = l_Lean_Syntax_node1(v___y_1101_, v___y_1102_, v___x_1119_);
lean_inc_ref(v___y_1103_);
v___x_1121_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1121_, 0, v___y_1101_);
lean_ctor_set(v___x_1121_, 1, v___y_1103_);
v___x_1122_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_1123_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_1100_, 2);
lean_inc_n(v___y_1094_, 2);
v___x_1124_ = l_Lean_addMacroScope(v___y_1094_, v___x_1123_, v___y_1100_);
v___x_1125_ = lean_box(0);
v___x_1126_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1126_, 0, v___y_1101_);
lean_ctor_set(v___x_1126_, 1, v___x_1122_);
lean_ctor_set(v___x_1126_, 2, v___x_1124_);
lean_ctor_set(v___x_1126_, 3, v___x_1125_);
v___x_1127_ = l_Lean_mkIdent(v_k_504_);
v___x_1128_ = l_Lean_Syntax_node2(v___y_1101_, v___y_1102_, v___x_1126_, v___x_1127_);
v___x_1129_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_1130_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1130_, 0, v___y_1101_);
lean_ctor_set(v___x_1130_, 1, v___x_1129_);
v___x_1131_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__55, &l_Lean_Elab_Command_elabElabRulesAux___closed__55_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__55);
v___x_1132_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__56));
lean_inc_ref(v___y_1098_);
lean_inc_ref_n(v___y_1093_, 2);
v___x_1133_ = l_Lean_Name_mkStr4(v___y_1097_, v___y_1093_, v___y_1098_, v___x_1132_);
lean_inc(v___x_1133_);
v___x_1134_ = l_Lean_addMacroScope(v___y_1094_, v___x_1133_, v___y_1100_);
v___x_1135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1133_);
lean_ctor_set(v___x_1135_, 1, v___x_1125_);
v___x_1136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
lean_ctor_set(v___x_1136_, 1, v___x_1125_);
v___x_1137_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1137_, 0, v___y_1101_);
lean_ctor_set(v___x_1137_, 1, v___x_1131_);
lean_ctor_set(v___x_1137_, 2, v___x_1134_);
lean_ctor_set(v___x_1137_, 3, v___x_1136_);
v___x_1138_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1139_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1139_, 0, v___y_1101_);
lean_ctor_set(v___x_1139_, 1, v___x_1138_);
v___x_1140_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_1141_ = l_Lean_Name_mkStr4(v___y_1097_, v___x_1107_, v___x_1108_, v___x_1140_);
v___x_1142_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___y_1101_);
lean_ctor_set(v___x_1142_, 1, v___x_1140_);
v___x_1143_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_1144_ = l_Lean_Name_mkStr4(v___y_1097_, v___x_1107_, v___x_1108_, v___x_1143_);
v___x_1145_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_1146_ = l_Lean_Name_mkStr4(v___y_1097_, v___x_1107_, v___x_1108_, v___x_1145_);
v___x_1147_ = l_Array_append___redArg(v___y_1092_, v_a_514_);
lean_dec(v_a_514_);
v___x_1148_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_1149_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___y_1101_);
lean_ctor_set(v___x_1149_, 1, v___x_1148_);
v___x_1150_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_1151_ = l_Lean_Name_mkStr4(v___y_1097_, v___x_1107_, v___x_1108_, v___x_1150_);
v___x_1152_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_1153_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___y_1101_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
v___x_1154_ = l_Lean_Syntax_node1(v___y_1101_, v___x_1151_, v___x_1153_);
v___x_1155_ = l_Lean_Syntax_node1(v___y_1101_, v___y_1102_, v___x_1154_);
v___x_1156_ = l_Lean_Syntax_node1(v___y_1101_, v___y_1102_, v___x_1155_);
v___x_1157_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_1158_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___y_1101_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
v___x_1159_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_1160_ = l_Lean_Name_mkStr4(v___y_1097_, v___x_1107_, v___x_1108_, v___x_1159_);
v___x_1161_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_1162_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___y_1101_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
v___x_1163_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_1164_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_1165_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_1166_ = l_Lean_addMacroScope(v___y_1094_, v___x_1165_, v___y_1100_);
v___x_1167_ = l_Lean_Name_mkStr3(v___y_1097_, v___y_1093_, v___x_1163_);
v___x_1168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v___x_1125_);
v___x_1169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v___x_1125_);
v___x_1170_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1170_, 0, v___y_1101_);
lean_ctor_set(v___x_1170_, 1, v___x_1164_);
lean_ctor_set(v___x_1170_, 2, v___x_1166_);
lean_ctor_set(v___x_1170_, 3, v___x_1169_);
v___x_1171_ = l_Lean_Syntax_node2(v___y_1101_, v___x_1160_, v___x_1162_, v___x_1170_);
v___x_1172_ = l_Lean_Syntax_node4(v___y_1101_, v___x_1146_, v___x_1149_, v___x_1156_, v___x_1158_, v___x_1171_);
v___x_1173_ = lean_array_push(v___x_1147_, v___x_1172_);
v___x_1174_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1174_, 0, v___y_1101_);
lean_ctor_set(v___x_1174_, 1, v___y_1102_);
lean_ctor_set(v___x_1174_, 2, v___x_1173_);
v___x_1175_ = l_Lean_Syntax_node1(v___y_1101_, v___x_1144_, v___x_1174_);
v___x_1176_ = l_Lean_Syntax_node2(v___y_1101_, v___x_1141_, v___x_1142_, v___x_1175_);
v___x_1177_ = lean_unsigned_to_nat(9u);
v___x_1178_ = lean_mk_empty_array_with_capacity(v___x_1177_);
v___x_1179_ = lean_array_push(v___x_1178_, v___x_1106_);
v___x_1180_ = lean_array_push(v___x_1179_, v___x_1120_);
v___x_1181_ = lean_array_push(v___x_1180_, v___y_1095_);
v___x_1182_ = lean_array_push(v___x_1181_, v___x_1121_);
v___x_1183_ = lean_array_push(v___x_1182_, v___x_1128_);
v___x_1184_ = lean_array_push(v___x_1183_, v___x_1130_);
v___x_1185_ = lean_array_push(v___x_1184_, v___x_1137_);
v___x_1186_ = lean_array_push(v___x_1185_, v___x_1139_);
v___x_1187_ = lean_array_push(v___x_1186_, v___x_1176_);
lean_inc(v___y_1099_);
v___x_1188_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1188_, 0, v___y_1101_);
lean_ctor_set(v___x_1188_, 1, v___y_1099_);
lean_ctor_set(v___x_1188_, 2, v___x_1187_);
v___x_1189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
return v___x_1189_;
}
v___jp_1190_:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1196_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1197_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_1198_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__33));
v___x_1199_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_1200_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_1201_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1202_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_501_) == 1)
{
lean_object* v_val_1203_; lean_object* v___x_1204_; 
v_val_1203_ = lean_ctor_get(v_doc_x3f_501_, 0);
lean_inc(v_val_1203_);
lean_dec_ref_known(v_doc_x3f_501_, 1);
v___x_1204_ = l_Array_mkArray1___redArg(v_val_1203_);
v___y_1092_ = v___x_1202_;
v___y_1093_ = v___x_1197_;
v___y_1094_ = v_a_1195_;
v___y_1095_ = v___y_1193_;
v___y_1096_ = v___y_1194_;
v___y_1097_ = v___x_1196_;
v___y_1098_ = v___x_1198_;
v___y_1099_ = v___x_1200_;
v___y_1100_ = v___y_1191_;
v___y_1101_ = v___y_1192_;
v___y_1102_ = v___x_1201_;
v___y_1103_ = v___x_1199_;
v___y_1104_ = v___x_1204_;
goto v___jp_1091_;
}
else
{
lean_object* v___x_1205_; 
lean_dec(v_doc_x3f_501_);
v___x_1205_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_1092_ = v___x_1202_;
v___y_1093_ = v___x_1197_;
v___y_1094_ = v_a_1195_;
v___y_1095_ = v___y_1193_;
v___y_1096_ = v___y_1194_;
v___y_1097_ = v___x_1196_;
v___y_1098_ = v___x_1198_;
v___y_1099_ = v___x_1200_;
v___y_1100_ = v___y_1191_;
v___y_1101_ = v___y_1192_;
v___y_1102_ = v___x_1201_;
v___y_1103_ = v___x_1199_;
v___y_1104_ = v___x_1205_;
goto v___jp_1091_;
}
}
v___jp_1206_:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
lean_inc_ref_n(v___y_1217_, 4);
v___x_1219_ = l_Array_append___redArg(v___y_1217_, v___y_1218_);
lean_dec_ref(v___y_1218_);
lean_inc_n(v___y_1210_, 10);
lean_inc_n(v___y_1207_, 35);
v___x_1220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1220_, 0, v___y_1207_);
lean_ctor_set(v___x_1220_, 1, v___y_1210_);
lean_ctor_set(v___x_1220_, 2, v___x_1219_);
v___x_1221_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_1222_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1223_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref_n(v___y_1209_, 11);
v___x_1224_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1223_);
v___x_1225_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
v___x_1226_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1226_, 0, v___y_1207_);
lean_ctor_set(v___x_1226_, 1, v___x_1225_);
v___x_1227_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__2));
v___x_1228_ = l_Lean_Syntax_SepArray_ofElems(v___x_1227_, v___y_1208_);
lean_dec_ref(v___y_1208_);
v___x_1229_ = l_Array_append___redArg(v___y_1217_, v___x_1228_);
lean_dec_ref(v___x_1228_);
v___x_1230_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1230_, 0, v___y_1207_);
lean_ctor_set(v___x_1230_, 1, v___y_1210_);
lean_ctor_set(v___x_1230_, 2, v___x_1229_);
v___x_1231_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_1232_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___y_1207_);
lean_ctor_set(v___x_1232_, 1, v___x_1231_);
v___x_1233_ = l_Lean_Syntax_node3(v___y_1207_, v___x_1224_, v___x_1226_, v___x_1230_, v___x_1232_);
v___x_1234_ = l_Lean_Syntax_node1(v___y_1207_, v___y_1210_, v___x_1233_);
lean_inc_ref(v___y_1212_);
v___x_1235_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___y_1207_);
lean_ctor_set(v___x_1235_, 1, v___y_1212_);
v___x_1236_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__5, &l_Lean_Elab_Command_elabElabRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__5);
v___x_1237_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__6));
lean_inc_n(v___y_1216_, 3);
lean_inc_n(v___y_1211_, 3);
v___x_1238_ = l_Lean_addMacroScope(v___y_1211_, v___x_1237_, v___y_1216_);
v___x_1239_ = lean_box(0);
v___x_1240_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1240_, 0, v___y_1207_);
lean_ctor_set(v___x_1240_, 1, v___x_1236_);
lean_ctor_set(v___x_1240_, 2, v___x_1238_);
lean_ctor_set(v___x_1240_, 3, v___x_1239_);
v___x_1241_ = l_Lean_mkIdent(v_k_504_);
v___x_1242_ = l_Lean_Syntax_node2(v___y_1207_, v___y_1210_, v___x_1240_, v___x_1241_);
v___x_1243_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_1244_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1244_, 0, v___y_1207_);
lean_ctor_set(v___x_1244_, 1, v___x_1243_);
v___x_1245_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__39, &l_Lean_Elab_Command_elabElabRulesAux___closed__39_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__39);
v___x_1246_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__40));
lean_inc_ref_n(v___y_1214_, 2);
v___x_1247_ = l_Lean_Name_mkStr4(v___y_1209_, v___y_1214_, v___x_1222_, v___x_1246_);
lean_inc(v___x_1247_);
v___x_1248_ = l_Lean_addMacroScope(v___y_1211_, v___x_1247_, v___y_1216_);
v___x_1249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1247_);
lean_ctor_set(v___x_1249_, 1, v___x_1239_);
v___x_1250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
lean_ctor_set(v___x_1250_, 1, v___x_1239_);
v___x_1251_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1251_, 0, v___y_1207_);
lean_ctor_set(v___x_1251_, 1, v___x_1245_);
lean_ctor_set(v___x_1251_, 2, v___x_1248_);
lean_ctor_set(v___x_1251_, 3, v___x_1250_);
v___x_1252_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1253_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___y_1207_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
v___x_1254_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__13));
v___x_1255_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1254_);
v___x_1256_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___y_1207_);
lean_ctor_set(v___x_1256_, 1, v___x_1254_);
v___x_1257_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__14));
v___x_1258_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1257_);
v___x_1259_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__16, &l_Lean_Elab_Command_elabElabRulesAux___closed__16_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__16);
v___x_1260_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__17));
v___x_1261_ = l_Lean_addMacroScope(v___y_1211_, v___x_1260_, v___y_1216_);
v___x_1262_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1262_, 0, v___y_1207_);
lean_ctor_set(v___x_1262_, 1, v___x_1259_);
lean_ctor_set(v___x_1262_, 2, v___x_1261_);
lean_ctor_set(v___x_1262_, 3, v___x_1239_);
v___x_1263_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__25));
v___x_1264_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1263_);
v___x_1265_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__26));
v___x_1266_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___y_1207_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
v___x_1267_ = l_Lean_Syntax_node1(v___y_1207_, v___x_1264_, v___x_1266_);
lean_inc(v___x_1267_);
lean_inc_ref(v___x_1262_);
v___x_1268_ = l_Lean_Syntax_node2(v___y_1207_, v___y_1210_, v___x_1262_, v___x_1267_);
v___x_1269_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1269_, 0, v___y_1207_);
lean_ctor_set(v___x_1269_, 1, v___y_1210_);
lean_ctor_set(v___x_1269_, 2, v___y_1217_);
v___x_1270_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_1271_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___y_1207_);
lean_ctor_set(v___x_1271_, 1, v___x_1270_);
v___x_1272_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__19));
v___x_1273_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1272_);
v___x_1274_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___y_1207_);
lean_ctor_set(v___x_1274_, 1, v___x_1272_);
v___x_1275_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__20));
v___x_1276_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1275_);
lean_inc_ref_n(v___x_1269_, 3);
v___x_1277_ = l_Lean_Syntax_node2(v___y_1207_, v___x_1276_, v___x_1269_, v___x_1262_);
v___x_1278_ = l_Lean_Syntax_node1(v___y_1207_, v___y_1210_, v___x_1277_);
v___x_1279_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__21));
v___x_1280_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___y_1207_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
v___x_1282_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1281_);
v___x_1283_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_1284_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1283_);
v___x_1285_ = l_Array_append___redArg(v___y_1217_, v_a_514_);
lean_dec(v_a_514_);
v___x_1286_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_1287_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___y_1207_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
v___x_1288_ = l_Lean_Syntax_node1(v___y_1207_, v___y_1210_, v___x_1267_);
v___x_1289_ = l_Lean_Syntax_node1(v___y_1207_, v___y_1210_, v___x_1288_);
v___x_1290_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__27));
v___x_1291_ = l_Lean_Name_mkStr4(v___y_1209_, v___x_1221_, v___x_1222_, v___x_1290_);
v___x_1292_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__28));
v___x_1293_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___y_1207_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
v___x_1294_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__29));
v___x_1295_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__30, &l_Lean_Elab_Command_elabElabRulesAux___closed__30_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__30);
v___x_1296_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__31));
v___x_1297_ = l_Lean_addMacroScope(v___y_1211_, v___x_1296_, v___y_1216_);
v___x_1298_ = l_Lean_Name_mkStr3(v___y_1209_, v___y_1214_, v___x_1294_);
v___x_1299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
lean_ctor_set(v___x_1299_, 1, v___x_1239_);
v___x_1300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
lean_ctor_set(v___x_1300_, 1, v___x_1239_);
v___x_1301_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1301_, 0, v___y_1207_);
lean_ctor_set(v___x_1301_, 1, v___x_1295_);
lean_ctor_set(v___x_1301_, 2, v___x_1297_);
lean_ctor_set(v___x_1301_, 3, v___x_1300_);
v___x_1302_ = l_Lean_Syntax_node2(v___y_1207_, v___x_1291_, v___x_1293_, v___x_1301_);
lean_inc_ref(v___x_1271_);
v___x_1303_ = l_Lean_Syntax_node4(v___y_1207_, v___x_1284_, v___x_1287_, v___x_1289_, v___x_1271_, v___x_1302_);
v___x_1304_ = lean_array_push(v___x_1285_, v___x_1303_);
v___x_1305_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1305_, 0, v___y_1207_);
lean_ctor_set(v___x_1305_, 1, v___y_1210_);
lean_ctor_set(v___x_1305_, 2, v___x_1304_);
v___x_1306_ = l_Lean_Syntax_node1(v___y_1207_, v___x_1282_, v___x_1305_);
v___x_1307_ = l_Lean_Syntax_node6(v___y_1207_, v___x_1273_, v___x_1274_, v___x_1269_, v___x_1269_, v___x_1278_, v___x_1280_, v___x_1306_);
v___x_1308_ = l_Lean_Syntax_node4(v___y_1207_, v___x_1258_, v___x_1268_, v___x_1269_, v___x_1271_, v___x_1307_);
v___x_1309_ = l_Lean_Syntax_node2(v___y_1207_, v___x_1255_, v___x_1256_, v___x_1308_);
v___x_1310_ = lean_unsigned_to_nat(9u);
v___x_1311_ = lean_mk_empty_array_with_capacity(v___x_1310_);
v___x_1312_ = lean_array_push(v___x_1311_, v___x_1220_);
v___x_1313_ = lean_array_push(v___x_1312_, v___x_1234_);
v___x_1314_ = lean_array_push(v___x_1313_, v___y_1213_);
v___x_1315_ = lean_array_push(v___x_1314_, v___x_1235_);
v___x_1316_ = lean_array_push(v___x_1315_, v___x_1242_);
v___x_1317_ = lean_array_push(v___x_1316_, v___x_1244_);
v___x_1318_ = lean_array_push(v___x_1317_, v___x_1251_);
v___x_1319_ = lean_array_push(v___x_1318_, v___x_1253_);
v___x_1320_ = lean_array_push(v___x_1319_, v___x_1309_);
lean_inc(v___y_1215_);
v___x_1321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1321_, 0, v___y_1207_);
lean_ctor_set(v___x_1321_, 1, v___y_1215_);
lean_ctor_set(v___x_1321_, 2, v___x_1320_);
v___x_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
return v___x_1322_;
}
v___jp_1323_:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1329_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1330_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__32));
v___x_1331_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__34));
v___x_1332_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__35));
v___x_1333_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1334_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_501_) == 1)
{
lean_object* v_val_1335_; lean_object* v___x_1336_; 
v_val_1335_ = lean_ctor_get(v_doc_x3f_501_, 0);
lean_inc(v_val_1335_);
lean_dec_ref_known(v_doc_x3f_501_, 1);
v___x_1336_ = l_Array_mkArray1___redArg(v_val_1335_);
v___y_1207_ = v___y_1324_;
v___y_1208_ = v___y_1325_;
v___y_1209_ = v___x_1329_;
v___y_1210_ = v___x_1333_;
v___y_1211_ = v_a_1328_;
v___y_1212_ = v___x_1331_;
v___y_1213_ = v___y_1326_;
v___y_1214_ = v___x_1330_;
v___y_1215_ = v___x_1332_;
v___y_1216_ = v___y_1327_;
v___y_1217_ = v___x_1334_;
v___y_1218_ = v___x_1336_;
goto v___jp_1206_;
}
else
{
lean_object* v___x_1337_; 
lean_dec(v_doc_x3f_501_);
v___x_1337_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_1207_ = v___y_1324_;
v___y_1208_ = v___y_1325_;
v___y_1209_ = v___x_1329_;
v___y_1210_ = v___x_1333_;
v___y_1211_ = v_a_1328_;
v___y_1212_ = v___x_1331_;
v___y_1213_ = v___y_1326_;
v___y_1214_ = v___x_1330_;
v___y_1215_ = v___x_1332_;
v___y_1216_ = v___y_1327_;
v___y_1217_ = v___x_1334_;
v___y_1218_ = v___x_1337_;
goto v___jp_1206_;
}
}
v___jp_1338_:
{
lean_object* v___x_1342_; 
lean_inc(v_attrKind_503_);
v___x_1342_ = l_Lean_Parser_Command_visibility_ofAttrKind(v_attrKind_503_);
if (lean_obj_tag(v_expty_x3f_506_) == 1)
{
lean_object* v_val_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_val_1343_ = lean_ctor_get(v_expty_x3f_506_, 0);
lean_inc(v_val_1343_);
lean_dec_ref_known(v_expty_x3f_506_, 1);
v___x_1344_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__58));
v___x_1345_ = lean_name_eq(v_catName_1339_, v___x_1344_);
if (v___x_1345_ == 0)
{
lean_object* v___x_1346_; uint8_t v___x_1347_; 
v___x_1346_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__60));
v___x_1347_ = lean_name_eq(v_catName_1339_, v___x_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
lean_dec(v___x_1342_);
lean_del_object(v___x_516_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_attrKind_503_);
lean_dec(v_doc_x3f_501_);
v___x_1348_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__62, &l_Lean_Elab_Command_elabElabRulesAux___closed__62_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__62);
v___x_1349_ = l_Lean_MessageData_ofName(v_catName_1339_);
v___x_1350_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1348_);
lean_ctor_set(v___x_1350_, 1, v___x_1349_);
v___x_1351_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__64, &l_Lean_Elab_Command_elabElabRulesAux___closed__64_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__64);
v___x_1352_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set(v___x_1352_, 1, v___x_1351_);
v___x_1353_ = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_val_1343_, v___x_1352_, v___y_1340_, v___y_1341_);
lean_dec(v_val_1343_);
return v___x_1353_;
}
else
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
lean_dec(v_catName_1339_);
v___x_1354_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__66));
lean_inc(v_k_504_);
v___x_1355_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_504_, v_attrKind_503_, v_attrs_x3f_502_, v___x_1354_, v___y_1340_, v___y_1341_);
if (lean_ptr_tag(v___x_1355_) == 0)
{
lean_object* v_a_1356_; lean_object* v___x_1357_; 
v_a_1356_ = lean_ctor_get(v___x_1355_, 0);
lean_inc(v_a_1356_);
lean_dec_ref_known(v___x_1355_, 1);
v___x_1357_ = l_Lean_Elab_Command_getRef___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1357_) == 0)
{
lean_object* v_a_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v_a_1358_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_a_1358_);
lean_dec_ref_known(v___x_1357_, 1);
v___x_1359_ = l_Lean_SourceInfo_fromRef(v_a_1358_, v___x_1345_);
lean_dec(v_a_1358_);
v___x_1360_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1360_) == 0)
{
lean_object* v_quotContext_x3f_1361_; 
v_quotContext_x3f_1361_ = lean_ctor_get(v___y_1340_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1361_))
{
lean_object* v_a_1365_; lean_object* v_val_1366_; 
v_a_1365_ = lean_ctor_get(v___x_1360_, 0);
lean_inc(v_a_1365_);
lean_dec_ref_known(v___x_1360_, 1);
v_val_1366_ = lean_ctor_get(v_quotContext_x3f_1361_, 0);
lean_inc(v_val_1366_);
v___y_640_ = v_a_1365_;
v___y_641_ = v___x_1359_;
v___y_642_ = v_a_1356_;
v___y_643_ = v_val_1343_;
v___y_644_ = v___x_1342_;
v_a_645_ = v_val_1366_;
goto v___jp_639_;
}
else
{
lean_object* v_a_1362_; lean_object* v___x_1363_; lean_object* v_a_1364_; 
v_a_1362_ = lean_ctor_get(v___x_1360_, 0);
lean_inc(v_a_1362_);
lean_dec_ref_known(v___x_1360_, 1);
v___x_1363_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1341_);
v_a_1364_ = lean_ctor_get(v___x_1363_, 0);
lean_inc(v_a_1364_);
lean_dec_ref(v___x_1363_);
v___y_640_ = v_a_1362_;
v___y_641_ = v___x_1359_;
v___y_642_ = v_a_1356_;
v___y_643_ = v_val_1343_;
v___y_644_ = v___x_1342_;
v_a_645_ = v_a_1364_;
goto v___jp_639_;
}
}
else
{
lean_object* v_a_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1374_; 
lean_dec(v___x_1359_);
lean_dec(v_a_1356_);
lean_dec(v_val_1343_);
lean_dec(v___x_1342_);
lean_del_object(v___x_516_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1367_ = lean_ctor_get(v___x_1360_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1360_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1369_ = v___x_1360_;
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_a_1367_);
lean_dec(v___x_1360_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1372_; 
if (v_isShared_1370_ == 0)
{
v___x_1372_ = v___x_1369_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_a_1367_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
}
}
else
{
lean_dec(v_a_1356_);
lean_dec(v_val_1343_);
lean_dec(v___x_1342_);
lean_del_object(v___x_516_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
return v___x_1357_;
}
}
else
{
lean_object* v_a_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1382_; 
lean_dec(v_val_1343_);
lean_dec(v___x_1342_);
lean_del_object(v___x_516_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1375_ = lean_ctor_get(v___x_1355_, 0);
v_isSharedCheck_1382_ = !lean_is_exclusive(v___x_1355_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1377_ = v___x_1355_;
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_a_1375_);
lean_dec(v___x_1355_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1382_;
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
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v_a_1375_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
}
}
else
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec(v_catName_1339_);
lean_del_object(v___x_516_);
v___x_1383_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__68));
lean_inc(v_k_504_);
v___x_1384_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_504_, v_attrKind_503_, v_attrs_x3f_502_, v___x_1383_, v___y_1340_, v___y_1341_);
if (lean_ptr_tag(v___x_1384_) == 0)
{
lean_object* v_a_1385_; lean_object* v___x_1386_; 
v_a_1385_ = lean_ctor_get(v___x_1384_, 0);
lean_inc(v_a_1385_);
lean_dec_ref_known(v___x_1384_, 1);
v___x_1386_ = l_Lean_Elab_Command_getRef___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1386_) == 0)
{
lean_object* v_a_1387_; uint8_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v_a_1387_ = lean_ctor_get(v___x_1386_, 0);
lean_inc(v_a_1387_);
lean_dec_ref_known(v___x_1386_, 1);
v___x_1388_ = 0;
v___x_1389_ = l_Lean_SourceInfo_fromRef(v_a_1387_, v___x_1388_);
lean_dec(v_a_1387_);
v___x_1390_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1390_) == 0)
{
lean_object* v_quotContext_x3f_1391_; 
v_quotContext_x3f_1391_ = lean_ctor_get(v___y_1340_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1391_))
{
lean_object* v_a_1395_; lean_object* v_val_1396_; 
v_a_1395_ = lean_ctor_get(v___x_1390_, 0);
lean_inc(v_a_1395_);
lean_dec_ref_known(v___x_1390_, 1);
v_val_1396_ = lean_ctor_get(v_quotContext_x3f_1391_, 0);
lean_inc(v_val_1396_);
v___y_792_ = v_a_1395_;
v___y_793_ = v_a_1385_;
v___y_794_ = v___x_1389_;
v___y_795_ = v_val_1343_;
v___y_796_ = v___x_1342_;
v_a_797_ = v_val_1396_;
goto v___jp_791_;
}
else
{
lean_object* v_a_1392_; lean_object* v___x_1393_; lean_object* v_a_1394_; 
v_a_1392_ = lean_ctor_get(v___x_1390_, 0);
lean_inc(v_a_1392_);
lean_dec_ref_known(v___x_1390_, 1);
v___x_1393_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1341_);
v_a_1394_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_a_1394_);
lean_dec_ref(v___x_1393_);
v___y_792_ = v_a_1392_;
v___y_793_ = v_a_1385_;
v___y_794_ = v___x_1389_;
v___y_795_ = v_val_1343_;
v___y_796_ = v___x_1342_;
v_a_797_ = v_a_1394_;
goto v___jp_791_;
}
}
else
{
lean_object* v_a_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1404_; 
lean_dec(v___x_1389_);
lean_dec(v_a_1385_);
lean_dec(v_val_1343_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1397_ = lean_ctor_get(v___x_1390_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v___x_1390_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1399_ = v___x_1390_;
v_isShared_1400_ = v_isSharedCheck_1404_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_a_1397_);
lean_dec(v___x_1390_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1404_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1402_; 
if (v_isShared_1400_ == 0)
{
v___x_1402_ = v___x_1399_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_a_1397_);
v___x_1402_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
return v___x_1402_;
}
}
}
}
else
{
lean_dec(v_a_1385_);
lean_dec(v_val_1343_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
return v___x_1386_;
}
}
else
{
lean_object* v_a_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1412_; 
lean_dec(v_val_1343_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1405_ = lean_ctor_get(v___x_1384_, 0);
v_isSharedCheck_1412_ = !lean_is_exclusive(v___x_1384_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1407_ = v___x_1384_;
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_a_1405_);
lean_dec(v___x_1384_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_a_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
}
}
else
{
lean_object* v___x_1413_; uint8_t v___x_1414_; 
lean_del_object(v___x_516_);
lean_dec(v_expty_x3f_506_);
v___x_1413_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__58));
v___x_1414_ = lean_name_eq(v_catName_1339_, v___x_1413_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; uint8_t v___x_1416_; 
v___x_1415_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__70));
v___x_1416_ = lean_name_eq(v_catName_1339_, v___x_1415_);
if (v___x_1416_ == 0)
{
lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___x_1417_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__72));
v___x_1418_ = lean_name_eq(v_catName_1339_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__74));
v___x_1420_ = lean_name_eq(v_catName_1339_, v___x_1419_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; uint8_t v___x_1422_; 
v___x_1421_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__60));
v___x_1422_ = lean_name_eq(v_catName_1339_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_attrKind_503_);
lean_dec(v_doc_x3f_501_);
v___x_1423_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__76, &l_Lean_Elab_Command_elabElabRulesAux___closed__76_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__76);
v___x_1424_ = l_Lean_MessageData_ofName(v_catName_1339_);
v___x_1425_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1423_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
v___x_1426_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__78, &l_Lean_Elab_Command_elabElabRulesAux___closed__78_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__78);
v___x_1427_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1425_);
lean_ctor_set(v___x_1427_, 1, v___x_1426_);
v___x_1428_ = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v___x_1427_, v___y_1340_, v___y_1341_);
return v___x_1428_;
}
else
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
lean_dec(v_catName_1339_);
v___x_1429_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__66));
lean_inc(v_k_504_);
v___x_1430_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_504_, v_attrKind_503_, v_attrs_x3f_502_, v___x_1429_, v___y_1340_, v___y_1341_);
if (lean_ptr_tag(v___x_1430_) == 0)
{
lean_object* v_a_1431_; lean_object* v___x_1432_; 
v_a_1431_ = lean_ctor_get(v___x_1430_, 0);
lean_inc(v_a_1431_);
lean_dec_ref_known(v___x_1430_, 1);
v___x_1432_ = l_Lean_Elab_Command_getRef___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1432_) == 0)
{
lean_object* v_a_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v_a_1433_ = lean_ctor_get(v___x_1432_, 0);
lean_inc(v_a_1433_);
lean_dec_ref_known(v___x_1432_, 1);
v___x_1434_ = l_Lean_SourceInfo_fromRef(v_a_1433_, v___x_1420_);
lean_dec(v_a_1433_);
v___x_1435_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1435_) == 0)
{
lean_object* v_quotContext_x3f_1436_; 
v_quotContext_x3f_1436_ = lean_ctor_get(v___y_1340_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1436_))
{
lean_object* v_a_1440_; lean_object* v_val_1441_; 
v_a_1440_ = lean_ctor_get(v___x_1435_, 0);
lean_inc(v_a_1440_);
lean_dec_ref_known(v___x_1435_, 1);
v_val_1441_ = lean_ctor_get(v_quotContext_x3f_1436_, 0);
lean_inc(v_val_1441_);
v___y_1077_ = v___x_1434_;
v___y_1078_ = v_a_1440_;
v___y_1079_ = v_a_1431_;
v___y_1080_ = v___x_1342_;
v_a_1081_ = v_val_1441_;
goto v___jp_1076_;
}
else
{
lean_object* v_a_1437_; lean_object* v___x_1438_; lean_object* v_a_1439_; 
v_a_1437_ = lean_ctor_get(v___x_1435_, 0);
lean_inc(v_a_1437_);
lean_dec_ref_known(v___x_1435_, 1);
v___x_1438_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1341_);
v_a_1439_ = lean_ctor_get(v___x_1438_, 0);
lean_inc(v_a_1439_);
lean_dec_ref(v___x_1438_);
v___y_1077_ = v___x_1434_;
v___y_1078_ = v_a_1437_;
v___y_1079_ = v_a_1431_;
v___y_1080_ = v___x_1342_;
v_a_1081_ = v_a_1439_;
goto v___jp_1076_;
}
}
else
{
lean_object* v_a_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1449_; 
lean_dec(v___x_1434_);
lean_dec(v_a_1431_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1442_ = lean_ctor_get(v___x_1435_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1444_ = v___x_1435_;
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_a_1442_);
lean_dec(v___x_1435_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1447_; 
if (v_isShared_1445_ == 0)
{
v___x_1447_ = v___x_1444_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_a_1442_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
}
else
{
lean_dec(v_a_1431_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
return v___x_1432_;
}
}
else
{
lean_object* v_a_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1457_; 
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1450_ = lean_ctor_get(v___x_1430_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1452_ = v___x_1430_;
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_a_1450_);
lean_dec(v___x_1430_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v___x_1455_; 
if (v_isShared_1453_ == 0)
{
v___x_1455_ = v___x_1452_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_a_1450_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
}
else
{
lean_dec(v_catName_1339_);
v___y_921_ = v___y_1340_;
v___y_922_ = v___x_1342_;
v___y_923_ = v___y_1341_;
v___y_924_ = v___x_1417_;
v___y_925_ = v___x_1416_;
goto v___jp_920_;
}
}
else
{
lean_dec(v_catName_1339_);
v___y_921_ = v___y_1340_;
v___y_922_ = v___x_1342_;
v___y_923_ = v___y_1341_;
v___y_924_ = v___x_1417_;
v___y_925_ = v___x_1416_;
goto v___jp_920_;
}
}
else
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_dec(v_catName_1339_);
v___x_1458_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__80));
lean_inc(v_k_504_);
v___x_1459_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_504_, v_attrKind_503_, v_attrs_x3f_502_, v___x_1458_, v___y_1340_, v___y_1341_);
if (lean_ptr_tag(v___x_1459_) == 0)
{
lean_object* v_a_1460_; lean_object* v___x_1461_; 
v_a_1460_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_a_1460_);
lean_dec_ref_known(v___x_1459_, 1);
v___x_1461_ = l_Lean_Elab_Command_getRef___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1461_, 1);
v___x_1463_ = l_Lean_SourceInfo_fromRef(v_a_1462_, v___x_1414_);
lean_dec(v_a_1462_);
v___x_1464_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1464_) == 0)
{
lean_object* v_quotContext_x3f_1465_; 
v_quotContext_x3f_1465_ = lean_ctor_get(v___y_1340_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1465_))
{
lean_object* v_a_1469_; lean_object* v_val_1470_; 
v_a_1469_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_a_1469_);
lean_dec_ref_known(v___x_1464_, 1);
v_val_1470_ = lean_ctor_get(v_quotContext_x3f_1465_, 0);
lean_inc(v_val_1470_);
v___y_1191_ = v_a_1469_;
v___y_1192_ = v___x_1463_;
v___y_1193_ = v___x_1342_;
v___y_1194_ = v_a_1460_;
v_a_1195_ = v_val_1470_;
goto v___jp_1190_;
}
else
{
lean_object* v_a_1466_; lean_object* v___x_1467_; lean_object* v_a_1468_; 
v_a_1466_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_a_1466_);
lean_dec_ref_known(v___x_1464_, 1);
v___x_1467_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1341_);
v_a_1468_ = lean_ctor_get(v___x_1467_, 0);
lean_inc(v_a_1468_);
lean_dec_ref(v___x_1467_);
v___y_1191_ = v_a_1466_;
v___y_1192_ = v___x_1463_;
v___y_1193_ = v___x_1342_;
v___y_1194_ = v_a_1460_;
v_a_1195_ = v_a_1468_;
goto v___jp_1190_;
}
}
else
{
lean_object* v_a_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1478_; 
lean_dec(v___x_1463_);
lean_dec(v_a_1460_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1471_ = lean_ctor_get(v___x_1464_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1464_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1473_ = v___x_1464_;
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_a_1471_);
lean_dec(v___x_1464_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1476_; 
if (v_isShared_1474_ == 0)
{
v___x_1476_ = v___x_1473_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_a_1471_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
}
else
{
lean_dec(v_a_1460_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
return v___x_1461_;
}
}
else
{
lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1479_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v___x_1459_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_dec(v___x_1459_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_a_1479_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
}
else
{
lean_object* v___x_1487_; lean_object* v___x_1488_; 
lean_dec(v_catName_1339_);
v___x_1487_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__68));
lean_inc(v_k_504_);
v___x_1488_ = l_Lean_Elab_Command_elabElabRulesAux___lam__0(v_k_504_, v_attrKind_503_, v_attrs_x3f_502_, v___x_1487_, v___y_1340_, v___y_1341_);
if (lean_ptr_tag(v___x_1488_) == 0)
{
lean_object* v_a_1489_; lean_object* v___x_1490_; 
v_a_1489_ = lean_ctor_get(v___x_1488_, 0);
lean_inc(v_a_1489_);
lean_dec_ref_known(v___x_1488_, 1);
v___x_1490_ = l_Lean_Elab_Command_getRef___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1490_) == 0)
{
lean_object* v_a_1491_; uint8_t v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v_a_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1491_);
lean_dec_ref_known(v___x_1490_, 1);
v___x_1492_ = 0;
v___x_1493_ = l_Lean_SourceInfo_fromRef(v_a_1491_, v___x_1492_);
lean_dec(v_a_1491_);
v___x_1494_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1340_);
if (lean_ptr_tag(v___x_1494_) == 0)
{
lean_object* v_quotContext_x3f_1495_; 
v_quotContext_x3f_1495_ = lean_ctor_get(v___y_1340_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1495_))
{
lean_object* v_a_1499_; lean_object* v_val_1500_; 
v_a_1499_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_a_1499_);
lean_dec_ref_known(v___x_1494_, 1);
v_val_1500_ = lean_ctor_get(v_quotContext_x3f_1495_, 0);
lean_inc(v_val_1500_);
v___y_1324_ = v___x_1493_;
v___y_1325_ = v_a_1489_;
v___y_1326_ = v___x_1342_;
v___y_1327_ = v_a_1499_;
v_a_1328_ = v_val_1500_;
goto v___jp_1323_;
}
else
{
lean_object* v_a_1496_; lean_object* v___x_1497_; lean_object* v_a_1498_; 
v_a_1496_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_a_1496_);
lean_dec_ref_known(v___x_1494_, 1);
v___x_1497_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1341_);
v_a_1498_ = lean_ctor_get(v___x_1497_, 0);
lean_inc(v_a_1498_);
lean_dec_ref(v___x_1497_);
v___y_1324_ = v___x_1493_;
v___y_1325_ = v_a_1489_;
v___y_1326_ = v___x_1342_;
v___y_1327_ = v_a_1496_;
v_a_1328_ = v_a_1498_;
goto v___jp_1323_;
}
}
else
{
lean_object* v_a_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1508_; 
lean_dec(v___x_1493_);
lean_dec(v_a_1489_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1501_ = lean_ctor_get(v___x_1494_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1494_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1503_ = v___x_1494_;
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_a_1501_);
lean_dec(v___x_1494_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1504_ == 0)
{
v___x_1506_ = v___x_1503_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_a_1501_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
}
else
{
lean_dec(v_a_1489_);
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
return v___x_1490_;
}
}
else
{
lean_object* v_a_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1516_; 
lean_dec(v___x_1342_);
lean_dec(v_a_514_);
lean_dec(v_k_504_);
lean_dec(v_doc_x3f_501_);
v_a_1509_ = lean_ctor_get(v___x_1488_, 0);
v_isSharedCheck_1516_ = !lean_is_exclusive(v___x_1488_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1511_ = v___x_1488_;
v_isShared_1512_ = v_isSharedCheck_1516_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_a_1509_);
lean_dec(v___x_1488_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1516_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1514_; 
if (v_isShared_1512_ == 0)
{
v___x_1514_ = v___x_1511_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v_a_1509_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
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
lean_object* v_a_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1538_; 
lean_dec(v_expty_x3f_506_);
lean_dec(v_k_504_);
lean_dec(v_attrKind_503_);
lean_dec(v_doc_x3f_501_);
v_a_1531_ = lean_ctor_get(v___x_513_, 0);
v_isSharedCheck_1538_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1533_ = v___x_513_;
v_isShared_1534_ = v_isSharedCheck_1538_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_a_1531_);
lean_dec(v___x_513_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1538_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
lean_object* v___x_1536_; 
if (v_isShared_1534_ == 0)
{
v___x_1536_ = v___x_1533_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_a_1531_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRulesAux___boxed(lean_object* v_doc_x3f_1539_, lean_object* v_attrs_x3f_1540_, lean_object* v_attrKind_1541_, lean_object* v_k_1542_, lean_object* v_cat_x3f_1543_, lean_object* v_expty_x3f_1544_, lean_object* v_alts_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_Lean_Elab_Command_elabElabRulesAux(v_doc_x3f_1539_, v_attrs_x3f_1540_, v_attrKind_1541_, v_k_1542_, v_cat_x3f_1543_, v_expty_x3f_1544_, v_alts_1545_, v_a_1546_, v_a_1547_);
lean_dec(v_a_1547_);
lean_dec_ref(v_a_1546_);
lean_dec(v_cat_x3f_1543_);
lean_dec(v_attrs_x3f_1540_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3(lean_object* v_00_u03b1_1550_, lean_object* v_ref_1551_, lean_object* v_msg_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_ref_1551_, v_msg_1552_, v___y_1553_, v___y_1554_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___boxed(lean_object* v_00_u03b1_1557_, lean_object* v_ref_1558_, lean_object* v_msg_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
lean_object* v_res_1563_; 
v_res_1563_ = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3(v_00_u03b1_1557_, v_ref_1558_, v_msg_1559_, v___y_1560_, v___y_1561_);
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v_ref_1558_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4(lean_object* v_msgData_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_){
_start:
{
lean_object* v___x_1568_; 
v___x_1568_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msgData_1564_, v___y_1566_);
return v___x_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___boxed(lean_object* v_msgData_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_){
_start:
{
lean_object* v_res_1573_; 
v_res_1573_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4(v_msgData_1569_, v___y_1570_, v___y_1571_);
lean_dec(v___y_1571_);
lean_dec_ref(v___y_1570_);
return v_res_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4(lean_object* v_00_u03b1_1574_, lean_object* v_msg_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___redArg(v_msg_1575_, v___y_1576_, v___y_1577_);
return v___x_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4___boxed(lean_object* v_00_u03b1_1580_, lean_object* v_msg_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l_Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4(v_00_u03b1_1580_, v_msg_1581_, v___y_1582_, v___y_1583_);
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5(lean_object* v_msgData_1586_, lean_object* v_macroStack_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v___x_1591_; 
v___x_1591_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___redArg(v_msgData_1586_, v_macroStack_1587_, v___y_1589_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5___boxed(lean_object* v_msgData_1592_, lean_object* v_macroStack_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__5(v_msgData_1592_, v_macroStack_1593_, v___y_1594_, v___y_1595_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
return v_res_1597_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v___x_1598_ = lean_box(0);
v___x_1599_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1599_);
lean_ctor_set(v___x_1600_, 1, v___x_1598_);
return v___x_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg(){
_start:
{
lean_object* v___x_1602_; lean_object* v___x_1603_; 
v___x_1602_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___closed__0);
v___x_1603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1602_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg___boxed(lean_object* v___y_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0(lean_object* v_00_u03b1_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___boxed(lean_object* v_00_u03b1_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0(v_00_u03b1_1611_, v___y_1612_, v___y_1613_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__0(lean_object* v_x_1616_){
_start:
{
lean_object* v___x_1617_; 
v___x_1617_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__0___boxed(lean_object* v_x_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l_Lean_Elab_Command_elabElabRules___lam__0(v_x_1618_);
lean_dec(v_x_1618_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__1(lean_object* v___x_1624_, lean_object* v___x_1625_, lean_object* v_attrKind_1626_, lean_object* v_expty_x3f_1627_, lean_object* v___f_1628_, lean_object* v_cat_x3f_1629_, lean_object* v___x_1630_, lean_object* v___x_1631_, lean_object* v_attrs_x3f_1632_, lean_object* v___x_1633_, lean_object* v___x_1634_, lean_object* v___x_1635_, lean_object* v_doc_x3f_1636_, lean_object* v_kind_x3f_1637_, lean_object* v_alts_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_Lean_Elab_Command_getRef___redArg(v___y_1639_);
if (lean_ptr_tag(v___x_1642_) == 0)
{
lean_object* v_a_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1751_; 
v_a_1643_ = lean_ctor_get(v___x_1642_, 0);
v_isSharedCheck_1751_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1751_ == 0)
{
v___x_1645_ = v___x_1642_;
v_isShared_1646_ = v_isSharedCheck_1751_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_a_1643_);
lean_dec(v___x_1642_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1751_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
uint8_t v___x_1647_; lean_object* v___x_1648_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v___y_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1668_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v___y_1685_; lean_object* v___y_1686_; lean_object* v___y_1687_; lean_object* v___y_1688_; lean_object* v___y_1697_; lean_object* v___y_1698_; lean_object* v___y_1699_; lean_object* v___y_1700_; lean_object* v___y_1717_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___x_1740_; 
v___x_1647_ = 0;
v___x_1648_ = l_Lean_SourceInfo_fromRef(v_a_1643_, v___x_1647_);
lean_dec(v_a_1643_);
v___x_1740_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_1639_);
if (lean_ptr_tag(v___x_1740_) == 0)
{
lean_object* v_quotContext_x3f_1741_; 
lean_dec_ref_known(v___x_1740_, 1);
v_quotContext_x3f_1741_ = lean_ctor_get(v___y_1639_, 5);
if (!lean_is_scalar(v_quotContext_x3f_1741_))
{
goto v___jp_1734_;
}
else
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_1640_);
lean_dec_ref(v___x_1742_);
goto v___jp_1734_;
}
}
else
{
lean_object* v_a_1743_; lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1750_; 
lean_dec(v___x_1648_);
lean_del_object(v___x_1645_);
lean_dec(v_kind_x3f_1637_);
lean_dec(v_doc_x3f_1636_);
lean_dec_ref(v___x_1635_);
lean_dec_ref(v___x_1634_);
lean_dec_ref(v___x_1633_);
lean_dec_ref(v___x_1630_);
lean_dec(v_cat_x3f_1629_);
lean_dec_ref(v___f_1628_);
lean_dec(v_expty_x3f_1627_);
lean_dec(v_attrKind_1626_);
lean_dec(v___x_1625_);
lean_dec(v___x_1624_);
v_a_1743_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1750_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1750_ == 0)
{
v___x_1745_ = v___x_1740_;
v_isShared_1746_ = v_isSharedCheck_1750_;
goto v_resetjp_1744_;
}
else
{
lean_inc(v_a_1743_);
lean_dec(v___x_1740_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1750_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v___x_1748_; 
if (v_isShared_1746_ == 0)
{
v___x_1748_ = v___x_1745_;
goto v_reusejp_1747_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v_a_1743_);
v___x_1748_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1747_;
}
v_reusejp_1747_:
{
return v___x_1748_;
}
}
}
v___jp_1649_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1665_; 
lean_inc_ref_n(v___y_1653_, 2);
v___x_1658_ = l_Array_append___redArg(v___y_1653_, v___y_1657_);
lean_dec_ref(v___y_1657_);
lean_inc_n(v___y_1650_, 2);
lean_inc_n(v___x_1648_, 3);
v___x_1659_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1648_);
lean_ctor_set(v___x_1659_, 1, v___y_1650_);
lean_ctor_set(v___x_1659_, 2, v___x_1658_);
v___x_1660_ = l_Array_append___redArg(v___y_1653_, v_alts_1638_);
v___x_1661_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1648_);
lean_ctor_set(v___x_1661_, 1, v___y_1650_);
lean_ctor_set(v___x_1661_, 2, v___x_1660_);
v___x_1662_ = l_Lean_Syntax_node1(v___x_1648_, v___x_1624_, v___x_1661_);
v___x_1663_ = l_Lean_Syntax_node8(v___x_1648_, v___x_1625_, v___y_1656_, v___y_1651_, v_attrKind_1626_, v___y_1652_, v___y_1654_, v___y_1655_, v___x_1659_, v___x_1662_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 0, v___x_1663_);
v___x_1665_ = v___x_1645_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
v___jp_1667_:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
lean_inc_ref(v___y_1671_);
v___x_1675_ = l_Array_append___redArg(v___y_1671_, v___y_1674_);
lean_dec_ref(v___y_1674_);
lean_inc(v___y_1668_);
lean_inc(v___x_1648_);
v___x_1676_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1676_, 0, v___x_1648_);
lean_ctor_set(v___x_1676_, 1, v___y_1668_);
lean_ctor_set(v___x_1676_, 2, v___x_1675_);
if (lean_obj_tag(v_expty_x3f_1627_) == 1)
{
lean_object* v_val_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
lean_dec_ref(v___f_1628_);
v_val_1677_ = lean_ctor_get(v_expty_x3f_1627_, 0);
lean_inc(v_val_1677_);
lean_dec_ref_known(v_expty_x3f_1627_, 1);
v___x_1678_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__0));
lean_inc(v___x_1648_);
v___x_1679_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1648_);
lean_ctor_set(v___x_1679_, 1, v___x_1678_);
v___x_1680_ = l_Array_mkArray2___redArg(v___x_1679_, v_val_1677_);
v___y_1650_ = v___y_1668_;
v___y_1651_ = v___y_1669_;
v___y_1652_ = v___y_1670_;
v___y_1653_ = v___y_1671_;
v___y_1654_ = v___y_1672_;
v___y_1655_ = v___x_1676_;
v___y_1656_ = v___y_1673_;
v___y_1657_ = v___x_1680_;
goto v___jp_1649_;
}
else
{
lean_object* v___x_1681_; 
v___x_1681_ = lean_apply_1(v___f_1628_, v_expty_x3f_1627_);
v___y_1650_ = v___y_1668_;
v___y_1651_ = v___y_1669_;
v___y_1652_ = v___y_1670_;
v___y_1653_ = v___y_1671_;
v___y_1654_ = v___y_1672_;
v___y_1655_ = v___x_1676_;
v___y_1656_ = v___y_1673_;
v___y_1657_ = v___x_1681_;
goto v___jp_1649_;
}
}
v___jp_1682_:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
lean_inc_ref(v___y_1686_);
v___x_1689_ = l_Array_append___redArg(v___y_1686_, v___y_1688_);
lean_dec_ref(v___y_1688_);
lean_inc(v___y_1683_);
lean_inc(v___x_1648_);
v___x_1690_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1690_, 0, v___x_1648_);
lean_ctor_set(v___x_1690_, 1, v___y_1683_);
lean_ctor_set(v___x_1690_, 2, v___x_1689_);
if (lean_obj_tag(v_cat_x3f_1629_) == 1)
{
lean_object* v_val_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
v_val_1691_ = lean_ctor_get(v_cat_x3f_1629_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v_cat_x3f_1629_, 1);
v___x_1692_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
lean_inc(v___x_1648_);
v___x_1693_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1648_);
lean_ctor_set(v___x_1693_, 1, v___x_1692_);
v___x_1694_ = l_Array_mkArray2___redArg(v___x_1693_, v_val_1691_);
v___y_1668_ = v___y_1683_;
v___y_1669_ = v___y_1684_;
v___y_1670_ = v___y_1685_;
v___y_1671_ = v___y_1686_;
v___y_1672_ = v___x_1690_;
v___y_1673_ = v___y_1687_;
v___y_1674_ = v___x_1694_;
goto v___jp_1667_;
}
else
{
lean_object* v___x_1695_; 
lean_inc_ref(v___f_1628_);
v___x_1695_ = lean_apply_1(v___f_1628_, v_cat_x3f_1629_);
v___y_1668_ = v___y_1683_;
v___y_1669_ = v___y_1684_;
v___y_1670_ = v___y_1685_;
v___y_1671_ = v___y_1686_;
v___y_1672_ = v___x_1690_;
v___y_1673_ = v___y_1687_;
v___y_1674_ = v___x_1695_;
goto v___jp_1667_;
}
}
v___jp_1696_:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_inc_ref(v___y_1698_);
v___x_1701_ = l_Array_append___redArg(v___y_1698_, v___y_1700_);
lean_dec_ref(v___y_1700_);
lean_inc(v___y_1697_);
lean_inc_n(v___x_1648_, 2);
v___x_1702_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1702_, 0, v___x_1648_);
lean_ctor_set(v___x_1702_, 1, v___y_1697_);
lean_ctor_set(v___x_1702_, 2, v___x_1701_);
v___x_1703_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1648_);
lean_ctor_set(v___x_1703_, 1, v___x_1630_);
if (!lean_is_scalar(v_kind_x3f_1637_))
{
lean_object* v_val_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v_val_1705_ = lean_ctor_get(v_kind_x3f_1637_, 0);
lean_inc(v_val_1705_);
lean_dec_ref_known(v_kind_x3f_1637_, 1);
v___x_1706_ = l_Lean_mkIdent(v_val_1705_);
v___x_1707_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__1));
lean_inc_n(v___x_1648_, 4);
v___x_1708_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1648_);
lean_ctor_set(v___x_1708_, 1, v___x_1707_);
v___x_1709_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__2));
v___x_1710_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1648_);
lean_ctor_set(v___x_1710_, 1, v___x_1709_);
v___x_1711_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_1712_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1648_);
lean_ctor_set(v___x_1712_, 1, v___x_1711_);
v___x_1713_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__3));
v___x_1714_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1648_);
lean_ctor_set(v___x_1714_, 1, v___x_1713_);
v___x_1715_ = l_Array_mkArray5___redArg(v___x_1708_, v___x_1710_, v___x_1712_, v___x_1706_, v___x_1714_);
v___y_1683_ = v___y_1697_;
v___y_1684_ = v___x_1702_;
v___y_1685_ = v___x_1703_;
v___y_1686_ = v___y_1698_;
v___y_1687_ = v___y_1699_;
v___y_1688_ = v___x_1715_;
goto v___jp_1682_;
}
else
{
lean_object* v___x_1704_; 
v___x_1704_ = lean_mk_empty_array_with_capacity(v___x_1631_);
v___y_1683_ = v___y_1697_;
v___y_1684_ = v___x_1702_;
v___y_1685_ = v___x_1703_;
v___y_1686_ = v___y_1698_;
v___y_1687_ = v___y_1699_;
v___y_1688_ = v___x_1704_;
goto v___jp_1682_;
}
}
v___jp_1716_:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; 
lean_inc_ref(v___y_1718_);
v___x_1720_ = l_Array_append___redArg(v___y_1718_, v___y_1719_);
lean_dec_ref(v___y_1719_);
lean_inc(v___y_1717_);
lean_inc(v___x_1648_);
v___x_1721_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1648_);
lean_ctor_set(v___x_1721_, 1, v___y_1717_);
lean_ctor_set(v___x_1721_, 2, v___x_1720_);
if (lean_obj_tag(v_attrs_x3f_1632_) == 1)
{
lean_object* v_val_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v_val_1722_ = lean_ctor_get(v_attrs_x3f_1632_, 0);
v___x_1723_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
v___x_1724_ = l_Lean_Name_mkStr4(v___x_1633_, v___x_1634_, v___x_1635_, v___x_1723_);
v___x_1725_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
lean_inc_n(v___x_1648_, 4);
v___x_1726_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1648_);
lean_ctor_set(v___x_1726_, 1, v___x_1725_);
lean_inc_ref(v___y_1718_);
v___x_1727_ = l_Array_append___redArg(v___y_1718_, v_val_1722_);
lean_inc(v___y_1717_);
v___x_1728_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1648_);
lean_ctor_set(v___x_1728_, 1, v___y_1717_);
lean_ctor_set(v___x_1728_, 2, v___x_1727_);
v___x_1729_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_1730_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1648_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
v___x_1731_ = l_Lean_Syntax_node3(v___x_1648_, v___x_1724_, v___x_1726_, v___x_1728_, v___x_1730_);
v___x_1732_ = l_Array_mkArray1___redArg(v___x_1731_);
v___y_1697_ = v___y_1717_;
v___y_1698_ = v___y_1718_;
v___y_1699_ = v___x_1721_;
v___y_1700_ = v___x_1732_;
goto v___jp_1696_;
}
else
{
lean_object* v___x_1733_; 
lean_dec_ref(v___x_1635_);
lean_dec_ref(v___x_1634_);
lean_dec_ref(v___x_1633_);
v___x_1733_ = lean_mk_empty_array_with_capacity(v___x_1631_);
v___y_1697_ = v___y_1717_;
v___y_1698_ = v___y_1718_;
v___y_1699_ = v___x_1721_;
v___y_1700_ = v___x_1733_;
goto v___jp_1696_;
}
}
v___jp_1734_:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_1736_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v_doc_x3f_1636_) == 1)
{
lean_object* v_val_1737_; lean_object* v___x_1738_; 
v_val_1737_ = lean_ctor_get(v_doc_x3f_1636_, 0);
lean_inc(v_val_1737_);
lean_dec_ref_known(v_doc_x3f_1636_, 1);
v___x_1738_ = l_Array_mkArray1___redArg(v_val_1737_);
v___y_1717_ = v___x_1735_;
v___y_1718_ = v___x_1736_;
v___y_1719_ = v___x_1738_;
goto v___jp_1716_;
}
else
{
lean_object* v___x_1739_; 
lean_dec(v_doc_x3f_1636_);
v___x_1739_ = lean_mk_empty_array_with_capacity(v___x_1631_);
v___y_1717_ = v___x_1735_;
v___y_1718_ = v___x_1736_;
v___y_1719_ = v___x_1739_;
goto v___jp_1716_;
}
}
}
}
else
{
lean_object* v_a_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1759_; 
lean_dec(v_kind_x3f_1637_);
lean_dec(v_doc_x3f_1636_);
lean_dec_ref(v___x_1635_);
lean_dec_ref(v___x_1634_);
lean_dec_ref(v___x_1633_);
lean_dec_ref(v___x_1630_);
lean_dec(v_cat_x3f_1629_);
lean_dec_ref(v___f_1628_);
lean_dec(v_expty_x3f_1627_);
lean_dec(v_attrKind_1626_);
lean_dec(v___x_1625_);
lean_dec(v___x_1624_);
v_a_1752_ = lean_ctor_get(v___x_1642_, 0);
v_isSharedCheck_1759_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1759_ == 0)
{
v___x_1754_ = v___x_1642_;
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_a_1752_);
lean_dec(v___x_1642_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1757_; 
if (v_isShared_1755_ == 0)
{
v___x_1757_ = v___x_1754_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_a_1752_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
return v___x_1757_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__1___boxed(lean_object** _args){
lean_object* v___x_1760_ = _args[0];
lean_object* v___x_1761_ = _args[1];
lean_object* v_attrKind_1762_ = _args[2];
lean_object* v_expty_x3f_1763_ = _args[3];
lean_object* v___f_1764_ = _args[4];
lean_object* v_cat_x3f_1765_ = _args[5];
lean_object* v___x_1766_ = _args[6];
lean_object* v___x_1767_ = _args[7];
lean_object* v_attrs_x3f_1768_ = _args[8];
lean_object* v___x_1769_ = _args[9];
lean_object* v___x_1770_ = _args[10];
lean_object* v___x_1771_ = _args[11];
lean_object* v_doc_x3f_1772_ = _args[12];
lean_object* v_kind_x3f_1773_ = _args[13];
lean_object* v_alts_1774_ = _args[14];
lean_object* v___y_1775_ = _args[15];
lean_object* v___y_1776_ = _args[16];
lean_object* v___y_1777_ = _args[17];
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_Lean_Elab_Command_elabElabRules___lam__1(v___x_1760_, v___x_1761_, v_attrKind_1762_, v_expty_x3f_1763_, v___f_1764_, v_cat_x3f_1765_, v___x_1766_, v___x_1767_, v_attrs_x3f_1768_, v___x_1769_, v___x_1770_, v___x_1771_, v_doc_x3f_1772_, v_kind_x3f_1773_, v_alts_1774_, v___y_1775_, v___y_1776_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec_ref(v_alts_1774_);
lean_dec(v_attrs_x3f_1768_);
lean_dec(v___x_1767_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__2(lean_object* v___f_1806_, lean_object* v_stx_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1811_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_1812_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_1813_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0));
v___x_1814_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__0));
lean_inc(v_stx_1807_);
v___x_1815_ = l_Lean_Syntax_isOfKind(v_stx_1807_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; 
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1816_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1816_;
}
else
{
lean_object* v___x_1817_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v_expty_x3f_1825_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v___y_1857_; lean_object* v___y_1858_; lean_object* v___y_1859_; lean_object* v_cat_x3f_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1872_; lean_object* v___y_1873_; lean_object* v___y_1874_; lean_object* v___y_1875_; lean_object* v___y_1876_; lean_object* v___y_1877_; lean_object* v_expty_x3f_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v_cat_x3f_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1939_; lean_object* v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v_attrs_x3f_1943_; lean_object* v_doc_x3f_1974_; lean_object* v___y_1975_; lean_object* v___y_1976_; lean_object* v___x_1990_; uint8_t v___x_1991_; 
v___x_1817_ = lean_unsigned_to_nat(0u);
v___x_1990_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1817_);
v___x_1991_ = l_Lean_Syntax_isNone(v___x_1990_);
if (v___x_1991_ == 0)
{
lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1992_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1990_);
v___x_1993_ = l_Lean_Syntax_matchesNull(v___x_1990_, v___x_1992_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; 
lean_dec(v___x_1990_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1994_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1994_;
}
else
{
lean_object* v_doc_x3f_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v_doc_x3f_1995_ = l_Lean_Syntax_getArg(v___x_1990_, v___x_1817_);
lean_dec(v___x_1990_);
v___x_1996_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__6));
lean_inc(v_doc_x3f_1995_);
v___x_1997_ = l_Lean_Syntax_isOfKind(v_doc_x3f_1995_, v___x_1996_);
if (v___x_1997_ == 0)
{
lean_object* v___x_1998_; 
lean_dec(v_doc_x3f_1995_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1998_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1998_;
}
else
{
lean_object* v___x_1999_; 
v___x_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1999_, 0, v_doc_x3f_1995_);
v_doc_x3f_1974_ = v___x_1999_;
v___y_1975_ = v___y_1808_;
v___y_1976_ = v___y_1809_;
goto v___jp_1973_;
}
}
}
else
{
lean_object* v___x_2000_; 
lean_dec(v___x_1990_);
v___x_2000_ = lean_box(0);
v_doc_x3f_1974_ = v___x_2000_;
v___y_1975_ = v___y_1808_;
v___y_1976_ = v___y_1809_;
goto v___jp_1973_;
}
v___jp_1818_:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1826_ = lean_unsigned_to_nat(7u);
v___x_1827_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1826_);
lean_dec(v_stx_1807_);
v___x_1828_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1829_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__1));
lean_inc(v___x_1827_);
v___x_1830_ = l_Lean_Syntax_isOfKind(v___x_1827_, v___x_1829_);
if (v___x_1830_ == 0)
{
lean_object* v___x_1831_; 
lean_dec(v___x_1827_);
lean_dec(v_expty_x3f_1825_);
lean_dec(v___y_1823_);
lean_dec(v___y_1822_);
lean_dec(v___y_1820_);
lean_dec(v___y_1819_);
lean_dec_ref(v___f_1806_);
v___x_1831_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1831_;
}
else
{
lean_object* v___f_1832_; lean_object* v___x_1833_; lean_object* v_alts_1834_; lean_object* v___x_1835_; 
v___f_1832_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabElabRules___lam__1___boxed), 18, 13);
lean_closure_set(v___f_1832_, 0, v___x_1829_);
lean_closure_set(v___f_1832_, 1, v___x_1814_);
lean_closure_set(v___f_1832_, 2, v___y_1819_);
lean_closure_set(v___f_1832_, 3, v_expty_x3f_1825_);
lean_closure_set(v___f_1832_, 4, v___f_1806_);
lean_closure_set(v___f_1832_, 5, v___y_1820_);
lean_closure_set(v___f_1832_, 6, v___x_1813_);
lean_closure_set(v___f_1832_, 7, v___x_1817_);
lean_closure_set(v___f_1832_, 8, v___y_1823_);
lean_closure_set(v___f_1832_, 9, v___x_1811_);
lean_closure_set(v___f_1832_, 10, v___x_1812_);
lean_closure_set(v___f_1832_, 11, v___x_1828_);
lean_closure_set(v___f_1832_, 12, v___y_1822_);
v___x_1833_ = l_Lean_Syntax_getArg(v___x_1827_, v___x_1817_);
lean_dec(v___x_1827_);
v_alts_1834_ = l_Lean_Syntax_getArgs(v___x_1833_);
lean_dec(v___x_1833_);
v___x_1835_ = l_Lean_Elab_Command_expandNoKindMacroRulesAux(v_alts_1834_, v___x_1813_, v___f_1832_, v___y_1824_, v___y_1821_);
lean_dec_ref(v_alts_1834_);
if (lean_ptr_tag(v___x_1835_) == 0)
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1845_; 
v_a_1836_ = lean_ctor_get(v___x_1835_, 0);
v_isSharedCheck_1845_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1845_ == 0)
{
v___x_1838_ = v___x_1835_;
v_isShared_1839_ = v_isSharedCheck_1845_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1835_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1845_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1843_; 
v___x_1840_ = lean_box(0);
v___x_1841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1840_);
lean_ctor_set(v___x_1841_, 1, v_a_1836_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 0, v___x_1841_);
v___x_1843_ = v___x_1838_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v___x_1841_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
return v___x_1843_;
}
}
}
else
{
lean_object* v_a_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1853_; 
v_a_1846_ = lean_ctor_get(v___x_1835_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1848_ = v___x_1835_;
v_isShared_1849_ = v_isSharedCheck_1853_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_a_1846_);
lean_dec(v___x_1835_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1853_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1851_; 
if (v_isShared_1849_ == 0)
{
v___x_1851_ = v___x_1848_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_a_1846_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
}
}
v___jp_1854_:
{
lean_object* v___x_1863_; lean_object* v___x_1864_; uint8_t v___x_1865_; 
v___x_1863_ = lean_unsigned_to_nat(6u);
v___x_1864_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1863_);
v___x_1865_ = l_Lean_Syntax_isNone(v___x_1864_);
if (v___x_1865_ == 0)
{
uint8_t v___x_1866_; 
lean_inc(v___x_1864_);
v___x_1866_ = l_Lean_Syntax_matchesNull(v___x_1864_, v___y_1859_);
if (v___x_1866_ == 0)
{
lean_object* v___x_1867_; 
lean_dec(v___x_1864_);
lean_dec(v_cat_x3f_1860_);
lean_dec(v___y_1857_);
lean_dec(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1867_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1867_;
}
else
{
lean_object* v_expty_x3f_1868_; lean_object* v___x_1869_; 
v_expty_x3f_1868_ = l_Lean_Syntax_getArg(v___x_1864_, v___y_1858_);
lean_dec(v___x_1864_);
v___x_1869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1869_, 0, v_expty_x3f_1868_);
v___y_1819_ = v___y_1855_;
v___y_1820_ = v_cat_x3f_1860_;
v___y_1821_ = v___y_1862_;
v___y_1822_ = v___y_1856_;
v___y_1823_ = v___y_1857_;
v___y_1824_ = v___y_1861_;
v_expty_x3f_1825_ = v___x_1869_;
goto v___jp_1818_;
}
}
else
{
lean_object* v___x_1870_; 
lean_dec(v___x_1864_);
v___x_1870_ = lean_box(0);
v___y_1819_ = v___y_1855_;
v___y_1820_ = v_cat_x3f_1860_;
v___y_1821_ = v___y_1862_;
v___y_1822_ = v___y_1856_;
v___y_1823_ = v___y_1857_;
v___y_1824_ = v___y_1861_;
v_expty_x3f_1825_ = v___x_1870_;
goto v___jp_1818_;
}
}
v___jp_1871_:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; uint8_t v___x_1885_; 
v___x_1881_ = lean_unsigned_to_nat(7u);
v___x_1882_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1881_);
lean_dec(v_stx_1807_);
v___x_1883_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
lean_inc_ref(v___y_1876_);
v___x_1884_ = l_Lean_Name_mkStr4(v___x_1811_, v___x_1812_, v___y_1876_, v___x_1883_);
lean_inc(v___x_1882_);
v___x_1885_ = l_Lean_Syntax_isOfKind(v___x_1882_, v___x_1884_);
lean_dec(v___x_1884_);
if (v___x_1885_ == 0)
{
lean_object* v___x_1886_; 
lean_dec(v___x_1882_);
lean_dec(v_expty_x3f_1878_);
lean_dec(v___y_1877_);
lean_dec(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec(v___y_1873_);
lean_dec(v___y_1872_);
v___x_1886_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1886_;
}
else
{
lean_object* v___x_1887_; lean_object* v_alts_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1887_ = l_Lean_Syntax_getArg(v___x_1882_, v___x_1817_);
lean_dec(v___x_1882_);
v_alts_1888_ = l_Lean_Syntax_getArgs(v___x_1887_);
lean_dec(v___x_1887_);
v___x_1889_ = l_Lean_TSyntax_getId(v___y_1873_);
lean_dec(v___y_1873_);
v___x_1890_ = l_Lean_Elab_Command_resolveSyntaxKind(v___x_1889_, v___y_1879_, v___y_1880_);
if (lean_ptr_tag(v___x_1890_) == 0)
{
lean_object* v_a_1891_; lean_object* v___x_1892_; 
v_a_1891_ = lean_ctor_get(v___x_1890_, 0);
lean_inc_n(v_a_1891_, 2);
lean_dec_ref_known(v___x_1890_, 1);
v___x_1892_ = l_Lean_Elab_Command_elabElabRulesAux(v___y_1875_, v___y_1877_, v___y_1872_, v_a_1891_, v___y_1874_, v_expty_x3f_1878_, v_alts_1888_, v___y_1879_, v___y_1880_);
lean_dec(v___y_1874_);
lean_dec(v___y_1877_);
if (lean_ptr_tag(v___x_1892_) == 0)
{
lean_object* v_a_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1902_; 
v_a_1893_ = lean_ctor_get(v___x_1892_, 0);
v_isSharedCheck_1902_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1895_ = v___x_1892_;
v_isShared_1896_ = v_isSharedCheck_1902_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_a_1893_);
lean_dec(v___x_1892_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1902_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1900_; 
v___x_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1897_, 0, v_a_1891_);
v___x_1898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1897_);
lean_ctor_set(v___x_1898_, 1, v_a_1893_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 0, v___x_1898_);
v___x_1900_ = v___x_1895_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v___x_1898_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
else
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1910_; 
lean_dec(v_a_1891_);
v_a_1903_ = lean_ctor_get(v___x_1892_, 0);
v_isSharedCheck_1910_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1910_ == 0)
{
v___x_1905_ = v___x_1892_;
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1892_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1908_; 
if (v_isShared_1906_ == 0)
{
v___x_1908_ = v___x_1905_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v_a_1903_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
}
}
else
{
lean_object* v_a_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1918_; 
lean_dec_ref(v_alts_1888_);
lean_dec(v_expty_x3f_1878_);
lean_dec(v___y_1877_);
lean_dec(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec(v___y_1872_);
v_a_1911_ = lean_ctor_get(v___x_1890_, 0);
v_isSharedCheck_1918_ = !lean_is_exclusive(v___x_1890_);
if (v_isSharedCheck_1918_ == 0)
{
v___x_1913_ = v___x_1890_;
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_a_1911_);
lean_dec(v___x_1890_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1916_; 
if (v_isShared_1914_ == 0)
{
v___x_1916_ = v___x_1913_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_a_1911_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
return v___x_1916_;
}
}
}
}
}
v___jp_1919_:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; uint8_t v___x_1932_; 
v___x_1930_ = lean_unsigned_to_nat(6u);
v___x_1931_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1930_);
v___x_1932_ = l_Lean_Syntax_isNone(v___x_1931_);
if (v___x_1932_ == 0)
{
uint8_t v___x_1933_; 
lean_inc(v___x_1931_);
v___x_1933_ = l_Lean_Syntax_matchesNull(v___x_1931_, v___y_1923_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; 
lean_dec(v___x_1931_);
lean_dec(v_cat_x3f_1927_);
lean_dec(v___y_1926_);
lean_dec(v___y_1924_);
lean_dec(v___y_1922_);
lean_dec(v___y_1921_);
lean_dec(v_stx_1807_);
v___x_1934_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1934_;
}
else
{
lean_object* v_expty_x3f_1935_; lean_object* v___x_1936_; 
v_expty_x3f_1935_ = l_Lean_Syntax_getArg(v___x_1931_, v___y_1920_);
lean_dec(v___x_1931_);
v___x_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1936_, 0, v_expty_x3f_1935_);
v___y_1872_ = v___y_1921_;
v___y_1873_ = v___y_1922_;
v___y_1874_ = v_cat_x3f_1927_;
v___y_1875_ = v___y_1924_;
v___y_1876_ = v___y_1925_;
v___y_1877_ = v___y_1926_;
v_expty_x3f_1878_ = v___x_1936_;
v___y_1879_ = v___y_1928_;
v___y_1880_ = v___y_1929_;
goto v___jp_1871_;
}
}
else
{
lean_object* v___x_1937_; 
lean_dec(v___x_1931_);
v___x_1937_ = lean_box(0);
v___y_1872_ = v___y_1921_;
v___y_1873_ = v___y_1922_;
v___y_1874_ = v_cat_x3f_1927_;
v___y_1875_ = v___y_1924_;
v___y_1876_ = v___y_1925_;
v___y_1877_ = v___y_1926_;
v_expty_x3f_1878_ = v___x_1937_;
v___y_1879_ = v___y_1928_;
v___y_1880_ = v___y_1929_;
goto v___jp_1871_;
}
}
v___jp_1938_:
{
lean_object* v___x_1944_; lean_object* v_attrKind_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; uint8_t v___x_1948_; 
v___x_1944_ = lean_unsigned_to_nat(2u);
v_attrKind_1945_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1944_);
v___x_1946_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_1947_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__3));
lean_inc(v_attrKind_1945_);
v___x_1948_ = l_Lean_Syntax_isOfKind(v_attrKind_1945_, v___x_1947_);
if (v___x_1948_ == 0)
{
lean_object* v___x_1949_; 
lean_dec(v_attrKind_1945_);
lean_dec(v_attrs_x3f_1943_);
lean_dec(v___y_1941_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1949_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1949_;
}
else
{
lean_object* v___x_1950_; lean_object* v___x_1951_; uint8_t v___x_1952_; 
v___x_1950_ = lean_unsigned_to_nat(4u);
v___x_1951_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1950_);
lean_inc(v___x_1951_);
v___x_1952_ = l_Lean_Syntax_matchesNull(v___x_1951_, v___x_1817_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; uint8_t v___x_1954_; 
lean_dec_ref(v___f_1806_);
v___x_1953_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_1951_);
v___x_1954_ = l_Lean_Syntax_matchesNull(v___x_1951_, v___x_1953_);
if (v___x_1954_ == 0)
{
lean_object* v___x_1955_; 
lean_dec(v___x_1951_);
lean_dec(v_attrKind_1945_);
lean_dec(v_attrs_x3f_1943_);
lean_dec(v___y_1941_);
lean_dec(v_stx_1807_);
v___x_1955_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1955_;
}
else
{
lean_object* v___x_1956_; lean_object* v_kind_1957_; lean_object* v___x_1958_; uint8_t v___x_1959_; 
v___x_1956_ = lean_unsigned_to_nat(3u);
v_kind_1957_ = l_Lean_Syntax_getArg(v___x_1951_, v___x_1956_);
lean_dec(v___x_1951_);
v___x_1958_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1953_);
v___x_1959_ = l_Lean_Syntax_isNone(v___x_1958_);
if (v___x_1959_ == 0)
{
uint8_t v___x_1960_; 
lean_inc(v___x_1958_);
v___x_1960_ = l_Lean_Syntax_matchesNull(v___x_1958_, v___x_1944_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; 
lean_dec(v___x_1958_);
lean_dec(v_kind_1957_);
lean_dec(v_attrKind_1945_);
lean_dec(v_attrs_x3f_1943_);
lean_dec(v___y_1941_);
lean_dec(v_stx_1807_);
v___x_1961_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1961_;
}
else
{
lean_object* v_cat_x3f_1962_; lean_object* v___x_1963_; 
v_cat_x3f_1962_ = l_Lean_Syntax_getArg(v___x_1958_, v___y_1942_);
lean_dec(v___x_1958_);
v___x_1963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1963_, 0, v_cat_x3f_1962_);
v___y_1920_ = v___y_1942_;
v___y_1921_ = v_attrKind_1945_;
v___y_1922_ = v_kind_1957_;
v___y_1923_ = v___x_1944_;
v___y_1924_ = v___y_1941_;
v___y_1925_ = v___x_1946_;
v___y_1926_ = v_attrs_x3f_1943_;
v_cat_x3f_1927_ = v___x_1963_;
v___y_1928_ = v___y_1940_;
v___y_1929_ = v___y_1939_;
goto v___jp_1919_;
}
}
else
{
lean_object* v___x_1964_; 
lean_dec(v___x_1958_);
v___x_1964_ = lean_box(0);
v___y_1920_ = v___y_1942_;
v___y_1921_ = v_attrKind_1945_;
v___y_1922_ = v_kind_1957_;
v___y_1923_ = v___x_1944_;
v___y_1924_ = v___y_1941_;
v___y_1925_ = v___x_1946_;
v___y_1926_ = v_attrs_x3f_1943_;
v_cat_x3f_1927_ = v___x_1964_;
v___y_1928_ = v___y_1940_;
v___y_1929_ = v___y_1939_;
goto v___jp_1919_;
}
}
}
else
{
lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
lean_dec(v___x_1951_);
v___x_1965_ = lean_unsigned_to_nat(5u);
v___x_1966_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1965_);
v___x_1967_ = l_Lean_Syntax_isNone(v___x_1966_);
if (v___x_1967_ == 0)
{
uint8_t v___x_1968_; 
lean_inc(v___x_1966_);
v___x_1968_ = l_Lean_Syntax_matchesNull(v___x_1966_, v___x_1944_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; 
lean_dec(v___x_1966_);
lean_dec(v_attrKind_1945_);
lean_dec(v_attrs_x3f_1943_);
lean_dec(v___y_1941_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1969_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1969_;
}
else
{
lean_object* v_cat_x3f_1970_; lean_object* v___x_1971_; 
v_cat_x3f_1970_ = l_Lean_Syntax_getArg(v___x_1966_, v___y_1942_);
lean_dec(v___x_1966_);
v___x_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1971_, 0, v_cat_x3f_1970_);
v___y_1855_ = v_attrKind_1945_;
v___y_1856_ = v___y_1941_;
v___y_1857_ = v_attrs_x3f_1943_;
v___y_1858_ = v___y_1942_;
v___y_1859_ = v___x_1944_;
v_cat_x3f_1860_ = v___x_1971_;
v___y_1861_ = v___y_1940_;
v___y_1862_ = v___y_1939_;
goto v___jp_1854_;
}
}
else
{
lean_object* v___x_1972_; 
lean_dec(v___x_1966_);
v___x_1972_ = lean_box(0);
v___y_1855_ = v_attrKind_1945_;
v___y_1856_ = v___y_1941_;
v___y_1857_ = v_attrs_x3f_1943_;
v___y_1858_ = v___y_1942_;
v___y_1859_ = v___x_1944_;
v_cat_x3f_1860_ = v___x_1972_;
v___y_1861_ = v___y_1940_;
v___y_1862_ = v___y_1939_;
goto v___jp_1854_;
}
}
}
}
v___jp_1973_:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1977_ = lean_unsigned_to_nat(1u);
v___x_1978_ = l_Lean_Syntax_getArg(v_stx_1807_, v___x_1977_);
v___x_1979_ = l_Lean_Syntax_isNone(v___x_1978_);
if (v___x_1979_ == 0)
{
uint8_t v___x_1980_; 
lean_inc(v___x_1978_);
v___x_1980_ = l_Lean_Syntax_matchesNull(v___x_1978_, v___x_1977_);
if (v___x_1980_ == 0)
{
lean_object* v___x_1981_; 
lean_dec(v___x_1978_);
lean_dec(v_doc_x3f_1974_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1981_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1981_;
}
else
{
lean_object* v___x_1982_; lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1982_ = l_Lean_Syntax_getArg(v___x_1978_, v___x_1817_);
lean_dec(v___x_1978_);
v___x_1983_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__4));
lean_inc(v___x_1982_);
v___x_1984_ = l_Lean_Syntax_isOfKind(v___x_1982_, v___x_1983_);
if (v___x_1984_ == 0)
{
lean_object* v___x_1985_; 
lean_dec(v___x_1982_);
lean_dec(v_doc_x3f_1974_);
lean_dec(v_stx_1807_);
lean_dec_ref(v___f_1806_);
v___x_1985_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_1985_;
}
else
{
lean_object* v___x_1986_; lean_object* v_attrs_x3f_1987_; lean_object* v___x_1988_; 
v___x_1986_ = l_Lean_Syntax_getArg(v___x_1982_, v___x_1977_);
lean_dec(v___x_1982_);
v_attrs_x3f_1987_ = l_Lean_Syntax_getArgs(v___x_1986_);
lean_dec(v___x_1986_);
v___x_1988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1988_, 0, v_attrs_x3f_1987_);
v___y_1939_ = v___y_1976_;
v___y_1940_ = v___y_1975_;
v___y_1941_ = v_doc_x3f_1974_;
v___y_1942_ = v___x_1977_;
v_attrs_x3f_1943_ = v___x_1988_;
goto v___jp_1938_;
}
}
}
else
{
lean_object* v___x_1989_; 
lean_dec(v___x_1978_);
v___x_1989_ = lean_box(0);
v___y_1939_ = v___y_1976_;
v___y_1940_ = v___y_1975_;
v___y_1941_ = v_doc_x3f_1974_;
v___y_1942_ = v___x_1977_;
v_attrs_x3f_1943_ = v___x_1989_;
goto v___jp_1938_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___lam__2___boxed(lean_object* v___f_2001_, lean_object* v_stx_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_){
_start:
{
lean_object* v_res_2006_; 
v_res_2006_ = l_Lean_Elab_Command_elabElabRules___lam__2(v___f_2001_, v_stx_2002_, v___y_2003_, v___y_2004_);
lean_dec(v___y_2004_);
lean_dec_ref(v___y_2003_);
return v_res_2006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules(lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v___f_2014_; lean_object* v___x_2015_; 
v___f_2014_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___closed__1));
v___x_2015_ = l_Lean_Elab_Command_adaptRulesExpander(v___f_2014_, v_a_2010_, v_a_2011_, v_a_2012_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElabRules___boxed(lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_){
_start:
{
lean_object* v_res_2020_; 
v_res_2020_ = l_Lean_Elab_Command_elabElabRules(v_a_2016_, v_a_2017_, v_a_2018_);
lean_dec(v_a_2018_);
lean_dec_ref(v_a_2017_);
return v_res_2020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1(){
_start:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2028_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_2029_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__0));
v___x_2030_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1));
v___x_2031_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabElabRules___boxed), 4, 0);
v___x_2032_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2028_, v___x_2029_, v___x_2030_, v___x_2031_);
return v___x_2032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___boxed(lean_object* v_a_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1();
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3(){
_start:
{
lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2061_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1___closed__1));
v___x_2062_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___closed__6));
v___x_2063_ = l_Lean_addBuiltinDeclarationRanges(v___x_2061_, v___x_2062_);
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3___boxed(lean_object* v_a_2064_){
_start:
{
lean_object* v_res_2065_; 
v_res_2065_ = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3();
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(size_t v_sz_2066_, size_t v_i_2067_, lean_object* v_bs_2068_){
_start:
{
uint8_t v___x_2069_; 
v___x_2069_ = lean_usize_dec_lt(v_i_2067_, v_sz_2066_);
if (v___x_2069_ == 0)
{
return v_bs_2068_;
}
else
{
lean_object* v_v_2070_; lean_object* v___x_2071_; lean_object* v_bs_x27_2072_; size_t v___x_2073_; size_t v___x_2074_; lean_object* v___x_2075_; 
v_v_2070_ = lean_array_uget(v_bs_2068_, v_i_2067_);
v___x_2071_ = lean_unsigned_to_nat(0u);
v_bs_x27_2072_ = lean_array_uset(v_bs_2068_, v_i_2067_, v___x_2071_);
v___x_2073_ = ((size_t)1ULL);
v___x_2074_ = lean_usize_add(v_i_2067_, v___x_2073_);
v___x_2075_ = lean_array_uset(v_bs_x27_2072_, v_i_2067_, v_v_2070_);
v_i_2067_ = v___x_2074_;
v_bs_2068_ = v___x_2075_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2___boxed(lean_object* v_sz_2077_, lean_object* v_i_2078_, lean_object* v_bs_2079_){
_start:
{
size_t v_sz_boxed_2080_; size_t v_i_boxed_2081_; lean_object* v_res_2082_; 
v_sz_boxed_2080_ = lean_unbox_usize(v_sz_2077_);
lean_dec(v_sz_2077_);
v_i_boxed_2081_ = lean_unbox_usize(v_i_2078_);
lean_dec(v_i_2078_);
v_res_2082_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(v_sz_boxed_2080_, v_i_boxed_2081_, v_bs_2079_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(size_t v_sz_2083_, size_t v_i_2084_, lean_object* v_bs_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
uint8_t v___x_2089_; 
v___x_2089_ = lean_usize_dec_lt(v_i_2084_, v_sz_2083_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; 
v___x_2090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2090_, 0, v_bs_2085_);
return v___x_2090_;
}
else
{
lean_object* v_v_2091_; lean_object* v___x_2092_; lean_object* v_bs_x27_2093_; lean_object* v___x_2094_; 
v_v_2091_ = lean_array_uget(v_bs_2085_, v_i_2084_);
v___x_2092_ = lean_unsigned_to_nat(0u);
v_bs_x27_2093_ = lean_array_uset(v_bs_2085_, v_i_2084_, v___x_2092_);
v___x_2094_ = l_Lean_Elab_Command_expandMacroArg(v_v_2091_, v___y_2086_, v___y_2087_);
if (lean_ptr_tag(v___x_2094_) == 0)
{
lean_object* v_a_2095_; size_t v___x_2096_; size_t v___x_2097_; lean_object* v___x_2098_; 
v_a_2095_ = lean_ctor_get(v___x_2094_, 0);
lean_inc(v_a_2095_);
lean_dec_ref_known(v___x_2094_, 1);
v___x_2096_ = ((size_t)1ULL);
v___x_2097_ = lean_usize_add(v_i_2084_, v___x_2096_);
v___x_2098_ = lean_array_uset(v_bs_x27_2093_, v_i_2084_, v_a_2095_);
v_i_2084_ = v___x_2097_;
v_bs_2085_ = v___x_2098_;
goto _start;
}
else
{
lean_object* v_a_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2107_; 
lean_dec_ref(v_bs_x27_2093_);
v_a_2100_ = lean_ctor_get(v___x_2094_, 0);
v_isSharedCheck_2107_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2107_ == 0)
{
v___x_2102_ = v___x_2094_;
v_isShared_2103_ = v_isSharedCheck_2107_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_a_2100_);
lean_dec(v___x_2094_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2107_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2105_; 
if (v_isShared_2103_ == 0)
{
v___x_2105_ = v___x_2102_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v_a_2100_);
v___x_2105_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
return v___x_2105_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1___boxed(lean_object* v_sz_2108_, lean_object* v_i_2109_, lean_object* v_bs_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
size_t v_sz_boxed_2114_; size_t v_i_boxed_2115_; lean_object* v_res_2116_; 
v_sz_boxed_2114_ = lean_unbox_usize(v_sz_2108_);
lean_dec(v_sz_2108_);
v_i_boxed_2115_ = lean_unbox_usize(v_i_2109_);
lean_dec(v_i_2109_);
v_res_2116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(v_sz_boxed_2114_, v_i_boxed_2115_, v_bs_2110_, v___y_2111_, v___y_2112_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
return v_res_2116_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(lean_object* v_keys_2117_, lean_object* v_k_2118_, uint8_t v_miss_2119_, size_t v_i_2120_){
_start:
{
size_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2121_ = lean_array_size(v_keys_2117_);
v___x_2122_ = lean_usize_dec_lt(v_i_2120_, v___x_2121_);
if (v___x_2122_ == 0)
{
return v_miss_2119_;
}
else
{
lean_object* v_key_2123_; uint8_t v___x_2124_; 
v_key_2123_ = lean_array_uget_borrowed(v_keys_2117_, v_i_2120_);
v___x_2124_ = l_Lean_instBEqExtraModUse_beq(v_k_2118_, v_key_2123_);
if (v___x_2124_ == 0)
{
size_t v___x_2125_; size_t v___x_2126_; 
v___x_2125_ = ((size_t)1ULL);
v___x_2126_ = lean_usize_add(v_i_2120_, v___x_2125_);
v_i_2120_ = v___x_2126_;
goto _start;
}
else
{
return v___x_2124_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg___boxed(lean_object* v_keys_2128_, lean_object* v_k_2129_, lean_object* v_miss_2130_, lean_object* v_i_2131_){
_start:
{
uint8_t v_miss_boxed_2132_; size_t v_i_boxed_2133_; uint8_t v_res_2134_; lean_object* v_r_2135_; 
v_miss_boxed_2132_ = lean_unbox(v_miss_2130_);
v_i_boxed_2133_ = lean_unbox_usize(v_i_2131_);
lean_dec(v_i_2131_);
v_res_2134_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(v_keys_2128_, v_k_2129_, v_miss_boxed_2132_, v_i_boxed_2133_);
lean_dec_ref(v_k_2129_);
lean_dec_ref(v_keys_2128_);
v_r_2135_ = lean_box(v_res_2134_);
return v_r_2135_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(lean_object* v_x_2136_, size_t v_x_2137_, lean_object* v_x_2138_){
_start:
{
if (lean_ptr_tag(v_x_2136_) == 0)
{
lean_object* v_es_2139_; lean_object* v___x_2140_; size_t v___x_2141_; size_t v___x_2142_; lean_object* v_j_2143_; lean_object* v___x_2144_; 
v_es_2139_ = lean_ctor_get(v_x_2136_, 0);
v___x_2140_ = lean_box(2);
v___x_2141_ = ((size_t)31ULL);
v___x_2142_ = lean_usize_land(v_x_2137_, v___x_2141_);
v_j_2143_ = lean_usize_to_nat(v___x_2142_);
v___x_2144_ = lean_array_get_borrowed(v___x_2140_, v_es_2139_, v_j_2143_);
lean_dec(v_j_2143_);
switch(lean_obj_tag(v___x_2144_))
{
case 0:
{
lean_object* v_key_2145_; uint8_t v___x_2146_; 
v_key_2145_ = lean_ctor_get(v___x_2144_, 0);
v___x_2146_ = l_Lean_instBEqExtraModUse_beq(v_x_2138_, v_key_2145_);
return v___x_2146_;
}
case 1:
{
lean_object* v_node_2147_; size_t v___x_2148_; size_t v___x_2149_; 
v_node_2147_ = lean_ctor_get(v___x_2144_, 0);
v___x_2148_ = ((size_t)5ULL);
v___x_2149_ = lean_usize_shift_right(v_x_2137_, v___x_2148_);
v_x_2136_ = v_node_2147_;
v_x_2137_ = v___x_2149_;
goto _start;
}
case 2:
{
uint8_t v___x_2151_; 
v___x_2151_ = 0;
return v___x_2151_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2152_; uint8_t v___x_2153_; size_t v_i_2154_; uint8_t v___x_2155_; 
v_ks_2152_ = lean_ctor_get(v_x_2136_, 0);
v___x_2153_ = 0;
v_i_2154_ = ((size_t)0ULL);
v___x_2155_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(v_ks_2152_, v_x_2138_, v___x_2153_, v_i_2154_);
return v___x_2155_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v_x_2156_, lean_object* v_x_2157_, lean_object* v_x_2158_){
_start:
{
size_t v_x_15439__boxed_2159_; uint8_t v_res_2160_; lean_object* v_r_2161_; 
v_x_15439__boxed_2159_ = lean_unbox_usize(v_x_2157_);
lean_dec(v_x_2157_);
v_res_2160_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(v_x_2156_, v_x_15439__boxed_2159_, v_x_2158_);
lean_dec_ref(v_x_2158_);
lean_dec_ref(v_x_2156_);
v_r_2161_ = lean_box(v_res_2160_);
return v_r_2161_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(lean_object* v_x_2162_, lean_object* v_x_2163_){
_start:
{
uint64_t v___x_2164_; size_t v___x_2165_; uint8_t v___x_2166_; 
v___x_2164_ = l_Lean_instHashableExtraModUse_hash(v_x_2163_);
v___x_2165_ = lean_uint64_to_usize(v___x_2164_);
v___x_2166_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(v_x_2162_, v___x_2165_, v_x_2163_);
return v___x_2166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg___boxed(lean_object* v_x_2167_, lean_object* v_x_2168_){
_start:
{
uint8_t v_res_2169_; lean_object* v_r_2170_; 
v_res_2169_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(v_x_2167_, v_x_2168_);
lean_dec_ref(v_x_2168_);
lean_dec_ref(v_x_2167_);
v_r_2170_ = lean_box(v_res_2169_);
return v_r_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(lean_object* v_cls_2174_, lean_object* v_msg_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
lean_object* v___x_2179_; 
v___x_2179_ = l_Lean_Elab_Command_getRef___redArg(v___y_2176_);
if (lean_ptr_tag(v___x_2179_) == 0)
{
lean_object* v_a_2180_; lean_object* v___x_2181_; lean_object* v_a_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2230_; 
v_a_2180_ = lean_ctor_get(v___x_2179_, 0);
lean_inc(v_a_2180_);
lean_dec_ref_known(v___x_2179_, 1);
v___x_2181_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Command_elabElabRulesAux_spec__4_spec__4___redArg(v_msg_2175_, v___y_2177_);
v_a_2182_ = lean_ctor_get(v___x_2181_, 0);
v_isSharedCheck_2230_ = !lean_is_exclusive(v___x_2181_);
if (v_isSharedCheck_2230_ == 0)
{
v___x_2184_ = v___x_2181_;
v_isShared_2185_ = v_isSharedCheck_2230_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_a_2182_);
lean_dec(v___x_2181_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2230_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2186_; lean_object* v_traceState_2187_; lean_object* v_env_2188_; lean_object* v_messages_2189_; lean_object* v_scopes_2190_; lean_object* v_usedQuotCtxts_2191_; lean_object* v_nextMacroScope_2192_; lean_object* v_maxRecDepth_2193_; lean_object* v_ngen_2194_; lean_object* v_auxDeclNGen_2195_; lean_object* v_infoState_2196_; lean_object* v_snapshotTasks_2197_; lean_object* v_prevLinterStates_2198_; lean_object* v_codeQualityEntryTasks_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2229_; 
v___x_2186_ = lean_st_ref_take(v___y_2177_);
v_traceState_2187_ = lean_ctor_get(v___x_2186_, 9);
v_env_2188_ = lean_ctor_get(v___x_2186_, 0);
v_messages_2189_ = lean_ctor_get(v___x_2186_, 1);
v_scopes_2190_ = lean_ctor_get(v___x_2186_, 2);
v_usedQuotCtxts_2191_ = lean_ctor_get(v___x_2186_, 3);
v_nextMacroScope_2192_ = lean_ctor_get(v___x_2186_, 4);
v_maxRecDepth_2193_ = lean_ctor_get(v___x_2186_, 5);
v_ngen_2194_ = lean_ctor_get(v___x_2186_, 6);
v_auxDeclNGen_2195_ = lean_ctor_get(v___x_2186_, 7);
v_infoState_2196_ = lean_ctor_get(v___x_2186_, 8);
v_snapshotTasks_2197_ = lean_ctor_get(v___x_2186_, 10);
v_prevLinterStates_2198_ = lean_ctor_get(v___x_2186_, 11);
v_codeQualityEntryTasks_2199_ = lean_ctor_get(v___x_2186_, 12);
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_2186_);
if (v_isSharedCheck_2229_ == 0)
{
v___x_2201_ = v___x_2186_;
v_isShared_2202_ = v_isSharedCheck_2229_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2199_);
lean_inc(v_prevLinterStates_2198_);
lean_inc(v_snapshotTasks_2197_);
lean_inc(v_traceState_2187_);
lean_inc(v_infoState_2196_);
lean_inc(v_auxDeclNGen_2195_);
lean_inc(v_ngen_2194_);
lean_inc(v_maxRecDepth_2193_);
lean_inc(v_nextMacroScope_2192_);
lean_inc(v_usedQuotCtxts_2191_);
lean_inc(v_scopes_2190_);
lean_inc(v_messages_2189_);
lean_inc(v_env_2188_);
lean_dec(v___x_2186_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2229_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
uint64_t v_tid_2203_; lean_object* v_traces_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2228_; 
v_tid_2203_ = lean_ctor_get_uint64(v_traceState_2187_, sizeof(void*)*1);
v_traces_2204_ = lean_ctor_get(v_traceState_2187_, 0);
v_isSharedCheck_2228_ = !lean_is_exclusive(v_traceState_2187_);
if (v_isSharedCheck_2228_ == 0)
{
v___x_2206_ = v_traceState_2187_;
v_isShared_2207_ = v_isSharedCheck_2228_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_traces_2204_);
lean_dec(v_traceState_2187_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2228_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; double v___x_2210_; uint8_t v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2219_; 
v___x_2208_ = lean_box(0);
v___x_2209_ = lean_box(0);
v___x_2210_ = lean_float_of_bits(0ULL);
v___x_2211_ = 0;
v___x_2212_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0));
v___x_2213_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2213_, 0, v_cls_2174_);
lean_ctor_set(v___x_2213_, 1, v___x_2209_);
lean_ctor_set(v___x_2213_, 2, v___x_2212_);
lean_ctor_set_float(v___x_2213_, sizeof(void*)*3, v___x_2210_);
lean_ctor_set_float(v___x_2213_, sizeof(void*)*3 + 8, v___x_2210_);
lean_ctor_set_uint8(v___x_2213_, sizeof(void*)*3 + 16, v___x_2211_);
v___x_2214_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__1));
v___x_2215_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2213_);
lean_ctor_set(v___x_2215_, 1, v_a_2182_);
lean_ctor_set(v___x_2215_, 2, v___x_2214_);
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v_a_2180_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
v___x_2217_ = l_Lean_PersistentArray_push___redArg(v_traces_2204_, v___x_2216_);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 0, v___x_2217_);
v___x_2219_ = v___x_2206_;
goto v_reusejp_2218_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___x_2217_);
lean_ctor_set_uint64(v_reuseFailAlloc_2227_, sizeof(void*)*1, v_tid_2203_);
v___x_2219_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2218_;
}
v_reusejp_2218_:
{
lean_object* v___x_2221_; 
if (v_isShared_2202_ == 0)
{
lean_ctor_set(v___x_2201_, 9, v___x_2219_);
v___x_2221_ = v___x_2201_;
goto v_reusejp_2220_;
}
else
{
lean_object* v_reuseFailAlloc_2226_; 
v_reuseFailAlloc_2226_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2226_, 0, v_env_2188_);
lean_ctor_set(v_reuseFailAlloc_2226_, 1, v_messages_2189_);
lean_ctor_set(v_reuseFailAlloc_2226_, 2, v_scopes_2190_);
lean_ctor_set(v_reuseFailAlloc_2226_, 3, v_usedQuotCtxts_2191_);
lean_ctor_set(v_reuseFailAlloc_2226_, 4, v_nextMacroScope_2192_);
lean_ctor_set(v_reuseFailAlloc_2226_, 5, v_maxRecDepth_2193_);
lean_ctor_set(v_reuseFailAlloc_2226_, 6, v_ngen_2194_);
lean_ctor_set(v_reuseFailAlloc_2226_, 7, v_auxDeclNGen_2195_);
lean_ctor_set(v_reuseFailAlloc_2226_, 8, v_infoState_2196_);
lean_ctor_set(v_reuseFailAlloc_2226_, 9, v___x_2219_);
lean_ctor_set(v_reuseFailAlloc_2226_, 10, v_snapshotTasks_2197_);
lean_ctor_set(v_reuseFailAlloc_2226_, 11, v_prevLinterStates_2198_);
lean_ctor_set(v_reuseFailAlloc_2226_, 12, v_codeQualityEntryTasks_2199_);
v___x_2221_ = v_reuseFailAlloc_2226_;
goto v_reusejp_2220_;
}
v_reusejp_2220_:
{
lean_object* v___x_2222_; lean_object* v___x_2224_; 
v___x_2222_ = lean_st_ref_put(v___y_2177_, v___x_2221_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 0, v___x_2208_);
v___x_2224_ = v___x_2184_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v___x_2208_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
return v___x_2224_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2238_; 
lean_dec_ref(v_msg_2175_);
lean_dec(v_cls_2174_);
v_a_2231_ = lean_ctor_get(v___x_2179_, 0);
v_isSharedCheck_2238_ = !lean_is_exclusive(v___x_2179_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2233_ = v___x_2179_;
v_isShared_2234_ = v_isSharedCheck_2238_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_a_2231_);
lean_dec(v___x_2179_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2238_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
lean_object* v___x_2236_; 
if (v_isShared_2234_ == 0)
{
v___x_2236_ = v___x_2233_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v_a_2231_);
v___x_2236_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
return v___x_2236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___boxed(lean_object* v_cls_2239_, lean_object* v_msg_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v_res_2244_; 
v_res_2244_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(v_cls_2239_, v_msg_2240_, v___y_2241_, v___y_2242_);
lean_dec(v___y_2242_);
lean_dec_ref(v___y_2241_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___lam__0(lean_object* v_addEntryFn_2245_, lean_object* v_entry_2246_, lean_object* v_s_2247_){
_start:
{
lean_object* v_importedEntries_2248_; lean_object* v_state_2249_; lean_object* v___x_2251_; uint8_t v_isShared_2252_; uint8_t v_isSharedCheck_2257_; 
v_importedEntries_2248_ = lean_ctor_get(v_s_2247_, 0);
v_state_2249_ = lean_ctor_get(v_s_2247_, 1);
v_isSharedCheck_2257_ = !lean_is_exclusive(v_s_2247_);
if (v_isSharedCheck_2257_ == 0)
{
v___x_2251_ = v_s_2247_;
v_isShared_2252_ = v_isSharedCheck_2257_;
goto v_resetjp_2250_;
}
else
{
lean_inc(v_state_2249_);
lean_inc(v_importedEntries_2248_);
lean_dec(v_s_2247_);
v___x_2251_ = lean_box(0);
v_isShared_2252_ = v_isSharedCheck_2257_;
goto v_resetjp_2250_;
}
v_resetjp_2250_:
{
lean_object* v_state_2253_; lean_object* v___x_2255_; 
v_state_2253_ = lean_apply_2(v_addEntryFn_2245_, v_state_2249_, v_entry_2246_);
if (v_isShared_2252_ == 0)
{
lean_ctor_set(v___x_2251_, 1, v_state_2253_);
v___x_2255_ = v___x_2251_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_importedEntries_2248_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_state_2253_);
v___x_2255_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
return v___x_2255_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_2258_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2259_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__0);
v___x_2260_ = lean_thunk_pure(v___x_2259_);
return v___x_2260_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__1);
v___x_2262_ = lean_box(0);
v___x_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2262_);
lean_ctor_set(v___x_2263_, 1, v___x_2261_);
return v___x_2263_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2264_; lean_object* v___x_2265_; 
v___x_2264_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__2);
v___x_2265_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2264_);
return v___x_2265_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__6));
v___x_2271_ = l_Lean_stringToMessageData(v___x_2270_);
return v___x_2271_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9(void){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2273_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__8));
v___x_2274_ = l_Lean_stringToMessageData(v___x_2273_);
return v___x_2274_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10(void){
_start:
{
lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2275_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0___closed__0));
v___x_2276_ = l_Lean_stringToMessageData(v___x_2275_);
return v___x_2276_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13(void){
_start:
{
lean_object* v_cls_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v_cls_2280_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5));
v___x_2281_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12));
v___x_2282_ = l_Lean_Name_append(v___x_2281_, v_cls_2280_);
return v___x_2282_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15(void){
_start:
{
lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2284_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__14));
v___x_2285_ = l_Lean_stringToMessageData(v___x_2284_);
return v___x_2285_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17(void){
_start:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___x_2287_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__16));
v___x_2288_ = l_Lean_stringToMessageData(v___x_2287_);
return v___x_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(lean_object* v_mod_2293_, uint8_t v_isMeta_2294_, lean_object* v_hint_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_){
_start:
{
lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___x_2318_; lean_object* v_env_2319_; uint8_t v_isExporting_2320_; lean_object* v_entry_2321_; lean_object* v___x_2322_; lean_object* v_env_2323_; lean_object* v___x_2324_; lean_object* v_toEnvExtension_2325_; lean_object* v_addEntryFn_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; uint8_t v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v_state_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2415_; 
v___x_2318_ = lean_st_ref_get(v___y_2297_);
v_env_2319_ = lean_ctor_get(v___x_2318_, 0);
lean_inc_ref(v_env_2319_);
lean_dec(v___x_2318_);
v_isExporting_2320_ = lean_ctor_get_uint8(v_env_2319_, sizeof(void*)*13);
lean_dec_ref(v_env_2319_);
lean_inc(v_mod_2293_);
v_entry_2321_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_2321_, 0, v_mod_2293_);
lean_ctor_set_uint8(v_entry_2321_, sizeof(void*)*1, v_isExporting_2320_);
lean_ctor_set_uint8(v_entry_2321_, sizeof(void*)*1 + 1, v_isMeta_2294_);
v___x_2322_ = lean_st_ref_get(v___y_2297_);
v_env_2323_ = lean_ctor_get(v___x_2322_, 0);
lean_inc_ref(v_env_2323_);
lean_dec(v___x_2322_);
v___x_2324_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_2325_ = lean_ctor_get(v___x_2324_, 0);
v_addEntryFn_2326_ = lean_ctor_get(v___x_2324_, 3);
v___x_2327_ = lean_box(1);
v___x_2328_ = lean_box(0);
v___x_2329_ = 0;
v___x_2330_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__3);
v___x_2331_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2330_, v_toEnvExtension_2325_, v_env_2323_, v___x_2327_, v___x_2328_, v___x_2329_);
lean_dec_ref(v_env_2323_);
v_state_2332_ = lean_ctor_get(v___x_2331_, 1);
v_isSharedCheck_2415_ = !lean_is_exclusive(v___x_2331_);
if (v_isSharedCheck_2415_ == 0)
{
lean_object* v_unused_2416_; 
v_unused_2416_ = lean_ctor_get(v___x_2331_, 0);
lean_dec(v_unused_2416_);
v___x_2334_ = v___x_2331_;
v_isShared_2335_ = v_isSharedCheck_2415_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_state_2332_);
lean_dec(v___x_2331_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2415_;
goto v_resetjp_2333_;
}
v___jp_2299_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2315_, 0, v___y_2314_);
lean_ctor_set(v___x_2315_, 1, v___y_2308_);
lean_ctor_set(v___x_2315_, 2, v___y_2301_);
lean_ctor_set(v___x_2315_, 3, v___y_2307_);
lean_ctor_set(v___x_2315_, 4, v___y_2309_);
lean_ctor_set(v___x_2315_, 5, v___y_2306_);
lean_ctor_set(v___x_2315_, 6, v___y_2304_);
lean_ctor_set(v___x_2315_, 7, v___y_2303_);
lean_ctor_set(v___x_2315_, 8, v___y_2313_);
lean_ctor_set(v___x_2315_, 9, v___y_2305_);
lean_ctor_set(v___x_2315_, 10, v___y_2312_);
lean_ctor_set(v___x_2315_, 11, v___y_2311_);
lean_ctor_set(v___x_2315_, 12, v___y_2300_);
v___x_2316_ = lean_st_ref_put(v___y_2302_, v___x_2315_);
v___x_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2317_, 0, v___y_2310_);
return v___x_2317_;
}
v_resetjp_2333_:
{
lean_object* v_snd_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2413_; 
v_snd_2336_ = lean_ctor_get(v_state_2332_, 1);
v_isSharedCheck_2413_ = !lean_is_exclusive(v_state_2332_);
if (v_isSharedCheck_2413_ == 0)
{
lean_object* v_unused_2414_; 
v_unused_2414_ = lean_ctor_get(v_state_2332_, 0);
lean_dec(v_unused_2414_);
v___x_2338_ = v_state_2332_;
v_isShared_2339_ = v_isSharedCheck_2413_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_snd_2336_);
lean_dec(v_state_2332_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2413_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2340_; uint8_t v___x_2341_; 
v___x_2340_ = lean_thunk_get_own(v_snd_2336_);
lean_dec(v_snd_2336_);
v___x_2341_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(v___x_2340_, v_entry_2321_);
lean_dec(v___x_2340_);
if (v___x_2341_ == 0)
{
lean_object* v___f_2342_; uint8_t v___x_2343_; lean_object* v___y_2345_; lean_object* v_cls_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2379_; lean_object* v___y_2380_; lean_object* v_scopes_2394_; lean_object* v___x_2395_; lean_object* v_opts_2396_; uint8_t v_hasTrace_2397_; 
lean_inc(v_addEntryFn_2326_);
v___f_2342_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___lam__0), 3, 2);
lean_closure_set(v___f_2342_, 0, v_addEntryFn_2326_);
lean_closure_set(v___f_2342_, 1, v_entry_2321_);
v___x_2343_ = 1;
v_cls_2366_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__5));
v___x_2367_ = l_Lean_inheritedTraceOptions;
v___x_2368_ = lean_st_ref_get(v___x_2367_);
v___x_2369_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2370_ = lean_st_ref_get(v___y_2297_);
v_scopes_2394_ = lean_ctor_get(v___x_2370_, 2);
lean_inc(v_scopes_2394_);
lean_dec(v___x_2370_);
v___x_2395_ = l_List_head_x21___redArg(v___x_2369_, v_scopes_2394_);
lean_dec(v_scopes_2394_);
v_opts_2396_ = lean_ctor_get(v___x_2395_, 1);
lean_inc_ref(v_opts_2396_);
lean_dec(v___x_2395_);
v_hasTrace_2397_ = lean_ctor_get_uint8(v_opts_2396_, sizeof(void*)*1);
if (v_hasTrace_2397_ == 0)
{
lean_dec_ref(v_opts_2396_);
lean_dec(v___x_2368_);
lean_del_object(v___x_2338_);
lean_del_object(v___x_2334_);
lean_dec(v_hint_2295_);
lean_dec(v_mod_2293_);
v___y_2345_ = v___y_2297_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2398_; uint8_t v___x_2399_; 
v___x_2398_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__13);
v___x_2399_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2368_, v_opts_2396_, v___x_2398_);
lean_dec_ref(v_opts_2396_);
lean_dec(v___x_2368_);
if (v___x_2399_ == 0)
{
lean_del_object(v___x_2338_);
lean_del_object(v___x_2334_);
lean_dec(v_hint_2295_);
lean_dec(v_mod_2293_);
v___y_2345_ = v___y_2297_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2400_; lean_object* v___y_2402_; 
v___x_2400_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__15);
if (v_isExporting_2320_ == 0)
{
lean_object* v___x_2409_; 
v___x_2409_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__20));
v___y_2402_ = v___x_2409_;
goto v___jp_2401_;
}
else
{
lean_object* v___x_2410_; 
v___x_2410_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__21));
v___y_2402_ = v___x_2410_;
goto v___jp_2401_;
}
v___jp_2401_:
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
lean_inc_ref(v___y_2402_);
v___x_2403_ = l_Lean_stringToMessageData(v___y_2402_);
v___x_2404_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2404_, 0, v___x_2400_);
lean_ctor_set(v___x_2404_, 1, v___x_2403_);
v___x_2405_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__17);
v___x_2406_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2406_, 0, v___x_2404_);
lean_ctor_set(v___x_2406_, 1, v___x_2405_);
if (v_isMeta_2294_ == 0)
{
lean_object* v___x_2407_; 
v___x_2407_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__18));
v___y_2379_ = v___x_2406_;
v___y_2380_ = v___x_2407_;
goto v___jp_2378_;
}
else
{
lean_object* v___x_2408_; 
v___x_2408_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__19));
v___y_2379_ = v___x_2406_;
v___y_2380_ = v___x_2408_;
goto v___jp_2378_;
}
}
}
}
v___jp_2344_:
{
lean_object* v___x_2346_; lean_object* v_env_2347_; lean_object* v_messages_2348_; lean_object* v_scopes_2349_; lean_object* v_usedQuotCtxts_2350_; lean_object* v_nextMacroScope_2351_; lean_object* v_maxRecDepth_2352_; lean_object* v_ngen_2353_; lean_object* v_auxDeclNGen_2354_; lean_object* v_infoState_2355_; lean_object* v_traceState_2356_; lean_object* v_snapshotTasks_2357_; lean_object* v_prevLinterStates_2358_; lean_object* v_codeQualityEntryTasks_2359_; lean_object* v_asyncMode_2360_; uint8_t v_logWrites_2361_; lean_object* v___x_2362_; 
v___x_2346_ = lean_st_ref_take(v___y_2345_);
v_env_2347_ = lean_ctor_get(v___x_2346_, 0);
lean_inc_ref(v_env_2347_);
v_messages_2348_ = lean_ctor_get(v___x_2346_, 1);
lean_inc_ref(v_messages_2348_);
v_scopes_2349_ = lean_ctor_get(v___x_2346_, 2);
lean_inc(v_scopes_2349_);
v_usedQuotCtxts_2350_ = lean_ctor_get(v___x_2346_, 3);
lean_inc(v_usedQuotCtxts_2350_);
v_nextMacroScope_2351_ = lean_ctor_get(v___x_2346_, 4);
lean_inc(v_nextMacroScope_2351_);
v_maxRecDepth_2352_ = lean_ctor_get(v___x_2346_, 5);
lean_inc(v_maxRecDepth_2352_);
v_ngen_2353_ = lean_ctor_get(v___x_2346_, 6);
lean_inc_ref(v_ngen_2353_);
v_auxDeclNGen_2354_ = lean_ctor_get(v___x_2346_, 7);
lean_inc_ref(v_auxDeclNGen_2354_);
v_infoState_2355_ = lean_ctor_get(v___x_2346_, 8);
lean_inc_ref(v_infoState_2355_);
v_traceState_2356_ = lean_ctor_get(v___x_2346_, 9);
lean_inc_ref(v_traceState_2356_);
v_snapshotTasks_2357_ = lean_ctor_get(v___x_2346_, 10);
lean_inc_ref(v_snapshotTasks_2357_);
v_prevLinterStates_2358_ = lean_ctor_get(v___x_2346_, 11);
lean_inc(v_prevLinterStates_2358_);
v_codeQualityEntryTasks_2359_ = lean_ctor_get(v___x_2346_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2359_);
lean_dec(v___x_2346_);
v_asyncMode_2360_ = lean_ctor_get(v_toEnvExtension_2325_, 2);
v_logWrites_2361_ = lean_ctor_get_uint8(v_toEnvExtension_2325_, sizeof(void*)*6);
v___x_2362_ = lean_box(0);
if (v_logWrites_2361_ == 0)
{
lean_object* v___x_2363_; 
lean_inc_ref(v_toEnvExtension_2325_);
v___x_2363_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2325_, v_env_2347_, v___f_2342_, v_asyncMode_2360_, v___x_2328_, v___x_2343_);
v___y_2300_ = v_codeQualityEntryTasks_2359_;
v___y_2301_ = v_scopes_2349_;
v___y_2302_ = v___y_2345_;
v___y_2303_ = v_auxDeclNGen_2354_;
v___y_2304_ = v_ngen_2353_;
v___y_2305_ = v_traceState_2356_;
v___y_2306_ = v_maxRecDepth_2352_;
v___y_2307_ = v_usedQuotCtxts_2350_;
v___y_2308_ = v_messages_2348_;
v___y_2309_ = v_nextMacroScope_2351_;
v___y_2310_ = v___x_2362_;
v___y_2311_ = v_prevLinterStates_2358_;
v___y_2312_ = v_snapshotTasks_2357_;
v___y_2313_ = v_infoState_2355_;
v___y_2314_ = v___x_2363_;
goto v___jp_2299_;
}
else
{
lean_object* v___x_2364_; lean_object* v___x_2365_; 
lean_inc_ref_n(v_toEnvExtension_2325_, 2);
v___x_2364_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2325_, v_env_2347_);
lean_dec_ref(v_env_2347_);
v___x_2365_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2325_, v___x_2364_, v___f_2342_, v_asyncMode_2360_, v___x_2328_, v___x_2343_);
v___y_2300_ = v_codeQualityEntryTasks_2359_;
v___y_2301_ = v_scopes_2349_;
v___y_2302_ = v___y_2345_;
v___y_2303_ = v_auxDeclNGen_2354_;
v___y_2304_ = v_ngen_2353_;
v___y_2305_ = v_traceState_2356_;
v___y_2306_ = v_maxRecDepth_2352_;
v___y_2307_ = v_usedQuotCtxts_2350_;
v___y_2308_ = v_messages_2348_;
v___y_2309_ = v_nextMacroScope_2351_;
v___y_2310_ = v___x_2362_;
v___y_2311_ = v_prevLinterStates_2358_;
v___y_2312_ = v_snapshotTasks_2357_;
v___y_2313_ = v_infoState_2355_;
v___y_2314_ = v___x_2365_;
goto v___jp_2299_;
}
}
v___jp_2371_:
{
lean_object* v___x_2375_; 
if (v_isShared_2339_ == 0)
{
lean_ctor_set_tag(v___x_2338_, 7);
lean_ctor_set(v___x_2338_, 1, v___y_2373_);
lean_ctor_set(v___x_2338_, 0, v___y_2372_);
v___x_2375_ = v___x_2338_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v___y_2372_);
lean_ctor_set(v_reuseFailAlloc_2377_, 1, v___y_2373_);
v___x_2375_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
lean_object* v___x_2376_; 
v___x_2376_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(v_cls_2366_, v___x_2375_, v___y_2296_, v___y_2297_);
if (lean_ptr_tag(v___x_2376_) == 0)
{
lean_dec_ref_known(v___x_2376_, 1);
v___y_2345_ = v___y_2297_;
goto v___jp_2344_;
}
else
{
lean_dec_ref(v___f_2342_);
return v___x_2376_;
}
}
}
v___jp_2378_:
{
lean_object* v___x_2381_; lean_object* v___x_2383_; 
lean_inc_ref(v___y_2380_);
v___x_2381_ = l_Lean_stringToMessageData(v___y_2380_);
if (v_isShared_2335_ == 0)
{
lean_ctor_set_tag(v___x_2334_, 7);
lean_ctor_set(v___x_2334_, 1, v___x_2381_);
lean_ctor_set(v___x_2334_, 0, v___y_2379_);
v___x_2383_ = v___x_2334_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___y_2379_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v___x_2381_);
v___x_2383_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v___x_2384_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__7);
v___x_2385_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2383_);
lean_ctor_set(v___x_2385_, 1, v___x_2384_);
v___x_2386_ = l_Lean_MessageData_ofName(v_mod_2293_);
v___x_2387_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2385_);
lean_ctor_set(v___x_2387_, 1, v___x_2386_);
v___x_2388_ = l_Lean_Name_isAnonymous(v_hint_2295_);
if (v___x_2388_ == 0)
{
lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2389_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__9);
v___x_2390_ = l_Lean_MessageData_ofName(v_hint_2295_);
v___x_2391_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2389_);
lean_ctor_set(v___x_2391_, 1, v___x_2390_);
v___y_2372_ = v___x_2387_;
v___y_2373_ = v___x_2391_;
goto v___jp_2371_;
}
else
{
lean_object* v___x_2392_; 
lean_dec(v_hint_2295_);
v___x_2392_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__10);
v___y_2372_ = v___x_2387_;
v___y_2373_ = v___x_2392_;
goto v___jp_2371_;
}
}
}
}
else
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_del_object(v___x_2338_);
lean_del_object(v___x_2334_);
lean_dec_ref_known(v_entry_2321_, 1);
lean_dec(v_hint_2295_);
lean_dec(v_mod_2293_);
v___x_2411_ = lean_box(0);
v___x_2412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
return v___x_2412_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___boxed(lean_object* v_mod_2417_, lean_object* v_isMeta_2418_, lean_object* v_hint_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_){
_start:
{
uint8_t v_isMeta_boxed_2423_; lean_object* v_res_2424_; 
v_isMeta_boxed_2423_ = lean_unbox(v_isMeta_2418_);
v_res_2424_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(v_mod_2417_, v_isMeta_boxed_2423_, v_hint_2419_, v___y_2420_, v___y_2421_);
lean_dec(v___y_2421_);
lean_dec_ref(v___y_2420_);
return v_res_2424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(lean_object* v___x_2425_, lean_object* v_declName_2426_, lean_object* v_as_2427_, size_t v_sz_2428_, size_t v_i_2429_, lean_object* v_b_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
uint8_t v___x_2434_; 
v___x_2434_ = lean_usize_dec_lt(v_i_2429_, v_sz_2428_);
if (v___x_2434_ == 0)
{
lean_object* v___x_2435_; 
lean_dec(v_declName_2426_);
v___x_2435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2435_, 0, v_b_2430_);
return v___x_2435_;
}
else
{
lean_object* v___x_2436_; lean_object* v_modules_2437_; lean_object* v___x_2438_; lean_object* v_a_2439_; lean_object* v___x_2440_; lean_object* v_toImport_2441_; lean_object* v_module_2442_; lean_object* v___x_2443_; uint8_t v___x_2444_; lean_object* v___x_2445_; 
v___x_2436_ = l_Lean_Environment_header(v___x_2425_);
v_modules_2437_ = lean_ctor_get(v___x_2436_, 3);
lean_inc_ref(v_modules_2437_);
lean_dec_ref(v___x_2436_);
v___x_2438_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_2439_ = lean_array_uget_borrowed(v_as_2427_, v_i_2429_);
v___x_2440_ = lean_array_get(v___x_2438_, v_modules_2437_, v_a_2439_);
lean_dec_ref(v_modules_2437_);
v_toImport_2441_ = lean_ctor_get(v___x_2440_, 0);
lean_inc_ref(v_toImport_2441_);
lean_dec(v___x_2440_);
v_module_2442_ = lean_ctor_get(v_toImport_2441_, 0);
lean_inc(v_module_2442_);
lean_dec_ref(v_toImport_2441_);
v___x_2443_ = lean_box(0);
v___x_2444_ = 0;
lean_inc(v_declName_2426_);
v___x_2445_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(v_module_2442_, v___x_2444_, v_declName_2426_, v___y_2431_, v___y_2432_);
if (lean_ptr_tag(v___x_2445_) == 0)
{
size_t v___x_2446_; size_t v___x_2447_; 
lean_dec_ref_known(v___x_2445_, 1);
v___x_2446_ = ((size_t)1ULL);
v___x_2447_ = lean_usize_add(v_i_2429_, v___x_2446_);
v_i_2429_ = v___x_2447_;
v_b_2430_ = v___x_2443_;
goto _start;
}
else
{
lean_dec(v_declName_2426_);
return v___x_2445_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4___boxed(lean_object* v___x_2449_, lean_object* v_declName_2450_, lean_object* v_as_2451_, lean_object* v_sz_2452_, lean_object* v_i_2453_, lean_object* v_b_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_){
_start:
{
size_t v_sz_boxed_2458_; size_t v_i_boxed_2459_; lean_object* v_res_2460_; 
v_sz_boxed_2458_ = lean_unbox_usize(v_sz_2452_);
lean_dec(v_sz_2452_);
v_i_boxed_2459_ = lean_unbox_usize(v_i_2453_);
lean_dec(v_i_2453_);
v_res_2460_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(v___x_2449_, v_declName_2450_, v_as_2451_, v_sz_boxed_2458_, v_i_boxed_2459_, v_b_2454_, v___y_2455_, v___y_2456_);
lean_dec(v___y_2456_);
lean_dec_ref(v___y_2455_);
lean_dec_ref(v_as_2451_);
lean_dec_ref(v___x_2449_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(lean_object* v_a_2461_, lean_object* v_x_2462_){
_start:
{
if (!lean_is_scalar(v_x_2462_))
{
lean_object* v_key_2464_; lean_object* v_value_2465_; lean_object* v_tail_2466_; uint8_t v___x_2467_; 
v_key_2464_ = lean_ctor_get(v_x_2462_, 0);
v_value_2465_ = lean_ctor_get(v_x_2462_, 1);
v_tail_2466_ = lean_ctor_get(v_x_2462_, 2);
v___x_2467_ = lean_name_eq(v_key_2464_, v_a_2461_);
if (v___x_2467_ == 0)
{
v_x_2462_ = v_tail_2466_;
goto _start;
}
else
{
lean_object* v___x_2469_; 
lean_inc(v_value_2465_);
v___x_2469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2469_, 0, v_value_2465_);
return v___x_2469_;
}
}
else
{
lean_object* v___x_2463_; 
v___x_2463_ = lean_box(0);
return v___x_2463_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg___boxed(lean_object* v_a_2470_, lean_object* v_x_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(v_a_2470_, v_x_2471_);
lean_dec(v_x_2471_);
lean_dec(v_a_2470_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(lean_object* v_m_2473_, lean_object* v_a_2474_){
_start:
{
lean_object* v_buckets_2475_; lean_object* v___x_2476_; uint64_t v___y_2478_; 
v_buckets_2475_ = lean_ctor_get(v_m_2473_, 1);
v___x_2476_ = lean_array_get_size(v_buckets_2475_);
if (lean_obj_tag(v_a_2474_) == 0)
{
uint64_t v___x_2492_; 
v___x_2492_ = 1723ULL;
v___y_2478_ = v___x_2492_;
goto v___jp_2477_;
}
else
{
uint64_t v_hash_2493_; 
v_hash_2493_ = lean_ctor_get_uint64(v_a_2474_, sizeof(void*)*2);
v___y_2478_ = v_hash_2493_;
goto v___jp_2477_;
}
v___jp_2477_:
{
uint64_t v___x_2479_; uint64_t v___x_2480_; uint64_t v_fold_2481_; uint64_t v___x_2482_; uint64_t v___x_2483_; uint64_t v___x_2484_; size_t v___x_2485_; size_t v___x_2486_; size_t v___x_2487_; size_t v___x_2488_; size_t v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; 
v___x_2479_ = 32ULL;
v___x_2480_ = lean_uint64_shift_right(v___y_2478_, v___x_2479_);
v_fold_2481_ = lean_uint64_xor(v___y_2478_, v___x_2480_);
v___x_2482_ = 16ULL;
v___x_2483_ = lean_uint64_shift_right(v_fold_2481_, v___x_2482_);
v___x_2484_ = lean_uint64_xor(v_fold_2481_, v___x_2483_);
v___x_2485_ = lean_uint64_to_usize(v___x_2484_);
v___x_2486_ = lean_usize_of_nat(v___x_2476_);
v___x_2487_ = ((size_t)1ULL);
v___x_2488_ = lean_usize_sub(v___x_2486_, v___x_2487_);
v___x_2489_ = lean_usize_land(v___x_2485_, v___x_2488_);
v___x_2490_ = lean_array_uget_borrowed(v_buckets_2475_, v___x_2489_);
v___x_2491_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(v_a_2474_, v___x_2490_);
return v___x_2491_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_m_2494_, lean_object* v_a_2495_){
_start:
{
lean_object* v_res_2496_; 
v_res_2496_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(v_m_2494_, v_a_2495_);
lean_dec(v_a_2495_);
lean_dec_ref(v_m_2494_);
return v_res_2496_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2497_; 
v___x_2497_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2497_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; 
v___x_2498_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__0);
v___x_2499_ = lean_thunk_pure(v___x_2498_);
return v___x_2499_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2(void){
_start:
{
lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; 
v___x_2500_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__1);
v___x_2501_ = lean_box(0);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2501_);
lean_ctor_set(v___x_2502_, 1, v___x_2500_);
return v___x_2502_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__2);
v___x_2504_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2503_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(lean_object* v_declName_2507_, uint8_t v_isMeta_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_){
_start:
{
lean_object* v___x_2512_; lean_object* v_env_2516_; lean_object* v___y_2518_; lean_object* v___x_2531_; 
v___x_2512_ = lean_st_ref_get(v___y_2510_);
v_env_2516_ = lean_ctor_get(v___x_2512_, 0);
lean_inc_ref(v_env_2516_);
lean_dec(v___x_2512_);
v___x_2531_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2516_, v_declName_2507_);
if (!lean_is_scalar(v___x_2531_))
{
lean_object* v_val_2532_; lean_object* v___x_2533_; lean_object* v_modules_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; 
v_val_2532_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_val_2532_);
lean_dec_ref_known(v___x_2531_, 1);
v___x_2533_ = l_Lean_Environment_header(v_env_2516_);
v_modules_2534_ = lean_ctor_get(v___x_2533_, 3);
lean_inc_ref(v_modules_2534_);
lean_dec_ref(v___x_2533_);
v___x_2535_ = lean_array_get_size(v_modules_2534_);
v___x_2536_ = lean_nat_dec_lt(v_val_2532_, v___x_2535_);
if (v___x_2536_ == 0)
{
lean_dec_ref(v_modules_2534_);
lean_dec(v_val_2532_);
lean_dec_ref(v_env_2516_);
lean_dec(v_declName_2507_);
goto v___jp_2513_;
}
else
{
lean_object* v___x_2537_; lean_object* v___x_2538_; uint8_t v___y_2540_; 
v___x_2537_ = lean_array_fget(v_modules_2534_, v_val_2532_);
lean_dec(v_val_2532_);
lean_dec_ref(v_modules_2534_);
v___x_2538_ = lean_st_ref_get(v___y_2510_);
if (v_isMeta_2508_ == 0)
{
lean_dec(v___x_2538_);
v___y_2540_ = v_isMeta_2508_;
goto v___jp_2539_;
}
else
{
lean_object* v_env_2557_; lean_object* v___x_2558_; uint8_t v___x_2559_; 
v_env_2557_ = lean_ctor_get(v___x_2538_, 0);
lean_inc_ref(v_env_2557_);
lean_dec(v___x_2538_);
v___x_2558_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2557_, v_declName_2507_);
lean_inc(v_declName_2507_);
v___x_2559_ = l_Lean_isMarkedMeta(v_env_2557_, v_declName_2507_, v___x_2558_);
lean_dec(v___x_2558_);
lean_dec_ref(v_env_2557_);
if (v___x_2559_ == 0)
{
v___y_2540_ = v_isMeta_2508_;
goto v___jp_2539_;
}
else
{
uint8_t v___x_2560_; 
v___x_2560_ = 0;
v___y_2540_ = v___x_2560_;
goto v___jp_2539_;
}
}
v___jp_2539_:
{
lean_object* v_toImport_2541_; lean_object* v_module_2542_; lean_object* v___x_2543_; 
v_toImport_2541_ = lean_ctor_get(v___x_2537_, 0);
lean_inc_ref(v_toImport_2541_);
lean_dec(v___x_2537_);
v_module_2542_ = lean_ctor_get(v_toImport_2541_, 0);
lean_inc(v_module_2542_);
lean_dec_ref(v_toImport_2541_);
lean_inc(v_declName_2507_);
v___x_2543_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3(v_module_2542_, v___y_2540_, v_declName_2507_, v___y_2509_, v___y_2510_);
if (lean_ptr_tag(v___x_2543_) == 0)
{
lean_object* v___x_2544_; lean_object* v_toEnvExtension_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v_state_2551_; lean_object* v_snd_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
lean_dec_ref_known(v___x_2543_, 1);
v___x_2544_ = l_Lean_indirectModUseExt;
v_toEnvExtension_2545_ = lean_ctor_get(v___x_2544_, 0);
v___x_2546_ = lean_box(1);
v___x_2547_ = lean_box(0);
v___x_2548_ = 0;
v___x_2549_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__3);
v___x_2550_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2549_, v_toEnvExtension_2545_, v_env_2516_, v___x_2546_, v___x_2547_, v___x_2548_);
v_state_2551_ = lean_ctor_get(v___x_2550_, 1);
lean_inc(v_state_2551_);
lean_dec(v___x_2550_);
v_snd_2552_ = lean_ctor_get(v_state_2551_, 1);
lean_inc(v_snd_2552_);
lean_dec(v_state_2551_);
v___x_2553_ = lean_thunk_get_own(v_snd_2552_);
lean_dec(v_snd_2552_);
v___x_2554_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(v___x_2553_, v_declName_2507_);
lean_dec(v___x_2553_);
if (!lean_is_scalar(v___x_2554_))
{
lean_object* v_val_2556_; 
v_val_2556_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_val_2556_);
lean_dec_ref_known(v___x_2554_, 1);
v___y_2518_ = v_val_2556_;
goto v___jp_2517_;
}
else
{
lean_object* v___x_2555_; 
v___x_2555_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___closed__4));
v___y_2518_ = v___x_2555_;
goto v___jp_2517_;
}
}
else
{
lean_dec_ref(v_env_2516_);
lean_dec(v_declName_2507_);
return v___x_2543_;
}
}
}
}
else
{
lean_dec_ref(v_env_2516_);
lean_dec(v_declName_2507_);
goto v___jp_2513_;
}
v___jp_2513_:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
v___x_2514_ = lean_box(0);
v___x_2515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2515_, 0, v___x_2514_);
return v___x_2515_;
}
v___jp_2517_:
{
lean_object* v___x_2519_; size_t v_sz_2520_; size_t v___x_2521_; lean_object* v___x_2522_; 
v___x_2519_ = lean_box(0);
v_sz_2520_ = lean_array_size(v___y_2518_);
v___x_2521_ = ((size_t)0ULL);
v___x_2522_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__4(v_env_2516_, v_declName_2507_, v___y_2518_, v_sz_2520_, v___x_2521_, v___x_2519_, v___y_2509_, v___y_2510_);
lean_dec_ref(v___y_2518_);
lean_dec_ref(v_env_2516_);
if (lean_ptr_tag(v___x_2522_) == 0)
{
lean_object* v___x_2524_; uint8_t v_isShared_2525_; uint8_t v_isSharedCheck_2529_; 
v_isSharedCheck_2529_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2529_ == 0)
{
lean_object* v_unused_2530_; 
v_unused_2530_ = lean_ctor_get(v___x_2522_, 0);
lean_dec(v_unused_2530_);
v___x_2524_ = v___x_2522_;
v_isShared_2525_ = v_isSharedCheck_2529_;
goto v_resetjp_2523_;
}
else
{
lean_dec(v___x_2522_);
v___x_2524_ = lean_box(0);
v_isShared_2525_ = v_isSharedCheck_2529_;
goto v_resetjp_2523_;
}
v_resetjp_2523_:
{
lean_object* v___x_2527_; 
if (v_isShared_2525_ == 0)
{
lean_ctor_set(v___x_2524_, 0, v___x_2519_);
v___x_2527_ = v___x_2524_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2519_);
v___x_2527_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
return v___x_2527_;
}
}
}
else
{
return v___x_2522_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2___boxed(lean_object* v_declName_2561_, lean_object* v_isMeta_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_){
_start:
{
uint8_t v_isMeta_boxed_2566_; lean_object* v_res_2567_; 
v_isMeta_boxed_2566_ = lean_unbox(v_isMeta_2562_);
v_res_2567_ = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(v_declName_2561_, v_isMeta_boxed_2566_, v___y_2563_, v___y_2564_);
lean_dec(v___y_2564_);
lean_dec_ref(v___y_2563_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(lean_object* v_as_x27_2568_, lean_object* v_b_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_){
_start:
{
if (!lean_is_scalar(v_as_x27_2568_))
{
lean_object* v_head_2574_; lean_object* v_tail_2575_; lean_object* v___x_2576_; uint8_t v___x_2577_; lean_object* v___x_2578_; 
v_head_2574_ = lean_ctor_get(v_as_x27_2568_, 0);
v_tail_2575_ = lean_ctor_get(v_as_x27_2568_, 1);
v___x_2576_ = lean_box(0);
v___x_2577_ = 1;
lean_inc(v_head_2574_);
v___x_2578_ = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2(v_head_2574_, v___x_2577_, v___y_2570_, v___y_2571_);
if (lean_ptr_tag(v___x_2578_) == 0)
{
lean_dec_ref_known(v___x_2578_, 1);
v_as_x27_2568_ = v_tail_2575_;
v_b_2569_ = v___x_2576_;
goto _start;
}
else
{
return v___x_2578_;
}
}
else
{
lean_object* v___x_2573_; 
v___x_2573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2573_, 0, v_b_2569_);
return v___x_2573_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg___boxed(lean_object* v_as_x27_2580_, lean_object* v_b_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_){
_start:
{
lean_object* v_res_2585_; 
v_res_2585_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(v_as_x27_2580_, v_b_2581_, v___y_2582_, v___y_2583_);
lean_dec(v___y_2583_);
lean_dec_ref(v___y_2582_);
lean_dec(v_as_x27_2580_);
return v_res_2585_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_2591_; lean_object* v___x_2592_; 
v___x_2591_ = l_Lean_maxRecDepthErrorMessage;
v___x_2592_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
return v___x_2592_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4(void){
_start:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2593_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__3);
v___x_2594_ = l_Lean_MessageData_ofFormat(v___x_2593_);
return v___x_2594_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2595_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__4);
v___x_2596_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__2));
v___x_2597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2597_, 0, v___x_2596_);
lean_ctor_set(v___x_2597_, 1, v___x_2595_);
return v___x_2597_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(lean_object* v_ref_2598_){
_start:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2600_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___closed__5);
v___x_2601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2601_, 0, v_ref_2598_);
lean_ctor_set(v___x_2601_, 1, v___x_2600_);
v___x_2602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2602_, 0, v___x_2601_);
return v___x_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg___boxed(lean_object* v_ref_2603_, lean_object* v___y_2604_){
_start:
{
lean_object* v_res_2605_; 
v_res_2605_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(v_ref_2603_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(lean_object* v_x_2606_, lean_object* v___y_2607_){
_start:
{
if (lean_ptr_tag(v_x_2606_) == 0)
{
lean_object* v_a_2608_; lean_object* v___x_2609_; 
v_a_2608_ = lean_ctor_get(v_x_2606_, 0);
lean_inc(v_a_2608_);
v___x_2609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2609_, 0, v_a_2608_);
lean_ctor_set(v___x_2609_, 1, v___y_2607_);
return v___x_2609_;
}
else
{
lean_object* v_a_2610_; lean_object* v___x_2611_; 
v_a_2610_ = lean_ctor_get(v_x_2606_, 0);
lean_inc(v_a_2610_);
v___x_2611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2611_, 0, v_a_2610_);
lean_ctor_set(v___x_2611_, 1, v___y_2607_);
return v___x_2611_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg___boxed(lean_object* v_x_2612_, lean_object* v___y_2613_){
_start:
{
lean_object* v_res_2614_; 
v_res_2614_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v_x_2612_, v___y_2613_);
lean_dec_ref(v_x_2612_);
return v_res_2614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2(lean_object* v_env_2615_, lean_object* v_stx_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
lean_object* v___x_2619_; 
v___x_2619_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_2615_, v_stx_2616_, v___y_2617_, v___y_2618_);
if (lean_ptr_tag(v___x_2619_) == 0)
{
lean_object* v_a_2620_; 
v_a_2620_ = lean_ctor_get(v___x_2619_, 0);
lean_inc(v_a_2620_);
if (!lean_is_scalar(v_a_2620_))
{
lean_object* v_val_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2659_; 
v_val_2631_ = lean_ctor_get(v_a_2620_, 0);
v_isSharedCheck_2659_ = !lean_is_exclusive(v_a_2620_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2633_ = v_a_2620_;
v_isShared_2634_ = v_isSharedCheck_2659_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_val_2631_);
lean_dec(v_a_2620_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2659_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v_snd_2635_; 
v_snd_2635_ = lean_ctor_get(v_val_2631_, 1);
lean_inc(v_snd_2635_);
lean_dec(v_val_2631_);
if (lean_obj_tag(v_snd_2635_) == 0)
{
lean_object* v_a_2636_; lean_object* v_a_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2645_; 
lean_del_object(v___x_2633_);
v_a_2636_ = lean_ctor_get(v___x_2619_, 1);
lean_inc(v_a_2636_);
lean_dec_ref_known(v___x_2619_, 2);
v_a_2637_ = lean_ctor_get(v_snd_2635_, 0);
v_isSharedCheck_2645_ = !lean_is_exclusive(v_snd_2635_);
if (v_isSharedCheck_2645_ == 0)
{
v___x_2639_ = v_snd_2635_;
v_isShared_2640_ = v_isSharedCheck_2645_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_a_2637_);
lean_dec(v_snd_2635_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2645_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2642_; 
if (v_isShared_2640_ == 0)
{
v___x_2642_ = v___x_2639_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2644_; 
v_reuseFailAlloc_2644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2644_, 0, v_a_2637_);
v___x_2642_ = v_reuseFailAlloc_2644_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
lean_object* v___x_2643_; 
v___x_2643_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v___x_2642_, v_a_2636_);
lean_dec_ref(v___x_2642_);
return v___x_2643_;
}
}
}
else
{
lean_object* v_a_2646_; lean_object* v_a_2647_; lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2658_; 
v_a_2646_ = lean_ctor_get(v___x_2619_, 1);
lean_inc(v_a_2646_);
lean_dec_ref_known(v___x_2619_, 2);
v_a_2647_ = lean_ctor_get(v_snd_2635_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_snd_2635_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2649_ = v_snd_2635_;
v_isShared_2650_ = v_isSharedCheck_2658_;
goto v_resetjp_2648_;
}
else
{
lean_inc(v_a_2647_);
lean_dec(v_snd_2635_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2658_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
lean_object* v___x_2652_; 
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 0, v_a_2647_);
v___x_2652_ = v___x_2633_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v_a_2647_);
v___x_2652_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
lean_object* v___x_2654_; 
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v___x_2652_);
v___x_2654_ = v___x_2649_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2652_);
v___x_2654_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2655_; 
v___x_2655_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v___x_2654_, v_a_2646_);
lean_dec_ref(v___x_2654_);
return v___x_2655_;
}
}
}
}
}
}
else
{
lean_object* v_a_2621_; lean_object* v___x_2623_; uint8_t v_isShared_2624_; uint8_t v_isSharedCheck_2629_; 
v_a_2621_ = lean_ctor_get(v___x_2619_, 1);
v_isSharedCheck_2629_ = !lean_is_exclusive(v___x_2619_);
if (v_isSharedCheck_2629_ == 0)
{
lean_object* v_unused_2630_; 
v_unused_2630_ = lean_ctor_get(v___x_2619_, 0);
lean_dec(v_unused_2630_);
v___x_2623_ = v___x_2619_;
v_isShared_2624_ = v_isSharedCheck_2629_;
goto v_resetjp_2622_;
}
else
{
lean_inc(v_a_2621_);
lean_dec(v___x_2619_);
v___x_2623_ = lean_box(0);
v_isShared_2624_ = v_isSharedCheck_2629_;
goto v_resetjp_2622_;
}
v_resetjp_2622_:
{
lean_object* v___x_2625_; lean_object* v___x_2627_; 
v___x_2625_ = lean_box(0);
if (v_isShared_2624_ == 0)
{
lean_ctor_set(v___x_2623_, 0, v___x_2625_);
v___x_2627_ = v___x_2623_;
goto v_reusejp_2626_;
}
else
{
lean_object* v_reuseFailAlloc_2628_; 
v_reuseFailAlloc_2628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2628_, 0, v___x_2625_);
lean_ctor_set(v_reuseFailAlloc_2628_, 1, v_a_2621_);
v___x_2627_ = v_reuseFailAlloc_2628_;
goto v_reusejp_2626_;
}
v_reusejp_2626_:
{
return v___x_2627_;
}
}
}
}
else
{
lean_object* v_a_2660_; lean_object* v_a_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2668_; 
v_a_2660_ = lean_ctor_get(v___x_2619_, 0);
v_a_2661_ = lean_ctor_get(v___x_2619_, 1);
v_isSharedCheck_2668_ = !lean_is_exclusive(v___x_2619_);
if (v_isSharedCheck_2668_ == 0)
{
v___x_2663_ = v___x_2619_;
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_a_2661_);
lean_inc(v_a_2660_);
lean_dec(v___x_2619_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2666_; 
if (v_isShared_2664_ == 0)
{
v___x_2666_ = v___x_2663_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_a_2660_);
lean_ctor_set(v_reuseFailAlloc_2667_, 1, v_a_2661_);
v___x_2666_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
return v___x_2666_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2___boxed(lean_object* v_env_2669_, lean_object* v_stx_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_){
_start:
{
lean_object* v_res_2673_; 
v_res_2673_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2(v_env_2669_, v_stx_2670_, v___y_2671_, v___y_2672_);
lean_dec_ref(v___y_2671_);
lean_dec_ref(v_env_2669_);
return v_res_2673_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(lean_object* v_env_2674_, lean_object* v_nm_2675_){
_start:
{
uint8_t v___x_2676_; uint8_t v___x_2677_; 
v___x_2676_ = 1;
v___x_2677_ = l_Lean_Environment_contains(v_env_2674_, v_nm_2675_, v___x_2676_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0___boxed(lean_object* v_env_2678_, lean_object* v_nm_2679_){
_start:
{
uint8_t v_res_2680_; lean_object* v_r_2681_; 
v_res_2680_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2678_, v_nm_2679_);
lean_dec(v_nm_2679_);
lean_dec_ref(v_env_2678_);
v_r_2681_ = lean_box(v_res_2680_);
return v_r_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1(lean_object* v_env_2682_, lean_object* v_declName_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
uint8_t v___x_2686_; lean_object* v_env_2687_; uint8_t v___x_2688_; 
v___x_2686_ = 0;
v_env_2687_ = l_Lean_Environment_setExporting(v_env_2682_, v___x_2686_);
v___x_2688_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2687_, v_declName_2683_);
if (v___x_2688_ == 0)
{
lean_object* v___x_2689_; uint8_t v___x_2690_; 
lean_inc(v_declName_2683_);
v___x_2689_ = l_Lean_mkPrivateName(v_env_2687_, v_declName_2683_);
v___x_2690_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2687_, v___x_2689_);
lean_dec(v___x_2689_);
if (v___x_2690_ == 0)
{
lean_object* v___x_2691_; 
v___x_2691_ = l_Lean_privateToUserName_x3f(v_declName_2683_);
if (!lean_is_scalar(v___x_2691_))
{
lean_object* v_val_2694_; uint8_t v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
v_val_2694_ = lean_ctor_get(v___x_2691_, 0);
lean_inc(v_val_2694_);
lean_dec_ref_known(v___x_2691_, 1);
v___x_2695_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__0(v_env_2687_, v_val_2694_);
lean_dec(v_val_2694_);
lean_dec_ref(v_env_2687_);
v___x_2696_ = lean_box(v___x_2695_);
v___x_2697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2696_);
lean_ctor_set(v___x_2697_, 1, v___y_2685_);
return v___x_2697_;
}
else
{
lean_object* v___x_2692_; lean_object* v___x_2693_; 
lean_dec_ref(v_env_2687_);
v___x_2692_ = lean_box(v___x_2690_);
v___x_2693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2693_, 0, v___x_2692_);
lean_ctor_set(v___x_2693_, 1, v___y_2685_);
return v___x_2693_;
}
}
else
{
lean_object* v___x_2698_; lean_object* v___x_2699_; 
lean_dec_ref(v_env_2687_);
lean_dec(v_declName_2683_);
v___x_2698_ = lean_box(v___x_2690_);
v___x_2699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2698_);
lean_ctor_set(v___x_2699_, 1, v___y_2685_);
return v___x_2699_;
}
}
else
{
lean_object* v___x_2700_; lean_object* v___x_2701_; 
lean_dec_ref(v_env_2687_);
lean_dec(v_declName_2683_);
v___x_2700_ = lean_box(v___x_2688_);
v___x_2701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2700_);
lean_ctor_set(v___x_2701_, 1, v___y_2685_);
return v___x_2701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1___boxed(lean_object* v_env_2702_, lean_object* v_declName_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_){
_start:
{
lean_object* v_res_2706_; 
v_res_2706_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1(v_env_2702_, v_declName_2703_, v___y_2704_, v___y_2705_);
lean_dec_ref(v___y_2704_);
return v_res_2706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3(lean_object* v_currNamespace_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_){
_start:
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2710_, 0, v_currNamespace_2707_);
lean_ctor_set(v___x_2710_, 1, v___y_2709_);
return v___x_2710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3___boxed(lean_object* v_currNamespace_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3(v_currNamespace_2711_, v___y_2712_, v___y_2713_);
lean_dec_ref(v___y_2712_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5(lean_object* v_env_2715_, lean_object* v_opts_2716_, lean_object* v_currNamespace_2717_, lean_object* v_openDecls_2718_, lean_object* v_n_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_){
_start:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = l_Lean_ResolveName_resolveGlobalName(v_env_2715_, v_opts_2716_, v_currNamespace_2717_, v_openDecls_2718_, v_n_2719_);
v___x_2723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2723_, 0, v___x_2722_);
lean_ctor_set(v___x_2723_, 1, v___y_2721_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5___boxed(lean_object* v_env_2724_, lean_object* v_opts_2725_, lean_object* v_currNamespace_2726_, lean_object* v_openDecls_2727_, lean_object* v_n_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v_res_2731_; 
v_res_2731_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5(v_env_2724_, v_opts_2725_, v_currNamespace_2726_, v_openDecls_2727_, v_n_2728_, v___y_2729_, v___y_2730_);
lean_dec_ref(v___y_2729_);
lean_dec_ref(v_opts_2725_);
lean_dec_ref(v_env_2724_);
return v_res_2731_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(lean_object* v_as_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_){
_start:
{
if (!lean_is_scalar(v_as_2732_))
{
lean_object* v_head_2738_; lean_object* v_tail_2739_; lean_object* v_fst_2740_; lean_object* v_snd_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v_scopes_2746_; lean_object* v___x_2747_; lean_object* v_opts_2748_; uint8_t v_hasTrace_2749_; 
v_head_2738_ = lean_ctor_get(v_as_2732_, 0);
lean_inc(v_head_2738_);
v_tail_2739_ = lean_ctor_get(v_as_2732_, 1);
lean_inc(v_tail_2739_);
lean_dec_ref_known(v_as_2732_, 2);
v_fst_2740_ = lean_ctor_get(v_head_2738_, 0);
lean_inc(v_fst_2740_);
v_snd_2741_ = lean_ctor_get(v_head_2738_, 1);
lean_inc(v_snd_2741_);
lean_dec(v_head_2738_);
v___x_2742_ = l_Lean_inheritedTraceOptions;
v___x_2743_ = lean_st_ref_get(v___x_2742_);
v___x_2744_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2745_ = lean_st_ref_get(v___y_2734_);
v_scopes_2746_ = lean_ctor_get(v___x_2745_, 2);
lean_inc(v_scopes_2746_);
lean_dec(v___x_2745_);
v___x_2747_ = l_List_head_x21___redArg(v___x_2744_, v_scopes_2746_);
lean_dec(v_scopes_2746_);
v_opts_2748_ = lean_ctor_get(v___x_2747_, 1);
lean_inc_ref(v_opts_2748_);
lean_dec(v___x_2747_);
v_hasTrace_2749_ = lean_ctor_get_uint8(v_opts_2748_, sizeof(void*)*1);
if (v_hasTrace_2749_ == 0)
{
lean_dec_ref(v_opts_2748_);
lean_dec(v___x_2743_);
lean_dec(v_snd_2741_);
lean_dec(v_fst_2740_);
v_as_2732_ = v_tail_2739_;
goto _start;
}
else
{
lean_object* v___x_2751_; lean_object* v___x_2752_; uint8_t v___x_2753_; 
v___x_2751_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3___closed__12));
lean_inc(v_fst_2740_);
v___x_2752_ = l_Lean_Name_append(v___x_2751_, v_fst_2740_);
v___x_2753_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2743_, v_opts_2748_, v___x_2752_);
lean_dec(v___x_2752_);
lean_dec_ref(v_opts_2748_);
lean_dec(v___x_2743_);
if (v___x_2753_ == 0)
{
lean_dec(v_snd_2741_);
lean_dec(v_fst_2740_);
v_as_2732_ = v_tail_2739_;
goto _start;
}
else
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2755_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2755_, 0, v_snd_2741_);
v___x_2756_ = l_Lean_MessageData_ofFormat(v___x_2755_);
v___x_2757_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__0(v_fst_2740_, v___x_2756_, v___y_2733_, v___y_2734_);
if (lean_ptr_tag(v___x_2757_) == 0)
{
lean_dec_ref_known(v___x_2757_, 1);
v_as_2732_ = v_tail_2739_;
goto _start;
}
else
{
lean_dec(v_tail_2739_);
return v___x_2757_;
}
}
}
}
else
{
lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2736_ = lean_box(0);
v___x_2737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2737_, 0, v___x_2736_);
return v___x_2737_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4___boxed(lean_object* v_as_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_){
_start:
{
lean_object* v_res_2763_; 
v_res_2763_ = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(v_as_2759_, v___y_2760_, v___y_2761_);
lean_dec(v___y_2761_);
lean_dec_ref(v___y_2760_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4(lean_object* v_env_2764_, lean_object* v_currNamespace_2765_, lean_object* v_openDecls_2766_, lean_object* v_n_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
v___x_2770_ = l_Lean_ResolveName_resolveNamespace(v_env_2764_, v_currNamespace_2765_, v_openDecls_2766_, v_n_2767_);
v___x_2771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2771_, 0, v___x_2770_);
lean_ctor_set(v___x_2771_, 1, v___y_2769_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4___boxed(lean_object* v_env_2772_, lean_object* v_currNamespace_2773_, lean_object* v_openDecls_2774_, lean_object* v_n_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v_res_2778_; 
v_res_2778_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4(v_env_2772_, v_currNamespace_2773_, v_openDecls_2774_, v_n_2775_, v___y_2776_, v___y_2777_);
lean_dec_ref(v___y_2776_);
lean_dec_ref(v_env_2772_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(lean_object* v_x_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v___x_2784_; lean_object* v_env_2785_; lean_object* v___f_2786_; lean_object* v___f_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v_scopes_2790_; lean_object* v___x_2791_; lean_object* v_opts_2792_; lean_object* v___x_2793_; 
v___x_2784_ = lean_st_ref_get(v___y_2782_);
v_env_2785_ = lean_ctor_get(v___x_2784_, 0);
lean_inc_ref_n(v_env_2785_, 3);
lean_dec(v___x_2784_);
v___f_2786_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2786_, 0, v_env_2785_);
v___f_2787_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_2787_, 0, v_env_2785_);
v___x_2788_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2789_ = lean_st_ref_get(v___y_2782_);
v_scopes_2790_ = lean_ctor_get(v___x_2789_, 2);
lean_inc(v_scopes_2790_);
lean_dec(v___x_2789_);
v___x_2791_ = l_List_head_x21___redArg(v___x_2788_, v_scopes_2790_);
lean_dec(v_scopes_2790_);
v_opts_2792_ = lean_ctor_get(v___x_2791_, 1);
lean_inc_ref(v_opts_2792_);
lean_dec(v___x_2791_);
v___x_2793_ = l_Lean_Elab_Command_getScope___redArg(v___y_2782_);
if (lean_ptr_tag(v___x_2793_) == 0)
{
lean_object* v_a_2794_; lean_object* v_currNamespace_2795_; lean_object* v___f_2796_; lean_object* v___x_2797_; 
v_a_2794_ = lean_ctor_get(v___x_2793_, 0);
lean_inc(v_a_2794_);
lean_dec_ref_known(v___x_2793_, 1);
v_currNamespace_2795_ = lean_ctor_get(v_a_2794_, 2);
lean_inc_n(v_currNamespace_2795_, 2);
lean_dec(v_a_2794_);
v___f_2796_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2796_, 0, v_currNamespace_2795_);
v___x_2797_ = l_Lean_Elab_Command_getScope___redArg(v___y_2782_);
if (lean_ptr_tag(v___x_2797_) == 0)
{
lean_object* v_a_2798_; lean_object* v_openDecls_2799_; lean_object* v___f_2800_; lean_object* v___f_2801_; lean_object* v_methods_2802_; lean_object* v___x_2803_; 
v_a_2798_ = lean_ctor_get(v___x_2797_, 0);
lean_inc(v_a_2798_);
lean_dec_ref_known(v___x_2797_, 1);
v_openDecls_2799_ = lean_ctor_get(v_a_2798_, 3);
lean_inc_n(v_openDecls_2799_, 2);
lean_dec(v_a_2798_);
lean_inc(v_currNamespace_2795_);
lean_inc_ref(v_env_2785_);
v___f_2800_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__4___boxed), 6, 3);
lean_closure_set(v___f_2800_, 0, v_env_2785_);
lean_closure_set(v___f_2800_, 1, v_currNamespace_2795_);
lean_closure_set(v___f_2800_, 2, v_openDecls_2799_);
v___f_2801_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___lam__5___boxed), 7, 4);
lean_closure_set(v___f_2801_, 0, v_env_2785_);
lean_closure_set(v___f_2801_, 1, v_opts_2792_);
lean_closure_set(v___f_2801_, 2, v_currNamespace_2795_);
lean_closure_set(v___f_2801_, 3, v_openDecls_2799_);
v_methods_2802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_2802_, 0, v___f_2787_);
lean_ctor_set(v_methods_2802_, 1, v___f_2796_);
lean_ctor_set(v_methods_2802_, 2, v___f_2786_);
lean_ctor_set(v_methods_2802_, 3, v___f_2800_);
lean_ctor_set(v_methods_2802_, 4, v___f_2801_);
v___x_2803_ = l_Lean_Elab_Command_getRef___redArg(v___y_2781_);
if (lean_ptr_tag(v___x_2803_) == 0)
{
lean_object* v_a_2804_; lean_object* v___x_2805_; 
v_a_2804_ = lean_ctor_get(v___x_2803_, 0);
lean_inc(v_a_2804_);
lean_dec_ref_known(v___x_2803_, 1);
v___x_2805_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_2781_);
if (lean_ptr_tag(v___x_2805_) == 0)
{
lean_object* v_a_2806_; lean_object* v_currRecDepth_2807_; lean_object* v_quotContext_x3f_2808_; lean_object* v_a_2810_; 
v_a_2806_ = lean_ctor_get(v___x_2805_, 0);
lean_inc(v_a_2806_);
lean_dec_ref_known(v___x_2805_, 1);
v_currRecDepth_2807_ = lean_ctor_get(v___y_2781_, 2);
v_quotContext_x3f_2808_ = lean_ctor_get(v___y_2781_, 5);
if (!lean_is_scalar(v_quotContext_x3f_2808_))
{
lean_object* v_val_2886_; 
v_val_2886_ = lean_ctor_get(v_quotContext_x3f_2808_, 0);
lean_inc(v_val_2886_);
v_a_2810_ = v_val_2886_;
goto v___jp_2809_;
}
else
{
lean_object* v___x_2884_; lean_object* v_a_2885_; 
v___x_2884_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_2782_);
v_a_2885_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_a_2885_);
lean_dec_ref(v___x_2884_);
v_a_2810_ = v_a_2885_;
goto v___jp_2809_;
}
v___jp_2809_:
{
lean_object* v___x_2811_; lean_object* v_maxRecDepth_2812_; lean_object* v___x_2813_; lean_object* v_nextMacroScope_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2811_ = lean_st_ref_get(v___y_2782_);
v_maxRecDepth_2812_ = lean_ctor_get(v___x_2811_, 5);
lean_inc(v_maxRecDepth_2812_);
lean_dec(v___x_2811_);
v___x_2813_ = lean_st_ref_get(v___y_2782_);
v_nextMacroScope_2814_ = lean_ctor_get(v___x_2813_, 4);
lean_inc(v_nextMacroScope_2814_);
lean_dec(v___x_2813_);
lean_inc(v_currRecDepth_2807_);
v___x_2815_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2815_, 0, v_methods_2802_);
lean_ctor_set(v___x_2815_, 1, v_a_2810_);
lean_ctor_set(v___x_2815_, 2, v_a_2806_);
lean_ctor_set(v___x_2815_, 3, v_currRecDepth_2807_);
lean_ctor_set(v___x_2815_, 4, v_maxRecDepth_2812_);
lean_ctor_set(v___x_2815_, 5, v_a_2804_);
v___x_2816_ = lean_box(0);
v___x_2817_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2817_, 0, v_nextMacroScope_2814_);
lean_ctor_set(v___x_2817_, 1, v___x_2816_);
lean_ctor_set(v___x_2817_, 2, v___x_2816_);
v___x_2818_ = lean_apply_2(v_x_2780_, v___x_2815_, v___x_2817_);
if (lean_ptr_tag(v___x_2818_) == 0)
{
lean_object* v_a_2819_; lean_object* v_a_2820_; lean_object* v_macroScope_2821_; lean_object* v_traceMsgs_2822_; lean_object* v_expandedMacroDecls_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; 
v_a_2819_ = lean_ctor_get(v___x_2818_, 1);
lean_inc(v_a_2819_);
v_a_2820_ = lean_ctor_get(v___x_2818_, 0);
lean_inc(v_a_2820_);
lean_dec_ref_known(v___x_2818_, 2);
v_macroScope_2821_ = lean_ctor_get(v_a_2819_, 0);
lean_inc(v_macroScope_2821_);
v_traceMsgs_2822_ = lean_ctor_get(v_a_2819_, 1);
lean_inc(v_traceMsgs_2822_);
v_expandedMacroDecls_2823_ = lean_ctor_get(v_a_2819_, 2);
lean_inc(v_expandedMacroDecls_2823_);
lean_dec(v_a_2819_);
v___x_2824_ = lean_box(0);
v___x_2825_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(v_expandedMacroDecls_2823_, v___x_2824_, v___y_2781_, v___y_2782_);
lean_dec(v_expandedMacroDecls_2823_);
if (lean_ptr_tag(v___x_2825_) == 0)
{
lean_object* v___x_2826_; lean_object* v_env_2827_; lean_object* v_messages_2828_; lean_object* v_scopes_2829_; lean_object* v_usedQuotCtxts_2830_; lean_object* v_maxRecDepth_2831_; lean_object* v_ngen_2832_; lean_object* v_auxDeclNGen_2833_; lean_object* v_infoState_2834_; lean_object* v_traceState_2835_; lean_object* v_snapshotTasks_2836_; lean_object* v_prevLinterStates_2837_; lean_object* v_codeQualityEntryTasks_2838_; lean_object* v___x_2840_; uint8_t v_isShared_2841_; uint8_t v_isSharedCheck_2864_; 
lean_dec_ref_known(v___x_2825_, 1);
v___x_2826_ = lean_st_ref_take(v___y_2782_);
v_env_2827_ = lean_ctor_get(v___x_2826_, 0);
v_messages_2828_ = lean_ctor_get(v___x_2826_, 1);
v_scopes_2829_ = lean_ctor_get(v___x_2826_, 2);
v_usedQuotCtxts_2830_ = lean_ctor_get(v___x_2826_, 3);
v_maxRecDepth_2831_ = lean_ctor_get(v___x_2826_, 5);
v_ngen_2832_ = lean_ctor_get(v___x_2826_, 6);
v_auxDeclNGen_2833_ = lean_ctor_get(v___x_2826_, 7);
v_infoState_2834_ = lean_ctor_get(v___x_2826_, 8);
v_traceState_2835_ = lean_ctor_get(v___x_2826_, 9);
v_snapshotTasks_2836_ = lean_ctor_get(v___x_2826_, 10);
v_prevLinterStates_2837_ = lean_ctor_get(v___x_2826_, 11);
v_codeQualityEntryTasks_2838_ = lean_ctor_get(v___x_2826_, 12);
v_isSharedCheck_2864_ = !lean_is_exclusive(v___x_2826_);
if (v_isSharedCheck_2864_ == 0)
{
lean_object* v_unused_2865_; 
v_unused_2865_ = lean_ctor_get(v___x_2826_, 4);
lean_dec(v_unused_2865_);
v___x_2840_ = v___x_2826_;
v_isShared_2841_ = v_isSharedCheck_2864_;
goto v_resetjp_2839_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2838_);
lean_inc(v_prevLinterStates_2837_);
lean_inc(v_snapshotTasks_2836_);
lean_inc(v_traceState_2835_);
lean_inc(v_infoState_2834_);
lean_inc(v_auxDeclNGen_2833_);
lean_inc(v_ngen_2832_);
lean_inc(v_maxRecDepth_2831_);
lean_inc(v_usedQuotCtxts_2830_);
lean_inc(v_scopes_2829_);
lean_inc(v_messages_2828_);
lean_inc(v_env_2827_);
lean_dec(v___x_2826_);
v___x_2840_ = lean_box(0);
v_isShared_2841_ = v_isSharedCheck_2864_;
goto v_resetjp_2839_;
}
v_resetjp_2839_:
{
lean_object* v___x_2843_; 
if (v_isShared_2841_ == 0)
{
lean_ctor_set(v___x_2840_, 4, v_macroScope_2821_);
v___x_2843_ = v___x_2840_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v_env_2827_);
lean_ctor_set(v_reuseFailAlloc_2863_, 1, v_messages_2828_);
lean_ctor_set(v_reuseFailAlloc_2863_, 2, v_scopes_2829_);
lean_ctor_set(v_reuseFailAlloc_2863_, 3, v_usedQuotCtxts_2830_);
lean_ctor_set(v_reuseFailAlloc_2863_, 4, v_macroScope_2821_);
lean_ctor_set(v_reuseFailAlloc_2863_, 5, v_maxRecDepth_2831_);
lean_ctor_set(v_reuseFailAlloc_2863_, 6, v_ngen_2832_);
lean_ctor_set(v_reuseFailAlloc_2863_, 7, v_auxDeclNGen_2833_);
lean_ctor_set(v_reuseFailAlloc_2863_, 8, v_infoState_2834_);
lean_ctor_set(v_reuseFailAlloc_2863_, 9, v_traceState_2835_);
lean_ctor_set(v_reuseFailAlloc_2863_, 10, v_snapshotTasks_2836_);
lean_ctor_set(v_reuseFailAlloc_2863_, 11, v_prevLinterStates_2837_);
lean_ctor_set(v_reuseFailAlloc_2863_, 12, v_codeQualityEntryTasks_2838_);
v___x_2843_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2844_ = lean_st_ref_put(v___y_2782_, v___x_2843_);
v___x_2845_ = l_List_reverse___redArg(v_traceMsgs_2822_);
v___x_2846_ = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__4(v___x_2845_, v___y_2781_, v___y_2782_);
if (lean_ptr_tag(v___x_2846_) == 0)
{
lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2853_; 
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2846_);
if (v_isSharedCheck_2853_ == 0)
{
lean_object* v_unused_2854_; 
v_unused_2854_ = lean_ctor_get(v___x_2846_, 0);
lean_dec(v_unused_2854_);
v___x_2848_ = v___x_2846_;
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
else
{
lean_dec(v___x_2846_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2851_; 
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 0, v_a_2820_);
v___x_2851_ = v___x_2848_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_a_2820_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
}
else
{
lean_object* v_a_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2862_; 
lean_dec(v_a_2820_);
v_a_2855_ = lean_ctor_get(v___x_2846_, 0);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___x_2846_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2857_ = v___x_2846_;
v_isShared_2858_ = v_isSharedCheck_2862_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_a_2855_);
lean_dec(v___x_2846_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2862_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2860_; 
if (v_isShared_2858_ == 0)
{
v___x_2860_ = v___x_2857_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_a_2855_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
return v___x_2860_;
}
}
}
}
}
}
else
{
lean_object* v_a_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2873_; 
lean_dec(v_traceMsgs_2822_);
lean_dec(v_macroScope_2821_);
lean_dec(v_a_2820_);
v_a_2866_ = lean_ctor_get(v___x_2825_, 0);
v_isSharedCheck_2873_ = !lean_is_exclusive(v___x_2825_);
if (v_isSharedCheck_2873_ == 0)
{
v___x_2868_ = v___x_2825_;
v_isShared_2869_ = v_isSharedCheck_2873_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_a_2866_);
lean_dec(v___x_2825_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2873_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v___x_2871_; 
if (v_isShared_2869_ == 0)
{
v___x_2871_ = v___x_2868_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v_a_2866_);
v___x_2871_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
return v___x_2871_;
}
}
}
}
else
{
lean_object* v_a_2874_; 
v_a_2874_ = lean_ctor_get(v___x_2818_, 0);
lean_inc(v_a_2874_);
lean_dec_ref_known(v___x_2818_, 2);
if (!lean_is_scalar(v_a_2874_))
{
lean_object* v_a_2875_; lean_object* v_a_2876_; lean_object* v___x_2877_; uint8_t v___x_2878_; 
v_a_2875_ = lean_ctor_get(v_a_2874_, 0);
lean_inc(v_a_2875_);
v_a_2876_ = lean_ctor_get(v_a_2874_, 1);
lean_inc_ref(v_a_2876_);
lean_dec_ref_known(v_a_2874_, 2);
v___x_2877_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___closed__0));
v___x_2878_ = lean_string_dec_eq(v_a_2876_, v___x_2877_);
if (v___x_2878_ == 0)
{
lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2879_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2879_, 0, v_a_2876_);
v___x_2880_ = l_Lean_MessageData_ofFormat(v___x_2879_);
v___x_2881_ = l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabElabRulesAux_spec__3___redArg(v_a_2875_, v___x_2880_, v___y_2781_, v___y_2782_);
lean_dec(v_a_2875_);
return v___x_2881_;
}
else
{
lean_object* v___x_2882_; 
lean_dec_ref(v_a_2876_);
v___x_2882_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(v_a_2875_);
return v___x_2882_;
}
}
else
{
lean_object* v___x_2883_; 
v___x_2883_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_2883_;
}
}
}
}
else
{
lean_object* v_a_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2894_; 
lean_dec(v_a_2804_);
lean_dec_ref_known(v_methods_2802_, 5);
lean_dec_ref(v_x_2780_);
v_a_2887_ = lean_ctor_get(v___x_2805_, 0);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2805_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2889_ = v___x_2805_;
v_isShared_2890_ = v_isSharedCheck_2894_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_a_2887_);
lean_dec(v___x_2805_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2894_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2892_; 
if (v_isShared_2890_ == 0)
{
v___x_2892_ = v___x_2889_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v_a_2887_);
v___x_2892_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
return v___x_2892_;
}
}
}
}
else
{
lean_object* v_a_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2902_; 
lean_dec_ref_known(v_methods_2802_, 5);
lean_dec_ref(v_x_2780_);
v_a_2895_ = lean_ctor_get(v___x_2803_, 0);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2803_);
if (v_isSharedCheck_2902_ == 0)
{
v___x_2897_ = v___x_2803_;
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_a_2895_);
lean_dec(v___x_2803_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2900_; 
if (v_isShared_2898_ == 0)
{
v___x_2900_ = v___x_2897_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_a_2895_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
return v___x_2900_;
}
}
}
}
else
{
lean_object* v_a_2903_; lean_object* v___x_2905_; uint8_t v_isShared_2906_; uint8_t v_isSharedCheck_2910_; 
lean_dec_ref(v___f_2796_);
lean_dec(v_currNamespace_2795_);
lean_dec_ref(v_opts_2792_);
lean_dec_ref(v___f_2787_);
lean_dec_ref(v___f_2786_);
lean_dec_ref(v_env_2785_);
lean_dec_ref(v_x_2780_);
v_a_2903_ = lean_ctor_get(v___x_2797_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v___x_2797_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2905_ = v___x_2797_;
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
else
{
lean_inc(v_a_2903_);
lean_dec(v___x_2797_);
v___x_2905_ = lean_box(0);
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
v_resetjp_2904_:
{
lean_object* v___x_2908_; 
if (v_isShared_2906_ == 0)
{
v___x_2908_ = v___x_2905_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_a_2903_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
}
}
else
{
lean_object* v_a_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2918_; 
lean_dec_ref(v_opts_2792_);
lean_dec_ref(v___f_2787_);
lean_dec_ref(v___f_2786_);
lean_dec_ref(v_env_2785_);
lean_dec_ref(v_x_2780_);
v_a_2911_ = lean_ctor_get(v___x_2793_, 0);
v_isSharedCheck_2918_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2918_ == 0)
{
v___x_2913_ = v___x_2793_;
v_isShared_2914_ = v_isSharedCheck_2918_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_a_2911_);
lean_dec(v___x_2793_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2918_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v___x_2916_; 
if (v_isShared_2914_ == 0)
{
v___x_2916_ = v___x_2913_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_a_2911_);
v___x_2916_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
return v___x_2916_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg___boxed(lean_object* v_x_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
lean_object* v_res_2923_; 
v_res_2923_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(v_x_2919_, v___y_2920_, v___y_2921_);
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
return v_res_2923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElab(lean_object* v_x_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_){
_start:
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2977_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___x_3009_; uint8_t v___x_3010_; 
v___x_2967_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__0));
v___x_2968_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__1));
v___x_3009_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__3));
lean_inc(v_x_2963_);
v___x_3010_ = l_Lean_Syntax_isOfKind(v_x_2963_, v___x_3009_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; 
lean_dec(v_x_2963_);
v___x_3011_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3011_;
}
else
{
lean_object* v___x_3012_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v___y_3017_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; uint8_t v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; size_t v___y_3084_; lean_object* v___y_3085_; uint8_t v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3163_; lean_object* v___y_3164_; lean_object* v___y_3165_; lean_object* v___y_3166_; lean_object* v___y_3167_; lean_object* v___y_3168_; lean_object* v___y_3169_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v___y_3172_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; size_t v___y_3176_; lean_object* v___y_3177_; uint8_t v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v___y_3202_; lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; size_t v___y_3216_; lean_object* v___y_3217_; uint8_t v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3232_; lean_object* v___y_3233_; lean_object* v___y_3234_; lean_object* v___y_3235_; lean_object* v___y_3236_; lean_object* v___y_3237_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v___y_3240_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v___y_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; lean_object* v___y_3250_; lean_object* v___y_3251_; size_t v___y_3252_; lean_object* v___y_3253_; uint8_t v___y_3269_; lean_object* v___y_3270_; lean_object* v___y_3271_; lean_object* v___y_3272_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v___y_3278_; lean_object* v___y_3279_; lean_object* v___y_3280_; lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; size_t v___y_3287_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v_expectedType_x3f_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3369_; lean_object* v___y_3370_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v_prio_x3f_3375_; lean_object* v___y_3376_; lean_object* v___y_3377_; lean_object* v___y_3394_; lean_object* v___y_3395_; lean_object* v___y_3396_; lean_object* v___y_3397_; lean_object* v___y_3398_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v_name_x3f_3405_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v___y_3421_; lean_object* v___y_3422_; lean_object* v___y_3423_; lean_object* v___y_3424_; lean_object* v___y_3425_; lean_object* v___y_3426_; lean_object* v___y_3427_; lean_object* v___y_3428_; lean_object* v___y_3429_; lean_object* v___y_3430_; lean_object* v_prec_x3f_3431_; lean_object* v___y_3432_; lean_object* v___y_3433_; lean_object* v___y_3447_; lean_object* v___y_3448_; lean_object* v_attrs_x3f_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; lean_object* v_doc_x3f_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___x_3489_; uint8_t v___x_3490_; 
v___x_3012_ = lean_unsigned_to_nat(0u);
v___x_3489_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3012_);
v___x_3490_ = l_Lean_Syntax_isNone(v___x_3489_);
if (v___x_3490_ == 0)
{
lean_object* v___x_3491_; uint8_t v___x_3492_; 
v___x_3491_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3489_);
v___x_3492_ = l_Lean_Syntax_matchesNull(v___x_3489_, v___x_3491_);
if (v___x_3492_ == 0)
{
lean_object* v___x_3493_; 
lean_dec(v___x_3489_);
lean_dec(v_x_2963_);
v___x_3493_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3493_;
}
else
{
lean_object* v_doc_x3f_3494_; lean_object* v___x_3495_; uint8_t v___x_3496_; 
v_doc_x3f_3494_ = l_Lean_Syntax_getArg(v___x_3489_, v___x_3012_);
lean_dec(v___x_3489_);
v___x_3495_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__6));
lean_inc(v_doc_x3f_3494_);
v___x_3496_ = l_Lean_Syntax_isOfKind(v_doc_x3f_3494_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_object* v___x_3497_; 
lean_dec(v_doc_x3f_3494_);
lean_dec(v_x_2963_);
v___x_3497_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3497_;
}
else
{
lean_object* v___x_3498_; 
v___x_3498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3498_, 0, v_doc_x3f_3494_);
v_doc_x3f_3473_ = v___x_3498_;
v___y_3474_ = v_a_2964_;
v___y_3475_ = v_a_2965_;
goto v___jp_3472_;
}
}
}
else
{
lean_object* v___x_3499_; 
lean_dec(v___x_3489_);
v___x_3499_ = lean_box(0);
v_doc_x3f_3473_ = v___x_3499_;
v___y_3474_ = v_a_2964_;
v___y_3475_ = v_a_2965_;
goto v___jp_3472_;
}
v___jp_3013_:
{
lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; 
lean_inc_ref_n(v___y_3024_, 2);
v___x_3030_ = l_Array_append___redArg(v___y_3024_, v___y_3029_);
lean_dec_ref(v___y_3029_);
lean_inc_n(v___y_3026_, 3);
lean_inc_n(v___y_3023_, 6);
v___x_3031_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3031_, 0, v___y_3023_);
lean_ctor_set(v___x_3031_, 1, v___y_3026_);
lean_ctor_set(v___x_3031_, 2, v___x_3030_);
v___x_3032_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3032_, 0, v___y_3023_);
lean_ctor_set(v___x_3032_, 1, v___y_3026_);
lean_ctor_set(v___x_3032_, 2, v___y_3024_);
lean_inc_ref(v___x_3032_);
lean_inc(v___y_3014_);
v___x_3033_ = l_Lean_Syntax_node1(v___y_3023_, v___y_3014_, v___x_3032_);
lean_inc_ref(v___y_3028_);
v___x_3034_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3034_, 0, v___y_3023_);
lean_ctor_set(v___x_3034_, 1, v___y_3028_);
lean_inc_ref(v___y_3027_);
v___x_3035_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3035_, 0, v___y_3023_);
lean_ctor_set(v___x_3035_, 1, v___y_3027_);
v___x_3036_ = l_Lean_Syntax_node2(v___y_3023_, v___y_3026_, v___x_3035_, v___y_3015_);
if (lean_obj_tag(v___y_3017_) == 1)
{
lean_object* v_val_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; 
v_val_3037_ = lean_ctor_get(v___y_3017_, 0);
lean_inc(v_val_3037_);
lean_dec_ref_known(v___y_3017_, 1);
v___x_3038_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__0));
lean_inc(v___y_3023_);
v___x_3039_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3039_, 0, v___y_3023_);
lean_ctor_set(v___x_3039_, 1, v___x_3038_);
v___x_3040_ = l_Array_mkArray2___redArg(v___x_3039_, v_val_3037_);
v___y_2970_ = v___x_3031_;
v___y_2971_ = v___y_3016_;
v___y_2972_ = v___x_3032_;
v___y_2973_ = v___y_3018_;
v___y_2974_ = v___y_3019_;
v___y_2975_ = v___y_3020_;
v___y_2976_ = v___y_3021_;
v___y_2977_ = v___y_3023_;
v___y_2978_ = v___y_3022_;
v___y_2979_ = v___x_3033_;
v___y_2980_ = v___y_3024_;
v___y_2981_ = v___x_3036_;
v___y_2982_ = v___y_3025_;
v___y_2983_ = v___y_3026_;
v___y_2984_ = v___x_3034_;
v___y_2985_ = v___x_3040_;
goto v___jp_2969_;
}
else
{
lean_object* v___x_3041_; 
lean_dec(v___y_3017_);
v___x_3041_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_2970_ = v___x_3031_;
v___y_2971_ = v___y_3016_;
v___y_2972_ = v___x_3032_;
v___y_2973_ = v___y_3018_;
v___y_2974_ = v___y_3019_;
v___y_2975_ = v___y_3020_;
v___y_2976_ = v___y_3021_;
v___y_2977_ = v___y_3023_;
v___y_2978_ = v___y_3022_;
v___y_2979_ = v___x_3033_;
v___y_2980_ = v___y_3024_;
v___y_2981_ = v___x_3036_;
v___y_2982_ = v___y_3025_;
v___y_2983_ = v___y_3026_;
v___y_2984_ = v___x_3034_;
v___y_2985_ = v___x_3041_;
goto v___jp_2969_;
}
}
v___jp_3042_:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3057_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElabRulesAux_spec__2___closed__0));
v___x_3058_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__0));
if (lean_obj_tag(v___y_3046_) == 1)
{
lean_object* v_val_3059_; lean_object* v___x_3060_; 
v_val_3059_ = lean_ctor_get(v___y_3046_, 0);
lean_inc(v_val_3059_);
lean_dec_ref_known(v___y_3046_, 1);
v___x_3060_ = l_Array_mkArray1___redArg(v_val_3059_);
v___y_3014_ = v___y_3043_;
v___y_3015_ = v___y_3044_;
v___y_3016_ = v___y_3045_;
v___y_3017_ = v___y_3047_;
v___y_3018_ = v___x_3058_;
v___y_3019_ = v___y_3048_;
v___y_3020_ = v___y_3049_;
v___y_3021_ = v___y_3050_;
v___y_3022_ = v___y_3051_;
v___y_3023_ = v___y_3052_;
v___y_3024_ = v___y_3053_;
v___y_3025_ = v___y_3054_;
v___y_3026_ = v___y_3055_;
v___y_3027_ = v___y_3056_;
v___y_3028_ = v___x_3057_;
v___y_3029_ = v___x_3060_;
goto v___jp_3013_;
}
else
{
lean_object* v___x_3061_; 
lean_dec(v___y_3046_);
v___x_3061_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_3014_ = v___y_3043_;
v___y_3015_ = v___y_3044_;
v___y_3016_ = v___y_3045_;
v___y_3017_ = v___y_3047_;
v___y_3018_ = v___x_3058_;
v___y_3019_ = v___y_3048_;
v___y_3020_ = v___y_3049_;
v___y_3021_ = v___y_3050_;
v___y_3022_ = v___y_3051_;
v___y_3023_ = v___y_3052_;
v___y_3024_ = v___y_3053_;
v___y_3025_ = v___y_3054_;
v___y_3026_ = v___y_3055_;
v___y_3027_ = v___y_3056_;
v___y_3028_ = v___x_3057_;
v___y_3029_ = v___x_3061_;
goto v___jp_3013_;
}
}
v___jp_3062_:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; size_t v_sz_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; 
lean_inc_ref_n(v___y_3080_, 2);
v___x_3086_ = l_Array_append___redArg(v___y_3080_, v___y_3085_);
lean_dec_ref(v___y_3085_);
lean_inc_n(v___y_3083_, 3);
lean_inc_n(v___y_3078_, 9);
v___x_3087_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3087_, 0, v___y_3078_);
lean_ctor_set(v___x_3087_, 1, v___y_3083_);
lean_ctor_set(v___x_3087_, 2, v___x_3086_);
v___x_3088_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__5));
v___x_3089_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__1));
v___x_3090_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3090_, 0, v___y_3078_);
lean_ctor_set(v___x_3090_, 1, v___x_3089_);
v___x_3091_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__6));
v___x_3092_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3092_, 0, v___y_3078_);
lean_ctor_set(v___x_3092_, 1, v___x_3091_);
v___x_3093_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_3094_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3094_, 0, v___y_3078_);
lean_ctor_set(v___x_3094_, 1, v___x_3093_);
v___x_3095_ = l_Nat_reprFast(v___y_3069_);
lean_dec(v___y_3069_);
v___x_3096_ = lean_box(2);
v___x_3097_ = l_Lean_Syntax_mkNumLit(v___x_3095_, v___x_3096_);
v___x_3098_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__3));
v___x_3099_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3099_, 0, v___y_3078_);
lean_ctor_set(v___x_3099_, 1, v___x_3098_);
v___x_3100_ = l_Lean_Syntax_node5(v___y_3078_, v___x_3088_, v___x_3090_, v___x_3092_, v___x_3094_, v___x_3097_, v___x_3099_);
v___x_3101_ = l_Lean_Syntax_node1(v___y_3078_, v___y_3083_, v___x_3100_);
v_sz_3102_ = lean_array_size(v___y_3070_);
v___x_3103_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__2(v_sz_3102_, v___y_3084_, v___y_3070_);
v___x_3104_ = l_Array_append___redArg(v___y_3080_, v___x_3103_);
lean_dec_ref(v___x_3103_);
v___x_3105_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3105_, 0, v___y_3078_);
lean_ctor_set(v___x_3105_, 1, v___y_3083_);
lean_ctor_set(v___x_3105_, 2, v___x_3104_);
v___x_3106_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
v___x_3107_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3107_, 0, v___y_3078_);
lean_ctor_set(v___x_3107_, 1, v___x_3106_);
v___x_3108_ = lean_unsigned_to_nat(10u);
v___x_3109_ = lean_mk_empty_array_with_capacity(v___x_3108_);
v___x_3110_ = lean_array_push(v___x_3109_, v___y_3076_);
v___x_3111_ = lean_array_push(v___x_3110_, v___y_3065_);
v___x_3112_ = lean_array_push(v___x_3111_, v___y_3064_);
v___x_3113_ = lean_array_push(v___x_3112_, v___y_3067_);
v___x_3114_ = lean_array_push(v___x_3113_, v___y_3073_);
v___x_3115_ = lean_array_push(v___x_3114_, v___x_3087_);
v___x_3116_ = lean_array_push(v___x_3115_, v___x_3101_);
v___x_3117_ = lean_array_push(v___x_3116_, v___x_3105_);
v___x_3118_ = lean_array_push(v___x_3117_, v___x_3107_);
lean_inc(v___y_3071_);
v___x_3119_ = lean_array_push(v___x_3118_, v___y_3071_);
lean_inc(v___y_3066_);
v___x_3120_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3120_, 0, v___y_3078_);
lean_ctor_set(v___x_3120_, 1, v___y_3066_);
lean_ctor_set(v___x_3120_, 2, v___x_3119_);
v___x_3121_ = l_Lean_Elab_Command_elabSyntax(v___x_3120_, v___y_3082_, v___y_3077_);
if (lean_ptr_tag(v___x_3121_) == 0)
{
lean_object* v_a_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
v_a_3122_ = lean_ctor_get(v___x_3121_, 0);
lean_inc(v_a_3122_);
lean_dec_ref_known(v___x_3121_, 1);
v___x_3123_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3123_, 0, v___x_3096_);
lean_ctor_set(v___x_3123_, 1, v_a_3122_);
lean_ctor_set(v___x_3123_, 2, v___y_3081_);
v___x_3124_ = l_Lean_Elab_Command_getRef___redArg(v___y_3082_);
if (lean_ptr_tag(v___x_3124_) == 0)
{
lean_object* v_a_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v_a_3125_ = lean_ctor_get(v___x_3124_, 0);
lean_inc(v_a_3125_);
lean_dec_ref_known(v___x_3124_, 1);
v___x_3126_ = l_Lean_SourceInfo_fromRef(v_a_3125_, v___y_3063_);
lean_dec(v_a_3125_);
v___x_3127_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_3082_);
if (lean_ptr_tag(v___x_3127_) == 0)
{
lean_object* v_quotContext_x3f_3128_; 
lean_dec_ref_known(v___x_3127_, 1);
v_quotContext_x3f_3128_ = lean_ctor_get(v___y_3082_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3128_))
{
v___y_3043_ = v___y_3068_;
v___y_3044_ = v___y_3071_;
v___y_3045_ = v___y_3072_;
v___y_3046_ = v___y_3074_;
v___y_3047_ = v___y_3075_;
v___y_3048_ = v___y_3077_;
v___y_3049_ = v___x_3123_;
v___y_3050_ = v___x_3098_;
v___y_3051_ = v___y_3079_;
v___y_3052_ = v___x_3126_;
v___y_3053_ = v___y_3080_;
v___y_3054_ = v___y_3082_;
v___y_3055_ = v___y_3083_;
v___y_3056_ = v___x_3106_;
goto v___jp_3042_;
}
else
{
lean_object* v___x_3129_; 
v___x_3129_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_3077_);
lean_dec_ref(v___x_3129_);
v___y_3043_ = v___y_3068_;
v___y_3044_ = v___y_3071_;
v___y_3045_ = v___y_3072_;
v___y_3046_ = v___y_3074_;
v___y_3047_ = v___y_3075_;
v___y_3048_ = v___y_3077_;
v___y_3049_ = v___x_3123_;
v___y_3050_ = v___x_3098_;
v___y_3051_ = v___y_3079_;
v___y_3052_ = v___x_3126_;
v___y_3053_ = v___y_3080_;
v___y_3054_ = v___y_3082_;
v___y_3055_ = v___y_3083_;
v___y_3056_ = v___x_3106_;
goto v___jp_3042_;
}
}
else
{
lean_object* v_a_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3137_; 
lean_dec(v___x_3126_);
lean_dec_ref_known(v___x_3123_, 3);
lean_dec(v___y_3079_);
lean_dec(v___y_3075_);
lean_dec(v___y_3074_);
lean_dec(v___y_3071_);
v_a_3130_ = lean_ctor_get(v___x_3127_, 0);
v_isSharedCheck_3137_ = !lean_is_exclusive(v___x_3127_);
if (v_isSharedCheck_3137_ == 0)
{
v___x_3132_ = v___x_3127_;
v_isShared_3133_ = v_isSharedCheck_3137_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_a_3130_);
lean_dec(v___x_3127_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3137_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v___x_3135_; 
if (v_isShared_3133_ == 0)
{
v___x_3135_ = v___x_3132_;
goto v_reusejp_3134_;
}
else
{
lean_object* v_reuseFailAlloc_3136_; 
v_reuseFailAlloc_3136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3136_, 0, v_a_3130_);
v___x_3135_ = v_reuseFailAlloc_3136_;
goto v_reusejp_3134_;
}
v_reusejp_3134_:
{
return v___x_3135_;
}
}
}
}
else
{
lean_object* v_a_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3145_; 
lean_dec_ref_known(v___x_3123_, 3);
lean_dec(v___y_3079_);
lean_dec(v___y_3075_);
lean_dec(v___y_3074_);
lean_dec(v___y_3071_);
v_a_3138_ = lean_ctor_get(v___x_3124_, 0);
v_isSharedCheck_3145_ = !lean_is_exclusive(v___x_3124_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3140_ = v___x_3124_;
v_isShared_3141_ = v_isSharedCheck_3145_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_a_3138_);
lean_dec(v___x_3124_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3145_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v___x_3143_; 
if (v_isShared_3141_ == 0)
{
v___x_3143_ = v___x_3140_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v_a_3138_);
v___x_3143_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
return v___x_3143_;
}
}
}
}
else
{
lean_object* v_a_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3153_; 
lean_dec_ref(v___y_3081_);
lean_dec(v___y_3079_);
lean_dec(v___y_3075_);
lean_dec(v___y_3074_);
lean_dec(v___y_3071_);
v_a_3146_ = lean_ctor_get(v___x_3121_, 0);
v_isSharedCheck_3153_ = !lean_is_exclusive(v___x_3121_);
if (v_isSharedCheck_3153_ == 0)
{
v___x_3148_ = v___x_3121_;
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_a_3146_);
lean_dec(v___x_3121_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v___x_3151_; 
if (v_isShared_3149_ == 0)
{
v___x_3151_ = v___x_3148_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_a_3146_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
v___jp_3154_:
{
lean_object* v___x_3178_; lean_object* v___x_3179_; 
lean_inc_ref(v___y_3172_);
v___x_3178_ = l_Array_append___redArg(v___y_3172_, v___y_3177_);
lean_dec_ref(v___y_3177_);
lean_inc(v___y_3175_);
lean_inc(v___y_3169_);
v___x_3179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3179_, 0, v___y_3169_);
lean_ctor_set(v___x_3179_, 1, v___y_3175_);
lean_ctor_set(v___x_3179_, 2, v___x_3178_);
if (lean_obj_tag(v___y_3170_) == 1)
{
lean_object* v_val_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; 
v_val_3180_ = lean_ctor_get(v___y_3170_, 0);
lean_inc(v_val_3180_);
lean_dec_ref_known(v___y_3170_, 1);
v___x_3181_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__8));
v___x_3182_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__1));
lean_inc_n(v___y_3169_, 5);
v___x_3183_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3183_, 0, v___y_3169_);
lean_ctor_set(v___x_3183_, 1, v___x_3182_);
v___x_3184_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__9));
v___x_3185_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3185_, 0, v___y_3169_);
lean_ctor_set(v___x_3185_, 1, v___x_3184_);
v___x_3186_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__12));
v___x_3187_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___y_3169_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
v___x_3188_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__1___closed__3));
v___x_3189_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3189_, 0, v___y_3169_);
lean_ctor_set(v___x_3189_, 1, v___x_3188_);
v___x_3190_ = l_Lean_Syntax_node5(v___y_3169_, v___x_3181_, v___x_3183_, v___x_3185_, v___x_3187_, v_val_3180_, v___x_3189_);
v___x_3191_ = l_Array_mkArray1___redArg(v___x_3190_);
v___y_3063_ = v___y_3155_;
v___y_3064_ = v___y_3156_;
v___y_3065_ = v___y_3157_;
v___y_3066_ = v___y_3158_;
v___y_3067_ = v___y_3159_;
v___y_3068_ = v___y_3160_;
v___y_3069_ = v___y_3161_;
v___y_3070_ = v___y_3162_;
v___y_3071_ = v___y_3163_;
v___y_3072_ = v___y_3164_;
v___y_3073_ = v___x_3179_;
v___y_3074_ = v___y_3165_;
v___y_3075_ = v___y_3166_;
v___y_3076_ = v___y_3167_;
v___y_3077_ = v___y_3168_;
v___y_3078_ = v___y_3169_;
v___y_3079_ = v___y_3171_;
v___y_3080_ = v___y_3172_;
v___y_3081_ = v___y_3174_;
v___y_3082_ = v___y_3173_;
v___y_3083_ = v___y_3175_;
v___y_3084_ = v___y_3176_;
v___y_3085_ = v___x_3191_;
goto v___jp_3062_;
}
else
{
lean_object* v___x_3192_; 
lean_dec(v___y_3170_);
v___x_3192_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_3063_ = v___y_3155_;
v___y_3064_ = v___y_3156_;
v___y_3065_ = v___y_3157_;
v___y_3066_ = v___y_3158_;
v___y_3067_ = v___y_3159_;
v___y_3068_ = v___y_3160_;
v___y_3069_ = v___y_3161_;
v___y_3070_ = v___y_3162_;
v___y_3071_ = v___y_3163_;
v___y_3072_ = v___y_3164_;
v___y_3073_ = v___x_3179_;
v___y_3074_ = v___y_3165_;
v___y_3075_ = v___y_3166_;
v___y_3076_ = v___y_3167_;
v___y_3077_ = v___y_3168_;
v___y_3078_ = v___y_3169_;
v___y_3079_ = v___y_3171_;
v___y_3080_ = v___y_3172_;
v___y_3081_ = v___y_3174_;
v___y_3082_ = v___y_3173_;
v___y_3083_ = v___y_3175_;
v___y_3084_ = v___y_3176_;
v___y_3085_ = v___x_3192_;
goto v___jp_3062_;
}
}
v___jp_3193_:
{
lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
lean_inc_ref(v___y_3211_);
v___x_3218_ = l_Array_append___redArg(v___y_3211_, v___y_3217_);
lean_dec_ref(v___y_3217_);
lean_inc(v___y_3214_);
lean_inc(v___y_3208_);
v___x_3219_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3219_, 0, v___y_3208_);
lean_ctor_set(v___x_3219_, 1, v___y_3214_);
lean_ctor_set(v___x_3219_, 2, v___x_3218_);
v___x_3220_ = l_Lean_SourceInfo_fromRef(v___y_3197_, v___x_3010_);
lean_dec(v___y_3197_);
lean_inc_ref(v___y_3215_);
v___x_3221_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
lean_ctor_set(v___x_3221_, 1, v___y_3215_);
if (lean_obj_tag(v___y_3201_) == 1)
{
lean_object* v_val_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; 
v_val_3222_ = lean_ctor_get(v___y_3201_, 0);
lean_inc(v_val_3222_);
lean_dec_ref_known(v___y_3201_, 1);
v___x_3223_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__11));
v___x_3224_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__7));
lean_inc_n(v___y_3208_, 2);
v___x_3225_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3225_, 0, v___y_3208_);
lean_ctor_set(v___x_3225_, 1, v___x_3224_);
v___x_3226_ = l_Lean_Syntax_node2(v___y_3208_, v___x_3223_, v___x_3225_, v_val_3222_);
v___x_3227_ = l_Array_mkArray1___redArg(v___x_3226_);
v___y_3155_ = v___y_3194_;
v___y_3156_ = v___y_3195_;
v___y_3157_ = v___x_3219_;
v___y_3158_ = v___y_3196_;
v___y_3159_ = v___x_3221_;
v___y_3160_ = v___y_3198_;
v___y_3161_ = v___y_3199_;
v___y_3162_ = v___y_3200_;
v___y_3163_ = v___y_3202_;
v___y_3164_ = v___y_3203_;
v___y_3165_ = v___y_3204_;
v___y_3166_ = v___y_3205_;
v___y_3167_ = v___y_3206_;
v___y_3168_ = v___y_3207_;
v___y_3169_ = v___y_3208_;
v___y_3170_ = v___y_3210_;
v___y_3171_ = v___y_3209_;
v___y_3172_ = v___y_3211_;
v___y_3173_ = v___y_3213_;
v___y_3174_ = v___y_3212_;
v___y_3175_ = v___y_3214_;
v___y_3176_ = v___y_3216_;
v___y_3177_ = v___x_3227_;
goto v___jp_3154_;
}
else
{
lean_object* v___x_3228_; 
lean_dec(v___y_3201_);
v___x_3228_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_3155_ = v___y_3194_;
v___y_3156_ = v___y_3195_;
v___y_3157_ = v___x_3219_;
v___y_3158_ = v___y_3196_;
v___y_3159_ = v___x_3221_;
v___y_3160_ = v___y_3198_;
v___y_3161_ = v___y_3199_;
v___y_3162_ = v___y_3200_;
v___y_3163_ = v___y_3202_;
v___y_3164_ = v___y_3203_;
v___y_3165_ = v___y_3204_;
v___y_3166_ = v___y_3205_;
v___y_3167_ = v___y_3206_;
v___y_3168_ = v___y_3207_;
v___y_3169_ = v___y_3208_;
v___y_3170_ = v___y_3210_;
v___y_3171_ = v___y_3209_;
v___y_3172_ = v___y_3211_;
v___y_3173_ = v___y_3213_;
v___y_3174_ = v___y_3212_;
v___y_3175_ = v___y_3214_;
v___y_3176_ = v___y_3216_;
v___y_3177_ = v___x_3228_;
goto v___jp_3154_;
}
}
v___jp_3229_:
{
lean_object* v___x_3254_; lean_object* v___x_3255_; 
lean_inc_ref(v___y_3247_);
v___x_3254_ = l_Array_append___redArg(v___y_3247_, v___y_3253_);
lean_dec_ref(v___y_3253_);
lean_inc(v___y_3250_);
lean_inc(v___y_3244_);
v___x_3255_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3255_, 0, v___y_3244_);
lean_ctor_set(v___x_3255_, 1, v___y_3250_);
lean_ctor_set(v___x_3255_, 2, v___x_3254_);
if (lean_obj_tag(v___y_3243_) == 1)
{
lean_object* v_val_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
v_val_3256_ = lean_ctor_get(v___y_3243_, 0);
lean_inc(v_val_3256_);
lean_dec_ref_known(v___y_3243_, 1);
v___x_3257_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__0));
lean_inc_ref(v___y_3239_);
v___x_3258_ = l_Lean_Name_mkStr4(v___x_2967_, v___x_2968_, v___y_3239_, v___x_3257_);
v___x_3259_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__1));
lean_inc_n(v___y_3244_, 4);
v___x_3260_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3260_, 0, v___y_3244_);
lean_ctor_set(v___x_3260_, 1, v___x_3259_);
lean_inc_ref(v___y_3247_);
v___x_3261_ = l_Array_append___redArg(v___y_3247_, v_val_3256_);
lean_dec(v_val_3256_);
lean_inc(v___y_3250_);
v___x_3262_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3262_, 0, v___y_3244_);
lean_ctor_set(v___x_3262_, 1, v___y_3250_);
lean_ctor_set(v___x_3262_, 2, v___x_3261_);
v___x_3263_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__3));
v___x_3264_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3264_, 0, v___y_3244_);
lean_ctor_set(v___x_3264_, 1, v___x_3263_);
v___x_3265_ = l_Lean_Syntax_node3(v___y_3244_, v___x_3258_, v___x_3260_, v___x_3262_, v___x_3264_);
v___x_3266_ = l_Array_mkArray1___redArg(v___x_3265_);
v___y_3194_ = v___y_3230_;
v___y_3195_ = v___y_3231_;
v___y_3196_ = v___y_3232_;
v___y_3197_ = v___y_3233_;
v___y_3198_ = v___y_3234_;
v___y_3199_ = v___y_3235_;
v___y_3200_ = v___y_3236_;
v___y_3201_ = v___y_3237_;
v___y_3202_ = v___y_3238_;
v___y_3203_ = v___y_3239_;
v___y_3204_ = v___y_3240_;
v___y_3205_ = v___y_3241_;
v___y_3206_ = v___x_3255_;
v___y_3207_ = v___y_3242_;
v___y_3208_ = v___y_3244_;
v___y_3209_ = v___y_3246_;
v___y_3210_ = v___y_3245_;
v___y_3211_ = v___y_3247_;
v___y_3212_ = v___y_3249_;
v___y_3213_ = v___y_3248_;
v___y_3214_ = v___y_3250_;
v___y_3215_ = v___y_3251_;
v___y_3216_ = v___y_3252_;
v___y_3217_ = v___x_3266_;
goto v___jp_3193_;
}
else
{
lean_object* v___x_3267_; 
lean_dec(v___y_3243_);
v___x_3267_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_3194_ = v___y_3230_;
v___y_3195_ = v___y_3231_;
v___y_3196_ = v___y_3232_;
v___y_3197_ = v___y_3233_;
v___y_3198_ = v___y_3234_;
v___y_3199_ = v___y_3235_;
v___y_3200_ = v___y_3236_;
v___y_3201_ = v___y_3237_;
v___y_3202_ = v___y_3238_;
v___y_3203_ = v___y_3239_;
v___y_3204_ = v___y_3240_;
v___y_3205_ = v___y_3241_;
v___y_3206_ = v___x_3255_;
v___y_3207_ = v___y_3242_;
v___y_3208_ = v___y_3244_;
v___y_3209_ = v___y_3246_;
v___y_3210_ = v___y_3245_;
v___y_3211_ = v___y_3247_;
v___y_3212_ = v___y_3249_;
v___y_3213_ = v___y_3248_;
v___y_3214_ = v___y_3250_;
v___y_3215_ = v___y_3251_;
v___y_3216_ = v___y_3252_;
v___y_3217_ = v___x_3267_;
goto v___jp_3193_;
}
}
v___jp_3268_:
{
lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3288_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__12));
v___x_3289_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__13));
v___x_3290_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__9));
v___x_3291_ = lean_obj_once(&l_Lean_Elab_Command_elabElabRulesAux___closed__36, &l_Lean_Elab_Command_elabElabRulesAux___closed__36_once, _init_l_Lean_Elab_Command_elabElabRulesAux___closed__36);
if (lean_obj_tag(v___y_3278_) == 1)
{
lean_object* v_val_3292_; lean_object* v___x_3293_; 
v_val_3292_ = lean_ctor_get(v___y_3278_, 0);
lean_inc(v_val_3292_);
v___x_3293_ = l_Array_mkArray1___redArg(v_val_3292_);
v___y_3230_ = v___y_3269_;
v___y_3231_ = v___y_3270_;
v___y_3232_ = v___x_3289_;
v___y_3233_ = v___y_3271_;
v___y_3234_ = v___y_3272_;
v___y_3235_ = v___y_3273_;
v___y_3236_ = v___y_3274_;
v___y_3237_ = v___y_3275_;
v___y_3238_ = v___y_3276_;
v___y_3239_ = v___y_3277_;
v___y_3240_ = v___y_3278_;
v___y_3241_ = v___y_3279_;
v___y_3242_ = v___y_3280_;
v___y_3243_ = v___y_3282_;
v___y_3244_ = v___y_3281_;
v___y_3245_ = v___y_3284_;
v___y_3246_ = v___y_3283_;
v___y_3247_ = v___x_3291_;
v___y_3248_ = v___y_3286_;
v___y_3249_ = v___y_3285_;
v___y_3250_ = v___x_3290_;
v___y_3251_ = v___x_3288_;
v___y_3252_ = v___y_3287_;
v___y_3253_ = v___x_3293_;
goto v___jp_3229_;
}
else
{
lean_object* v___x_3294_; 
v___x_3294_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__37));
v___y_3230_ = v___y_3269_;
v___y_3231_ = v___y_3270_;
v___y_3232_ = v___x_3289_;
v___y_3233_ = v___y_3271_;
v___y_3234_ = v___y_3272_;
v___y_3235_ = v___y_3273_;
v___y_3236_ = v___y_3274_;
v___y_3237_ = v___y_3275_;
v___y_3238_ = v___y_3276_;
v___y_3239_ = v___y_3277_;
v___y_3240_ = v___y_3278_;
v___y_3241_ = v___y_3279_;
v___y_3242_ = v___y_3280_;
v___y_3243_ = v___y_3282_;
v___y_3244_ = v___y_3281_;
v___y_3245_ = v___y_3284_;
v___y_3246_ = v___y_3283_;
v___y_3247_ = v___x_3291_;
v___y_3248_ = v___y_3286_;
v___y_3249_ = v___y_3285_;
v___y_3250_ = v___x_3290_;
v___y_3251_ = v___x_3288_;
v___y_3252_ = v___y_3287_;
v___y_3253_ = v___x_3294_;
goto v___jp_3229_;
}
}
v___jp_3295_:
{
lean_object* v___x_3312_; lean_object* v_args_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; 
v___x_3312_ = l_Lean_Syntax_getArg(v___y_3306_, v___y_3297_);
lean_dec(v___y_3306_);
v_args_3313_ = l_Lean_Syntax_getArgs(v___y_3304_);
lean_dec(v___y_3304_);
v___x_3314_ = lean_alloc_closure((void*)(l_Lean_evalOptPrio___boxed), 3, 1);
lean_closure_set(v___x_3314_, 0, v___y_3308_);
v___x_3315_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(v___x_3314_, v___y_3310_, v___y_3311_);
if (lean_ptr_tag(v___x_3315_) == 0)
{
lean_object* v_a_3316_; size_t v_sz_3317_; size_t v___x_3318_; lean_object* v___x_3319_; 
v_a_3316_ = lean_ctor_get(v___x_3315_, 0);
lean_inc(v_a_3316_);
lean_dec_ref_known(v___x_3315_, 1);
v_sz_3317_ = lean_array_size(v_args_3313_);
v___x_3318_ = ((size_t)0ULL);
v___x_3319_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabElab_spec__1(v_sz_3317_, v___x_3318_, v_args_3313_, v___y_3310_, v___y_3311_);
if (lean_ptr_tag(v___x_3319_) == 0)
{
lean_object* v_a_3320_; lean_object* v___x_3321_; lean_object* v_fst_3322_; lean_object* v_snd_3323_; lean_object* v___x_3324_; 
v_a_3320_ = lean_ctor_get(v___x_3319_, 0);
lean_inc(v_a_3320_);
lean_dec_ref_known(v___x_3319_, 1);
v___x_3321_ = l_Array_unzip___redArg(v_a_3320_);
lean_dec(v_a_3320_);
v_fst_3322_ = lean_ctor_get(v___x_3321_, 0);
lean_inc(v_fst_3322_);
v_snd_3323_ = lean_ctor_get(v___x_3321_, 1);
lean_inc(v_snd_3323_);
lean_dec_ref(v___x_3321_);
v___x_3324_ = l_Lean_Elab_Command_getRef___redArg(v___y_3310_);
if (lean_ptr_tag(v___x_3324_) == 0)
{
lean_object* v_a_3325_; uint8_t v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; 
v_a_3325_ = lean_ctor_get(v___x_3324_, 0);
lean_inc(v_a_3325_);
lean_dec_ref_known(v___x_3324_, 1);
v___x_3326_ = 0;
v___x_3327_ = l_Lean_SourceInfo_fromRef(v_a_3325_, v___x_3326_);
lean_dec(v_a_3325_);
v___x_3328_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_3310_);
if (lean_ptr_tag(v___x_3328_) == 0)
{
lean_object* v_quotContext_x3f_3329_; 
lean_dec_ref_known(v___x_3328_, 1);
v_quotContext_x3f_3329_ = lean_ctor_get(v___y_3310_, 5);
if (!lean_is_scalar(v_quotContext_x3f_3329_))
{
v___y_3269_ = v___x_3326_;
v___y_3270_ = v___y_3296_;
v___y_3271_ = v___y_3298_;
v___y_3272_ = v___y_3299_;
v___y_3273_ = v_a_3316_;
v___y_3274_ = v_fst_3322_;
v___y_3275_ = v___y_3300_;
v___y_3276_ = v___y_3301_;
v___y_3277_ = v___y_3302_;
v___y_3278_ = v___y_3303_;
v___y_3279_ = v_expectedType_x3f_3309_;
v___y_3280_ = v___y_3311_;
v___y_3281_ = v___x_3327_;
v___y_3282_ = v___y_3305_;
v___y_3283_ = v___x_3312_;
v___y_3284_ = v___y_3307_;
v___y_3285_ = v_snd_3323_;
v___y_3286_ = v___y_3310_;
v___y_3287_ = v___x_3318_;
goto v___jp_3268_;
}
else
{
lean_object* v___x_3330_; 
v___x_3330_ = l_Lean_getMainModule___at___00Lean_Elab_Command_elabElabRulesAux_spec__1___redArg(v___y_3311_);
lean_dec_ref(v___x_3330_);
v___y_3269_ = v___x_3326_;
v___y_3270_ = v___y_3296_;
v___y_3271_ = v___y_3298_;
v___y_3272_ = v___y_3299_;
v___y_3273_ = v_a_3316_;
v___y_3274_ = v_fst_3322_;
v___y_3275_ = v___y_3300_;
v___y_3276_ = v___y_3301_;
v___y_3277_ = v___y_3302_;
v___y_3278_ = v___y_3303_;
v___y_3279_ = v_expectedType_x3f_3309_;
v___y_3280_ = v___y_3311_;
v___y_3281_ = v___x_3327_;
v___y_3282_ = v___y_3305_;
v___y_3283_ = v___x_3312_;
v___y_3284_ = v___y_3307_;
v___y_3285_ = v_snd_3323_;
v___y_3286_ = v___y_3310_;
v___y_3287_ = v___x_3318_;
goto v___jp_3268_;
}
}
else
{
lean_object* v_a_3331_; lean_object* v___x_3333_; uint8_t v_isShared_3334_; uint8_t v_isSharedCheck_3338_; 
lean_dec(v___x_3327_);
lean_dec(v_snd_3323_);
lean_dec(v_fst_3322_);
lean_dec(v_a_3316_);
lean_dec(v___x_3312_);
lean_dec(v_expectedType_x3f_3309_);
lean_dec(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec(v___y_3303_);
lean_dec(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
v_a_3331_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3338_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3338_ == 0)
{
v___x_3333_ = v___x_3328_;
v_isShared_3334_ = v_isSharedCheck_3338_;
goto v_resetjp_3332_;
}
else
{
lean_inc(v_a_3331_);
lean_dec(v___x_3328_);
v___x_3333_ = lean_box(0);
v_isShared_3334_ = v_isSharedCheck_3338_;
goto v_resetjp_3332_;
}
v_resetjp_3332_:
{
lean_object* v___x_3336_; 
if (v_isShared_3334_ == 0)
{
v___x_3336_ = v___x_3333_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v_a_3331_);
v___x_3336_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
return v___x_3336_;
}
}
}
}
else
{
lean_object* v_a_3339_; lean_object* v___x_3341_; uint8_t v_isShared_3342_; uint8_t v_isSharedCheck_3346_; 
lean_dec(v_snd_3323_);
lean_dec(v_fst_3322_);
lean_dec(v_a_3316_);
lean_dec(v___x_3312_);
lean_dec(v_expectedType_x3f_3309_);
lean_dec(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec(v___y_3303_);
lean_dec(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
v_a_3339_ = lean_ctor_get(v___x_3324_, 0);
v_isSharedCheck_3346_ = !lean_is_exclusive(v___x_3324_);
if (v_isSharedCheck_3346_ == 0)
{
v___x_3341_ = v___x_3324_;
v_isShared_3342_ = v_isSharedCheck_3346_;
goto v_resetjp_3340_;
}
else
{
lean_inc(v_a_3339_);
lean_dec(v___x_3324_);
v___x_3341_ = lean_box(0);
v_isShared_3342_ = v_isSharedCheck_3346_;
goto v_resetjp_3340_;
}
v_resetjp_3340_:
{
lean_object* v___x_3344_; 
if (v_isShared_3342_ == 0)
{
v___x_3344_ = v___x_3341_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3345_; 
v_reuseFailAlloc_3345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3345_, 0, v_a_3339_);
v___x_3344_ = v_reuseFailAlloc_3345_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
return v___x_3344_;
}
}
}
}
else
{
lean_object* v_a_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3354_; 
lean_dec(v_a_3316_);
lean_dec(v___x_3312_);
lean_dec(v_expectedType_x3f_3309_);
lean_dec(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec(v___y_3303_);
lean_dec(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
v_a_3347_ = lean_ctor_get(v___x_3319_, 0);
v_isSharedCheck_3354_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3354_ == 0)
{
v___x_3349_ = v___x_3319_;
v_isShared_3350_ = v_isSharedCheck_3354_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_a_3347_);
lean_dec(v___x_3319_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3354_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
lean_object* v___x_3352_; 
if (v_isShared_3350_ == 0)
{
v___x_3352_ = v___x_3349_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v_a_3347_);
v___x_3352_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
return v___x_3352_;
}
}
}
}
else
{
lean_object* v_a_3355_; lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3362_; 
lean_dec_ref(v_args_3313_);
lean_dec(v___x_3312_);
lean_dec(v_expectedType_x3f_3309_);
lean_dec(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec(v___y_3303_);
lean_dec(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
v_a_3355_ = lean_ctor_get(v___x_3315_, 0);
v_isSharedCheck_3362_ = !lean_is_exclusive(v___x_3315_);
if (v_isSharedCheck_3362_ == 0)
{
v___x_3357_ = v___x_3315_;
v_isShared_3358_ = v_isSharedCheck_3362_;
goto v_resetjp_3356_;
}
else
{
lean_inc(v_a_3355_);
lean_dec(v___x_3315_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3362_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v___x_3360_; 
if (v_isShared_3358_ == 0)
{
v___x_3360_ = v___x_3357_;
goto v_reusejp_3359_;
}
else
{
lean_object* v_reuseFailAlloc_3361_; 
v_reuseFailAlloc_3361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3361_, 0, v_a_3355_);
v___x_3360_ = v_reuseFailAlloc_3361_;
goto v_reusejp_3359_;
}
v_reusejp_3359_:
{
return v___x_3360_;
}
}
}
}
v___jp_3363_:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; uint8_t v___x_3381_; 
v___x_3378_ = lean_unsigned_to_nat(8u);
v___x_3379_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3378_);
v___x_3380_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__15));
lean_inc(v___x_3379_);
v___x_3381_ = l_Lean_Syntax_isOfKind(v___x_3379_, v___x_3380_);
if (v___x_3381_ == 0)
{
lean_object* v___x_3382_; 
lean_dec(v___x_3379_);
lean_dec(v_prio_x3f_3375_);
lean_dec(v___y_3374_);
lean_dec(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3364_);
lean_dec(v_x_2963_);
v___x_3382_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3382_;
}
else
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; uint8_t v___x_3387_; 
v___x_3383_ = lean_unsigned_to_nat(7u);
v___x_3384_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3383_);
lean_dec(v_x_2963_);
v___x_3385_ = l_Lean_Syntax_getArg(v___x_3379_, v___y_3365_);
v___x_3386_ = l_Lean_Syntax_getArg(v___x_3379_, v___y_3370_);
v___x_3387_ = l_Lean_Syntax_isNone(v___x_3386_);
if (v___x_3387_ == 0)
{
uint8_t v___x_3388_; 
lean_inc(v___x_3386_);
v___x_3388_ = l_Lean_Syntax_matchesNull(v___x_3386_, v___y_3370_);
if (v___x_3388_ == 0)
{
lean_object* v___x_3389_; 
lean_dec(v___x_3386_);
lean_dec(v___x_3385_);
lean_dec(v___x_3384_);
lean_dec(v___x_3379_);
lean_dec(v_prio_x3f_3375_);
lean_dec(v___y_3374_);
lean_dec(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3364_);
v___x_3389_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3389_;
}
else
{
lean_object* v_expectedType_x3f_3390_; lean_object* v___x_3391_; 
v_expectedType_x3f_3390_ = l_Lean_Syntax_getArg(v___x_3386_, v___y_3365_);
lean_dec(v___x_3386_);
v___x_3391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3391_, 0, v_expectedType_x3f_3390_);
v___y_3296_ = v___y_3364_;
v___y_3297_ = v___y_3368_;
v___y_3298_ = v___y_3367_;
v___y_3299_ = v___y_3369_;
v___y_3300_ = v___y_3372_;
v___y_3301_ = v___x_3385_;
v___y_3302_ = v___y_3373_;
v___y_3303_ = v___y_3374_;
v___y_3304_ = v___x_3384_;
v___y_3305_ = v___y_3366_;
v___y_3306_ = v___x_3379_;
v___y_3307_ = v___y_3371_;
v___y_3308_ = v_prio_x3f_3375_;
v_expectedType_x3f_3309_ = v___x_3391_;
v___y_3310_ = v___y_3376_;
v___y_3311_ = v___y_3377_;
goto v___jp_3295_;
}
}
else
{
lean_object* v___x_3392_; 
lean_dec(v___x_3386_);
v___x_3392_ = lean_box(0);
v___y_3296_ = v___y_3364_;
v___y_3297_ = v___y_3368_;
v___y_3298_ = v___y_3367_;
v___y_3299_ = v___y_3369_;
v___y_3300_ = v___y_3372_;
v___y_3301_ = v___x_3385_;
v___y_3302_ = v___y_3373_;
v___y_3303_ = v___y_3374_;
v___y_3304_ = v___x_3384_;
v___y_3305_ = v___y_3366_;
v___y_3306_ = v___x_3379_;
v___y_3307_ = v___y_3371_;
v___y_3308_ = v_prio_x3f_3375_;
v_expectedType_x3f_3309_ = v___x_3392_;
v___y_3310_ = v___y_3376_;
v___y_3311_ = v___y_3377_;
goto v___jp_3295_;
}
}
}
v___jp_3393_:
{
lean_object* v___x_3408_; lean_object* v___x_3409_; uint8_t v___x_3410_; 
v___x_3408_ = lean_unsigned_to_nat(6u);
v___x_3409_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3408_);
v___x_3410_ = l_Lean_Syntax_isNone(v___x_3409_);
if (v___x_3410_ == 0)
{
uint8_t v___x_3411_; 
lean_inc(v___x_3409_);
v___x_3411_ = l_Lean_Syntax_matchesNull(v___x_3409_, v___y_3394_);
if (v___x_3411_ == 0)
{
lean_object* v___x_3412_; 
lean_dec(v___x_3409_);
lean_dec(v_name_x3f_3405_);
lean_dec(v___y_3404_);
lean_dec(v___y_3402_);
lean_dec(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec(v___y_3395_);
lean_dec(v_x_2963_);
v___x_3412_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3412_;
}
else
{
lean_object* v___x_3413_; lean_object* v___x_3414_; uint8_t v___x_3415_; 
v___x_3413_ = l_Lean_Syntax_getArg(v___x_3409_, v___x_3012_);
lean_dec(v___x_3409_);
v___x_3414_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__5));
lean_inc(v___x_3413_);
v___x_3415_ = l_Lean_Syntax_isOfKind(v___x_3413_, v___x_3414_);
if (v___x_3415_ == 0)
{
lean_object* v___x_3416_; 
lean_dec(v___x_3413_);
lean_dec(v_name_x3f_3405_);
lean_dec(v___y_3404_);
lean_dec(v___y_3402_);
lean_dec(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec(v___y_3395_);
lean_dec(v_x_2963_);
v___x_3416_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3416_;
}
else
{
lean_object* v_prio_x3f_3417_; lean_object* v___x_3418_; 
v_prio_x3f_3417_ = l_Lean_Syntax_getArg(v___x_3413_, v___y_3396_);
lean_dec(v___x_3413_);
v___x_3418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3418_, 0, v_prio_x3f_3417_);
v___y_3364_ = v___y_3395_;
v___y_3365_ = v___y_3394_;
v___y_3366_ = v___y_3399_;
v___y_3367_ = v___y_3398_;
v___y_3368_ = v___y_3397_;
v___y_3369_ = v___y_3400_;
v___y_3370_ = v___y_3401_;
v___y_3371_ = v_name_x3f_3405_;
v___y_3372_ = v___y_3402_;
v___y_3373_ = v___y_3403_;
v___y_3374_ = v___y_3404_;
v_prio_x3f_3375_ = v___x_3418_;
v___y_3376_ = v___y_3406_;
v___y_3377_ = v___y_3407_;
goto v___jp_3363_;
}
}
}
else
{
lean_object* v___x_3419_; 
lean_dec(v___x_3409_);
v___x_3419_ = lean_box(0);
v___y_3364_ = v___y_3395_;
v___y_3365_ = v___y_3394_;
v___y_3366_ = v___y_3399_;
v___y_3367_ = v___y_3398_;
v___y_3368_ = v___y_3397_;
v___y_3369_ = v___y_3400_;
v___y_3370_ = v___y_3401_;
v___y_3371_ = v_name_x3f_3405_;
v___y_3372_ = v___y_3402_;
v___y_3373_ = v___y_3403_;
v___y_3374_ = v___y_3404_;
v_prio_x3f_3375_ = v___x_3419_;
v___y_3376_ = v___y_3406_;
v___y_3377_ = v___y_3407_;
goto v___jp_3363_;
}
}
v___jp_3420_:
{
lean_object* v___x_3434_; lean_object* v___x_3435_; uint8_t v___x_3436_; 
v___x_3434_ = lean_unsigned_to_nat(5u);
v___x_3435_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3434_);
v___x_3436_ = l_Lean_Syntax_isNone(v___x_3435_);
if (v___x_3436_ == 0)
{
uint8_t v___x_3437_; 
lean_inc(v___x_3435_);
v___x_3437_ = l_Lean_Syntax_matchesNull(v___x_3435_, v___y_3422_);
if (v___x_3437_ == 0)
{
lean_object* v___x_3438_; 
lean_dec(v___x_3435_);
lean_dec(v_prec_x3f_3431_);
lean_dec(v___y_3430_);
lean_dec(v___y_3425_);
lean_dec(v___y_3424_);
lean_dec(v___y_3421_);
lean_dec(v_x_2963_);
v___x_3438_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3438_;
}
else
{
lean_object* v___x_3439_; lean_object* v___x_3440_; uint8_t v___x_3441_; 
v___x_3439_ = l_Lean_Syntax_getArg(v___x_3435_, v___x_3012_);
lean_dec(v___x_3435_);
v___x_3440_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__8));
lean_inc(v___x_3439_);
v___x_3441_ = l_Lean_Syntax_isOfKind(v___x_3439_, v___x_3440_);
if (v___x_3441_ == 0)
{
lean_object* v___x_3442_; 
lean_dec(v___x_3439_);
lean_dec(v_prec_x3f_3431_);
lean_dec(v___y_3430_);
lean_dec(v___y_3425_);
lean_dec(v___y_3424_);
lean_dec(v___y_3421_);
lean_dec(v_x_2963_);
v___x_3442_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3442_;
}
else
{
lean_object* v_name_x3f_3443_; lean_object* v___x_3444_; 
v_name_x3f_3443_ = l_Lean_Syntax_getArg(v___x_3439_, v___y_3423_);
lean_dec(v___x_3439_);
v___x_3444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3444_, 0, v_name_x3f_3443_);
v___y_3394_ = v___y_3422_;
v___y_3395_ = v___y_3421_;
v___y_3396_ = v___y_3423_;
v___y_3397_ = v___y_3426_;
v___y_3398_ = v___y_3425_;
v___y_3399_ = v___y_3424_;
v___y_3400_ = v___y_3427_;
v___y_3401_ = v___y_3428_;
v___y_3402_ = v_prec_x3f_3431_;
v___y_3403_ = v___y_3429_;
v___y_3404_ = v___y_3430_;
v_name_x3f_3405_ = v___x_3444_;
v___y_3406_ = v___y_3432_;
v___y_3407_ = v___y_3433_;
goto v___jp_3393_;
}
}
}
else
{
lean_object* v___x_3445_; 
lean_dec(v___x_3435_);
v___x_3445_ = lean_box(0);
v___y_3394_ = v___y_3422_;
v___y_3395_ = v___y_3421_;
v___y_3396_ = v___y_3423_;
v___y_3397_ = v___y_3426_;
v___y_3398_ = v___y_3425_;
v___y_3399_ = v___y_3424_;
v___y_3400_ = v___y_3427_;
v___y_3401_ = v___y_3428_;
v___y_3402_ = v_prec_x3f_3431_;
v___y_3403_ = v___y_3429_;
v___y_3404_ = v___y_3430_;
v_name_x3f_3405_ = v___x_3445_;
v___y_3406_ = v___y_3432_;
v___y_3407_ = v___y_3433_;
goto v___jp_3393_;
}
}
v___jp_3446_:
{
lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; uint8_t v___x_3456_; 
v___x_3452_ = lean_unsigned_to_nat(2u);
v___x_3453_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3452_);
v___x_3454_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___lam__0___closed__2));
v___x_3455_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__3));
lean_inc(v___x_3453_);
v___x_3456_ = l_Lean_Syntax_isOfKind(v___x_3453_, v___x_3455_);
if (v___x_3456_ == 0)
{
lean_object* v___x_3457_; 
lean_dec(v___x_3453_);
lean_dec(v_attrs_x3f_3449_);
lean_dec(v___y_3448_);
lean_dec(v_x_2963_);
v___x_3457_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3457_;
}
else
{
lean_object* v___x_3458_; lean_object* v_tk_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; uint8_t v___x_3462_; 
v___x_3458_ = lean_unsigned_to_nat(3u);
v_tk_3459_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3458_);
v___x_3460_ = lean_unsigned_to_nat(4u);
v___x_3461_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3460_);
v___x_3462_ = l_Lean_Syntax_isNone(v___x_3461_);
if (v___x_3462_ == 0)
{
uint8_t v___x_3463_; 
lean_inc(v___x_3461_);
v___x_3463_ = l_Lean_Syntax_matchesNull(v___x_3461_, v___y_3447_);
if (v___x_3463_ == 0)
{
lean_object* v___x_3464_; 
lean_dec(v___x_3461_);
lean_dec(v_tk_3459_);
lean_dec(v___x_3453_);
lean_dec(v_attrs_x3f_3449_);
lean_dec(v___y_3448_);
lean_dec(v_x_2963_);
v___x_3464_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3464_;
}
else
{
lean_object* v___x_3465_; lean_object* v___x_3466_; uint8_t v___x_3467_; 
v___x_3465_ = l_Lean_Syntax_getArg(v___x_3461_, v___x_3012_);
lean_dec(v___x_3461_);
v___x_3466_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__11));
lean_inc(v___x_3465_);
v___x_3467_ = l_Lean_Syntax_isOfKind(v___x_3465_, v___x_3466_);
if (v___x_3467_ == 0)
{
lean_object* v___x_3468_; 
lean_dec(v___x_3465_);
lean_dec(v_tk_3459_);
lean_dec(v___x_3453_);
lean_dec(v_attrs_x3f_3449_);
lean_dec(v___y_3448_);
lean_dec(v_x_2963_);
v___x_3468_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3468_;
}
else
{
lean_object* v_prec_x3f_3469_; lean_object* v___x_3470_; 
v_prec_x3f_3469_ = l_Lean_Syntax_getArg(v___x_3465_, v___y_3447_);
lean_dec(v___x_3465_);
v___x_3470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3470_, 0, v_prec_x3f_3469_);
v___y_3421_ = v___x_3453_;
v___y_3422_ = v___y_3447_;
v___y_3423_ = v___x_3458_;
v___y_3424_ = v_attrs_x3f_3449_;
v___y_3425_ = v_tk_3459_;
v___y_3426_ = v___x_3460_;
v___y_3427_ = v___x_3455_;
v___y_3428_ = v___x_3452_;
v___y_3429_ = v___x_3454_;
v___y_3430_ = v___y_3448_;
v_prec_x3f_3431_ = v___x_3470_;
v___y_3432_ = v___y_3450_;
v___y_3433_ = v___y_3451_;
goto v___jp_3420_;
}
}
}
else
{
lean_object* v___x_3471_; 
lean_dec(v___x_3461_);
v___x_3471_ = lean_box(0);
v___y_3421_ = v___x_3453_;
v___y_3422_ = v___y_3447_;
v___y_3423_ = v___x_3458_;
v___y_3424_ = v_attrs_x3f_3449_;
v___y_3425_ = v_tk_3459_;
v___y_3426_ = v___x_3460_;
v___y_3427_ = v___x_3455_;
v___y_3428_ = v___x_3452_;
v___y_3429_ = v___x_3454_;
v___y_3430_ = v___y_3448_;
v_prec_x3f_3431_ = v___x_3471_;
v___y_3432_ = v___y_3450_;
v___y_3433_ = v___y_3451_;
goto v___jp_3420_;
}
}
}
v___jp_3472_:
{
lean_object* v___x_3476_; lean_object* v___x_3477_; uint8_t v___x_3478_; 
v___x_3476_ = lean_unsigned_to_nat(1u);
v___x_3477_ = l_Lean_Syntax_getArg(v_x_2963_, v___x_3476_);
v___x_3478_ = l_Lean_Syntax_isNone(v___x_3477_);
if (v___x_3478_ == 0)
{
uint8_t v___x_3479_; 
lean_inc(v___x_3477_);
v___x_3479_ = l_Lean_Syntax_matchesNull(v___x_3477_, v___x_3476_);
if (v___x_3479_ == 0)
{
lean_object* v___x_3480_; 
lean_dec(v___x_3477_);
lean_dec(v_doc_x3f_3473_);
lean_dec(v_x_2963_);
v___x_3480_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3480_;
}
else
{
lean_object* v___x_3481_; lean_object* v___x_3482_; uint8_t v___x_3483_; 
v___x_3481_ = l_Lean_Syntax_getArg(v___x_3477_, v___x_3012_);
lean_dec(v___x_3477_);
v___x_3482_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRules___lam__2___closed__4));
lean_inc(v___x_3481_);
v___x_3483_ = l_Lean_Syntax_isOfKind(v___x_3481_, v___x_3482_);
if (v___x_3483_ == 0)
{
lean_object* v___x_3484_; 
lean_dec(v___x_3481_);
lean_dec(v_doc_x3f_3473_);
lean_dec(v_x_2963_);
v___x_3484_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabElabRules_spec__0___redArg();
return v___x_3484_;
}
else
{
lean_object* v___x_3485_; lean_object* v_attrs_x3f_3486_; lean_object* v___x_3487_; 
v___x_3485_ = l_Lean_Syntax_getArg(v___x_3481_, v___x_3476_);
lean_dec(v___x_3481_);
v_attrs_x3f_3486_ = l_Lean_Syntax_getArgs(v___x_3485_);
lean_dec(v___x_3485_);
v___x_3487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3487_, 0, v_attrs_x3f_3486_);
v___y_3447_ = v___x_3476_;
v___y_3448_ = v_doc_x3f_3473_;
v_attrs_x3f_3449_ = v___x_3487_;
v___y_3450_ = v___y_3474_;
v___y_3451_ = v___y_3475_;
goto v___jp_3446_;
}
}
}
else
{
lean_object* v___x_3488_; 
lean_dec(v___x_3477_);
v___x_3488_ = lean_box(0);
v___y_3447_ = v___x_3476_;
v___y_3448_ = v_doc_x3f_3473_;
v_attrs_x3f_3449_ = v___x_3488_;
v___y_3450_ = v___y_3474_;
v___y_3451_ = v___y_3475_;
goto v___jp_3446_;
}
}
}
v___jp_2969_:
{
lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
lean_inc_ref(v___y_2980_);
v___x_2986_ = l_Array_append___redArg(v___y_2980_, v___y_2985_);
lean_dec_ref(v___y_2985_);
lean_inc_n(v___y_2983_, 4);
lean_inc_n(v___y_2977_, 11);
v___x_2987_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2987_, 0, v___y_2977_);
lean_ctor_set(v___x_2987_, 1, v___y_2983_);
lean_ctor_set(v___x_2987_, 2, v___x_2986_);
v___x_2988_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__22));
lean_inc_ref_n(v___y_2971_, 3);
v___x_2989_ = l_Lean_Name_mkStr4(v___x_2967_, v___x_2968_, v___y_2971_, v___x_2988_);
v___x_2990_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__23));
v___x_2991_ = l_Lean_Name_mkStr4(v___x_2967_, v___x_2968_, v___y_2971_, v___x_2990_);
v___x_2992_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__24));
v___x_2993_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2993_, 0, v___y_2977_);
lean_ctor_set(v___x_2993_, 1, v___x_2992_);
v___x_2994_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__0));
v___x_2995_ = l_Lean_Name_mkStr4(v___x_2967_, v___x_2968_, v___y_2971_, v___x_2994_);
v___x_2996_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__1));
v___x_2997_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2997_, 0, v___y_2977_);
lean_ctor_set(v___x_2997_, 1, v___x_2996_);
lean_inc_ref(v___y_2976_);
v___x_2998_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2998_, 0, v___y_2977_);
lean_ctor_set(v___x_2998_, 1, v___y_2976_);
v___x_2999_ = l_Lean_Syntax_node3(v___y_2977_, v___x_2995_, v___x_2997_, v___y_2975_, v___x_2998_);
v___x_3000_ = l_Lean_Syntax_node1(v___y_2977_, v___y_2983_, v___x_2999_);
v___x_3001_ = l_Lean_Syntax_node1(v___y_2977_, v___y_2983_, v___x_3000_);
v___x_3002_ = ((lean_object*)(l_Lean_Elab_Command_elabElabRulesAux___closed__18));
v___x_3003_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3003_, 0, v___y_2977_);
lean_ctor_set(v___x_3003_, 1, v___x_3002_);
v___x_3004_ = l_Lean_Syntax_node4(v___y_2977_, v___x_2991_, v___x_2993_, v___x_3001_, v___x_3003_, v___y_2978_);
v___x_3005_ = l_Lean_Syntax_node1(v___y_2977_, v___y_2983_, v___x_3004_);
v___x_3006_ = l_Lean_Syntax_node1(v___y_2977_, v___x_2989_, v___x_3005_);
lean_inc(v___y_2972_);
lean_inc(v___y_2973_);
v___x_3007_ = l_Lean_Syntax_node8(v___y_2977_, v___y_2973_, v___y_2970_, v___y_2972_, v___y_2979_, v___y_2984_, v___y_2972_, v___y_2981_, v___x_2987_, v___x_3006_);
v___x_3008_ = l_Lean_Elab_Command_elabCommand(v___x_3007_, v___y_2982_, v___y_2974_);
return v___x_3008_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabElab___boxed(lean_object* v_x_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_){
_start:
{
lean_object* v_res_3504_; 
v_res_3504_ = l_Lean_Elab_Command_elabElab(v_x_3500_, v_a_3501_, v_a_3502_);
lean_dec(v_a_3502_);
lean_dec_ref(v_a_3501_);
return v_res_3504_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1(lean_object* v_00_u03b1_3505_, lean_object* v_x_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_){
_start:
{
lean_object* v___x_3509_; 
v___x_3509_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___redArg(v_x_3506_, v___y_3508_);
return v___x_3509_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3510_, lean_object* v_x_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_){
_start:
{
lean_object* v_res_3514_; 
v_res_3514_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__1(v_00_u03b1_3510_, v_x_3511_, v___y_3512_, v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec_ref(v_x_3511_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5(lean_object* v_00_u03b1_3515_, lean_object* v_ref_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_){
_start:
{
lean_object* v___x_3520_; 
v___x_3520_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___redArg(v_ref_3516_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5___boxed(lean_object* v_00_u03b1_3521_, lean_object* v_ref_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_){
_start:
{
lean_object* v_res_3526_; 
v_res_3526_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__5(v_00_u03b1_3521_, v_ref_3522_, v___y_3523_, v___y_3524_);
lean_dec(v___y_3524_);
lean_dec_ref(v___y_3523_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0(lean_object* v_00_u03b1_3527_, lean_object* v_x_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_){
_start:
{
lean_object* v___x_3532_; 
v___x_3532_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___redArg(v_x_3528_, v___y_3529_, v___y_3530_);
return v___x_3532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0___boxed(lean_object* v_00_u03b1_3533_, lean_object* v_x_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
lean_object* v_res_3538_; 
v_res_3538_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0(v_00_u03b1_3533_, v_x_3534_, v___y_3535_, v___y_3536_);
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
return v_res_3538_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3(lean_object* v_as_3539_, lean_object* v_as_x27_3540_, lean_object* v_b_3541_, lean_object* v_a_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
lean_object* v___x_3546_; 
v___x_3546_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___redArg(v_as_x27_3540_, v_b_3541_, v___y_3543_, v___y_3544_);
return v___x_3546_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3___boxed(lean_object* v_as_3547_, lean_object* v_as_x27_3548_, lean_object* v_b_3549_, lean_object* v_a_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__3(v_as_3547_, v_as_x27_3548_, v_b_3549_, v_a_3550_, v___y_3551_, v___y_3552_);
lean_dec(v___y_3552_);
lean_dec_ref(v___y_3551_);
lean_dec(v_as_x27_3548_);
lean_dec(v_as_3547_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_3555_, lean_object* v_m_3556_, lean_object* v_a_3557_){
_start:
{
lean_object* v___x_3558_; 
v___x_3558_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___redArg(v_m_3556_, v_a_3557_);
return v___x_3558_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_3559_, lean_object* v_m_3560_, lean_object* v_a_3561_){
_start:
{
lean_object* v_res_3562_; 
v_res_3562_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5(v_00_u03b2_3559_, v_m_3560_, v_a_3561_);
lean_dec(v_a_3561_);
lean_dec_ref(v_m_3560_);
return v_res_3562_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7(lean_object* v_00_u03b2_3563_, lean_object* v_x_3564_, lean_object* v_x_3565_){
_start:
{
uint8_t v___x_3566_; 
v___x_3566_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___redArg(v_x_3564_, v_x_3565_);
return v___x_3566_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7___boxed(lean_object* v_00_u03b2_3567_, lean_object* v_x_3568_, lean_object* v_x_3569_){
_start:
{
uint8_t v_res_3570_; lean_object* v_r_3571_; 
v_res_3570_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7(v_00_u03b2_3567_, v_x_3568_, v_x_3569_);
lean_dec_ref(v_x_3569_);
lean_dec_ref(v_x_3568_);
v_r_3571_ = lean_box(v_res_3570_);
return v_r_3571_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10(lean_object* v_00_u03b2_3572_, lean_object* v_a_3573_, lean_object* v_x_3574_){
_start:
{
lean_object* v___x_3575_; 
v___x_3575_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___redArg(v_a_3573_, v_x_3574_);
return v___x_3575_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10___boxed(lean_object* v_00_u03b2_3576_, lean_object* v_a_3577_, lean_object* v_x_3578_){
_start:
{
lean_object* v_res_3579_; 
v_res_3579_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__5_spec__10(v_00_u03b2_3576_, v_a_3577_, v_x_3578_);
lean_dec(v_x_3578_);
lean_dec(v_a_3577_);
return v_res_3579_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10(lean_object* v_00_u03b2_3580_, lean_object* v_x_3581_, size_t v_x_3582_, lean_object* v_x_3583_){
_start:
{
uint8_t v___x_3584_; 
v___x_3584_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___redArg(v_x_3581_, v_x_3582_, v_x_3583_);
return v___x_3584_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b2_3585_, lean_object* v_x_3586_, lean_object* v_x_3587_, lean_object* v_x_3588_){
_start:
{
size_t v_x_17974__boxed_3589_; uint8_t v_res_3590_; lean_object* v_r_3591_; 
v_x_17974__boxed_3589_ = lean_unbox_usize(v_x_3587_);
lean_dec(v_x_3587_);
v_res_3590_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10(v_00_u03b2_3585_, v_x_3586_, v_x_17974__boxed_3589_, v_x_3588_);
lean_dec_ref(v_x_3588_);
lean_dec_ref(v_x_3586_);
v_r_3591_ = lean_box(v_res_3590_);
return v_r_3591_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13(lean_object* v_00_u03b2_3592_, lean_object* v_keys_3593_, lean_object* v_vals_3594_, lean_object* v_heq_3595_, lean_object* v_k_3596_, uint8_t v_miss_3597_, size_t v_i_3598_){
_start:
{
uint8_t v___x_3599_; 
v___x_3599_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___redArg(v_keys_3593_, v_k_3596_, v_miss_3597_, v_i_3598_);
return v___x_3599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13___boxed(lean_object* v_00_u03b2_3600_, lean_object* v_keys_3601_, lean_object* v_vals_3602_, lean_object* v_heq_3603_, lean_object* v_k_3604_, lean_object* v_miss_3605_, lean_object* v_i_3606_){
_start:
{
uint8_t v_miss_boxed_3607_; size_t v_i_boxed_3608_; uint8_t v_res_3609_; lean_object* v_r_3610_; 
v_miss_boxed_3607_ = lean_unbox(v_miss_3605_);
v_i_boxed_3608_ = lean_unbox_usize(v_i_3606_);
lean_dec(v_i_3606_);
v_res_3609_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Command_elabElab_spec__0_spec__2_spec__3_spec__7_spec__10_spec__13(v_00_u03b2_3600_, v_keys_3601_, v_vals_3602_, v_heq_3603_, v_k_3604_, v_miss_boxed_3607_, v_i_boxed_3608_);
lean_dec_ref(v_k_3604_);
lean_dec_ref(v_vals_3602_);
lean_dec_ref(v_keys_3601_);
v_r_3610_ = lean_box(v_res_3609_);
return v_r_3610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1(){
_start:
{
lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3618_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_3619_ = ((lean_object*)(l_Lean_Elab_Command_elabElab___closed__3));
v___x_3620_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1));
v___x_3621_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabElab___boxed), 4, 0);
v___x_3622_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3618_, v___x_3619_, v___x_3620_, v___x_3621_);
return v___x_3622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___boxed(lean_object* v_a_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1();
return v_res_3624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3(){
_start:
{
lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3651_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1___closed__1));
v___x_3652_ = ((lean_object*)(l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___closed__6));
v___x_3653_ = l_Lean_addBuiltinDeclarationRanges(v___x_3651_, v___x_3652_);
return v___x_3653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3___boxed(lean_object* v_a_3654_){
_start:
{
lean_object* v_res_3655_; 
v_res_3655_ = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3();
return v_res_3655_;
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
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElabRules___regBuiltin_Lean_Elab_Command_elabElabRules_declRange__3();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ElabRules_0__Lean_Elab_Command_elabElab___regBuiltin_Lean_Elab_Command_elabElab_declRange__3();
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
