// Lean compiler output
// Module: Lean.Widget.Commands
// Imports: public meta import Lean.Widget.UserWidget public import Init.Notation import Lean.Attributes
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Lean_Elab_toAttributeKind___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object*, lean_object*);
lean_object* l_Lean_quoteNameMk(lean_object*);
lean_object* lean_string_intercalate(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_mkNameLit(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Widget_savePanelWidgetInfo(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "widgetInstanceSpec"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__0 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__0_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__1 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Widget"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__2 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__3_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__3_value_aux_1),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 43, 105, 195, 200, 35, 64, 193)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__3 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__3_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__4 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__4_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__4_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__5 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__6 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__6_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__7 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__7_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__7_value)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__8 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__8_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optional"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__9 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__9_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__9_value),LEAN_SCALAR_PTR_LITERAL(233, 141, 154, 50, 143, 135, 42, 252)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__10 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__10_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "with "};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__11 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__11_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__11_value)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__12 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__12_value;
static const lean_string_object l_Lean_Widget_widgetInstanceSpec___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__13 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__13_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__13_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__14 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__14_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__15 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__15_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__12_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__15_value)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__16 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__16_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__10_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__16_value)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__17 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__17_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__8_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__17_value)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__18 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__18_value;
static const lean_ctor_object l_Lean_Widget_widgetInstanceSpec___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 9}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__0_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__3_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__18_value)}};
static const lean_object* l_Lean_Widget_widgetInstanceSpec___closed__19 = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__19_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_widgetInstanceSpec = (const lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__19_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structInst"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__2 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__2_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__2_value),LEAN_SCALAR_PTR_LITERAL(50, 43, 73, 62, 118, 124, 31, 28)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__4 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__4_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__5 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__5_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__5_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__6 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__6_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__8 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__8_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__8_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "structInstField"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__10 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__10_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__10_value),LEAN_SCALAR_PTR_LITERAL(50, 77, 20, 88, 28, 210, 230, 84)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "structInstLVal"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__12 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__12_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__12_value),LEAN_SCALAR_PTR_LITERAL(185, 133, 6, 147, 6, 183, 100, 198)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__14 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__14_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__15;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__14_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__16 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__16_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__17 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__17_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__17_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__18 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__18_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structInstFieldDef"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__19 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__19_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__19_value),LEAN_SCALAR_PTR_LITERAL(81, 102, 39, 227, 176, 252, 65, 103)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__21 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__21_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "javascriptHash"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__22 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__22_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__23;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__22_value),LEAN_SCALAR_PTR_LITERAL(60, 110, 51, 206, 110, 51, 190, 4)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__24 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__24_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__25 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__25_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__25_value),LEAN_SCALAR_PTR_LITERAL(103, 149, 207, 196, 17, 4, 77, 74)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__27 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__27_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__27_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__29 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__29_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__29_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__31 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__31_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__32 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__32_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__32_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__33 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__33_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__34 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__34_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__35;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__36_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__36 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__36_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__36_value)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__37 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__37_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__38 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__38_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__39_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__38_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__39 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__39_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__39_value)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__40 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__40_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__41 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__41_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__42_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__41_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__42 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__42_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__42_value)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__43 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__43_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__43_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__44 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__44_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__40_value),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__44_value)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__45 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__45_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__37_value),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__45_value)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__46 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__46_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__47 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__47_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__47_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "ToModule.toModule"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__49 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__49_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ToModule"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__51 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__51_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toModule"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__52 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__52_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__51_value),LEAN_SCALAR_PTR_LITERAL(253, 179, 245, 63, 235, 253, 66, 181)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__52_value),LEAN_SCALAR_PTR_LITERAL(150, 248, 26, 83, 63, 136, 226, 191)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__51_value),LEAN_SCALAR_PTR_LITERAL(128, 245, 164, 144, 51, 121, 0, 192)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__52_value),LEAN_SCALAR_PTR_LITERAL(127, 158, 235, 43, 214, 142, 113, 225)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__54_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__55 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__55_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__55_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__56 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__56_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__57 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__57_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__58 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__58_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "props"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__59 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__59_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__60_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__60;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__59_value),LEAN_SCALAR_PTR_LITERAL(81, 109, 51, 84, 90, 92, 70, 19)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__61 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__61_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Server.RpcEncodable.rpcEncode"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__62 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__62_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__63_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__63;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__64 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__64_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "RpcEncodable"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__65 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__65_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rpcEncode"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__66 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__66_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__64_value),LEAN_SCALAR_PTR_LITERAL(154, 127, 234, 255, 208, 218, 159, 21)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__65_value),LEAN_SCALAR_PTR_LITERAL(40, 69, 103, 196, 247, 23, 35, 197)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__66_value),LEAN_SCALAR_PTR_LITERAL(26, 58, 71, 199, 118, 20, 218, 18)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__64_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__65_value),LEAN_SCALAR_PTR_LITERAL(157, 192, 180, 137, 118, 34, 3, 132)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__66_value),LEAN_SCALAR_PTR_LITERAL(147, 95, 3, 206, 143, 66, 59, 169)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__68_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__69 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__69_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__69_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__70 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__70_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "optEllipsis"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__71 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__71_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__71_value),LEAN_SCALAR_PTR_LITERAL(13, 1, 242, 203, 207, 188, 181, 160)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__73 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__73_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "WidgetInstance"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__74 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__74_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__74_value),LEAN_SCALAR_PTR_LITERAL(18, 26, 248, 187, 7, 143, 98, 88)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75_value;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__76_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__76;
static lean_once_cell_t l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__77_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__77;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "quotedName"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__78 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__78_value;
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value_aux_2),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__78_value),LEAN_SCALAR_PTR_LITERAL(217, 120, 158, 75, 195, 162, 2, 130)}};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79_value;
static const lean_string_object l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__80 = (const lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__80_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_elabWidgetInstanceSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Json.mkObj"};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__0 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__0_value;
static lean_once_cell_t l_Lean_Widget_elabWidgetInstanceSpec___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__1;
static const lean_string_object l_Lean_Widget_elabWidgetInstanceSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Json"};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__2 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__2_value;
static const lean_string_object l_Lean_Widget_elabWidgetInstanceSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mkObj"};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__3 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__3_value;
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(190, 18, 71, 130, 82, 255, 111, 18)}};
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__4_value_aux_0),((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__3_value),LEAN_SCALAR_PTR_LITERAL(108, 196, 116, 61, 5, 129, 122, 6)}};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__4 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__4_value;
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value_aux_0),((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value_aux_1),((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__3_value),LEAN_SCALAR_PTR_LITERAL(249, 119, 229, 103, 93, 90, 238, 17)}};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__5 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value;
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__6 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__6_value;
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__7 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__7_value;
static const lean_string_object l_Lean_Widget_elabWidgetInstanceSpec___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term[_]"};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__8 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__8_value;
static const lean_ctor_object l_Lean_Widget_elabWidgetInstanceSpec___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__8_value),LEAN_SCALAR_PTR_LITERAL(86, 147, 168, 74, 195, 98, 232, 161)}};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__9 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__9_value;
static const lean_string_object l_Lean_Widget_elabWidgetInstanceSpec___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__10 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__10_value;
static const lean_string_object l_Lean_Widget_elabWidgetInstanceSpec___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Widget_elabWidgetInstanceSpec___closed__11 = (const lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabWidgetInstanceSpec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_elabWidgetInstanceSpec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_addWidgetSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "addWidgetSpec"};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__0 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__0_value;
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__1_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 146, 251, 200, 206, 220, 208, 83)}};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__1 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__1_value;
static const lean_string_object l_Lean_Widget_addWidgetSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__2 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__2_value;
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__3_value_aux_2),((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__3 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__3_value;
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 8}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__3_value)}};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__4 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__4_value;
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__4_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__19_value)}};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__5 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__5_value;
static const lean_ctor_object l_Lean_Widget_addWidgetSpec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 9}, .m_objs = {((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__0_value),((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__1_value),((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__5_value)}};
static const lean_object* l_Lean_Widget_addWidgetSpec___closed__6 = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__6_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_addWidgetSpec = (const lean_object*)&l_Lean_Widget_addWidgetSpec___closed__6_value;
static const lean_string_object l_Lean_Widget_eraseWidgetSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "eraseWidgetSpec"};
static const lean_object* l_Lean_Widget_eraseWidgetSpec___closed__0 = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__0_value;
static const lean_ctor_object l_Lean_Widget_eraseWidgetSpec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_eraseWidgetSpec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__1_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_eraseWidgetSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 58, 73, 174, 184, 82, 104, 4)}};
static const lean_object* l_Lean_Widget_eraseWidgetSpec___closed__1 = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__1_value;
static const lean_string_object l_Lean_Widget_eraseWidgetSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_Widget_eraseWidgetSpec___closed__2 = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__2_value;
static const lean_ctor_object l_Lean_Widget_eraseWidgetSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__2_value)}};
static const lean_object* l_Lean_Widget_eraseWidgetSpec___closed__3 = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__3_value;
static const lean_ctor_object l_Lean_Widget_eraseWidgetSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__3_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__8_value)}};
static const lean_object* l_Lean_Widget_eraseWidgetSpec___closed__4 = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__4_value;
static const lean_ctor_object l_Lean_Widget_eraseWidgetSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 9}, .m_objs = {((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__0_value),((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__1_value),((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__4_value)}};
static const lean_object* l_Lean_Widget_eraseWidgetSpec___closed__5 = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_eraseWidgetSpec = (const lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__5_value;
static const lean_string_object l_Lean_Widget_showWidgetSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "showWidgetSpec"};
static const lean_object* l_Lean_Widget_showWidgetSpec___closed__0 = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__0_value;
static const lean_ctor_object l_Lean_Widget_showWidgetSpec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_showWidgetSpec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__1_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_showWidgetSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 169, 125, 185, 204, 106, 221, 205)}};
static const lean_object* l_Lean_Widget_showWidgetSpec___closed__1 = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__1_value;
static const lean_string_object l_Lean_Widget_showWidgetSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orelse"};
static const lean_object* l_Lean_Widget_showWidgetSpec___closed__2 = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__2_value;
static const lean_ctor_object l_Lean_Widget_showWidgetSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(78, 76, 4, 51, 251, 212, 116, 5)}};
static const lean_object* l_Lean_Widget_showWidgetSpec___closed__3 = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__3_value;
static const lean_ctor_object l_Lean_Widget_showWidgetSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__3_value),((lean_object*)&l_Lean_Widget_addWidgetSpec___closed__6_value),((lean_object*)&l_Lean_Widget_eraseWidgetSpec___closed__5_value)}};
static const lean_object* l_Lean_Widget_showWidgetSpec___closed__4 = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__4_value;
static const lean_ctor_object l_Lean_Widget_showWidgetSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 9}, .m_objs = {((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__0_value),((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__1_value),((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__4_value)}};
static const lean_object* l_Lean_Widget_showWidgetSpec___closed__5 = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_showWidgetSpec = (const lean_object*)&l_Lean_Widget_showWidgetSpec___closed__5_value;
static const lean_string_object l_Lean_Widget_showPanelWidgetsCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "showPanelWidgetsCmd"};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__0 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__0_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 207, 30, 126, 74, 89, 231, 190)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__1 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__1_value;
static const lean_string_object l_Lean_Widget_showPanelWidgetsCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "show_panel_widgets "};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__2 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__2_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__2_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__3 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__3_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__10_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__4 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__4_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__3_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__4_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__5 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__5_value;
static const lean_string_object l_Lean_Widget_showPanelWidgetsCmd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__6 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__6_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__6_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__7 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__7_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 11}, .m_objs = {((lean_object*)&l_Lean_Widget_showWidgetSpec___closed__5_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__6_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__7_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__8 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__8_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__5_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__8_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__9 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__9_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_elabWidgetInstanceSpec___closed__11_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__10 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__10_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__9_value),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__10_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__11 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__11_value;
static const lean_ctor_object l_Lean_Widget_showPanelWidgetsCmd___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__11_value)}};
static const lean_object* l_Lean_Widget_showPanelWidgetsCmd___closed__12 = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__12_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_showPanelWidgetsCmd = (const lean_object*)&l_Lean_Widget_showPanelWidgetsCmd___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___lam__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__6;
static lean_once_cell_t l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetScoped___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__5(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__0 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__0_value;
static const lean_ctor_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__1 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__24(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__24___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__3;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__4_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__5_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__6_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__7;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__12_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__13;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__16_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_instance"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 220, 71, 116, 84, 119, 12, 45)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "failed to compile expression, it contains metavariables"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__4;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Module"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__5_value),LEAN_SCALAR_PTR_LITERAL(222, 167, 125, 136, 228, 207, 28, 37)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__7;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabShowPanelWidgetsCmd___lam__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_elabShowPanelWidgetsCmd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Widget_elabShowPanelWidgetsCmd___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Widget_elabShowPanelWidgetsCmd___boxed__const__1 = (const lean_object*)&l_Lean_Widget_elabShowPanelWidgetsCmd___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabShowPanelWidgetsCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_elabShowPanelWidgetsCmd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_widgetCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "widgetCmd"};
static const lean_object* l_Lean_Widget_widgetCmd___closed__0 = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__0_value;
static const lean_ctor_object l_Lean_Widget_widgetCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_widgetCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_widgetCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_widgetCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 247, 198, 226, 79, 16, 223, 88)}};
static const lean_object* l_Lean_Widget_widgetCmd___closed__1 = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__1_value;
static const lean_string_object l_Lean_Widget_widgetCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "#widget "};
static const lean_object* l_Lean_Widget_widgetCmd___closed__2 = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__2_value;
static const lean_ctor_object l_Lean_Widget_widgetCmd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetCmd___closed__2_value)}};
static const lean_object* l_Lean_Widget_widgetCmd___closed__3 = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__3_value;
static const lean_ctor_object l_Lean_Widget_widgetCmd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__5_value),((lean_object*)&l_Lean_Widget_widgetCmd___closed__3_value),((lean_object*)&l_Lean_Widget_widgetInstanceSpec___closed__19_value)}};
static const lean_object* l_Lean_Widget_widgetCmd___closed__4 = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__4_value;
static const lean_ctor_object l_Lean_Widget_widgetCmd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Widget_widgetCmd___closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_Widget_widgetCmd___closed__4_value)}};
static const lean_object* l_Lean_Widget_widgetCmd___closed__5 = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_widgetCmd = (const lean_object*)&l_Lean_Widget_widgetCmd___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabWidgetCmd___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_elabWidgetCmd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabWidgetCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_elabWidgetCmd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Array_mkArray0___redArg();
return v___x_56_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__15(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__14));
v___x_77_ = l_String_toRawSubstring_x27(v___x_76_);
return v___x_77_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__23(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__22));
v___x_95_ = l_String_toRawSubstring_x27(v___x_94_);
return v___x_95_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__35(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__34));
v___x_122_ = l_String_toRawSubstring_x27(v___x_121_);
return v___x_122_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__49));
v___x_157_ = l_String_toRawSubstring_x27(v___x_156_);
return v___x_157_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__60(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__59));
v___x_178_ = l_String_toRawSubstring_x27(v___x_177_);
return v___x_178_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__63(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__62));
v___x_183_ = l_String_toRawSubstring_x27(v___x_182_);
return v___x_183_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__76(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_214_ = lean_box(0);
v___x_215_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75));
v___x_216_ = l_Lean_mkConst(v___x_215_, v___x_214_);
return v___x_216_;
}
}
static lean_object* _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__77(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__76, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__76_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__76);
v___x_218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
return v___x_218_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux(lean_object* v_mod_226_, lean_object* v_props_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_toCold_235_; lean_object* v_ref_236_; lean_object* v_quotContext_237_; lean_object* v_currMacroScope_238_; uint8_t v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___y_261_; lean_object* v___x_326_; lean_object* v___x_327_; 
v_toCold_235_ = lean_ctor_get(v_a_232_, 0);
v_ref_236_ = lean_ctor_get(v_a_232_, 2);
v_quotContext_237_ = lean_ctor_get(v_toCold_235_, 8);
v_currMacroScope_238_ = lean_ctor_get(v_toCold_235_, 9);
v___x_239_ = 0;
v___x_240_ = l_Lean_SourceInfo_fromRef(v_ref_236_, v___x_239_);
v___x_241_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__3));
v___x_242_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__4));
lean_inc_n(v___x_240_, 5);
v___x_243_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_240_);
lean_ctor_set(v___x_243_, 1, v___x_242_);
v___x_244_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__6));
v___x_245_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7);
v___x_246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_246_, 0, v___x_240_);
lean_ctor_set(v___x_246_, 1, v___x_244_);
lean_ctor_set(v___x_246_, 2, v___x_245_);
v___x_247_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__9));
v___x_248_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__11));
v___x_249_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__13));
v___x_250_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__15, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__15_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__15);
v___x_251_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__16));
lean_inc(v_currMacroScope_238_);
lean_inc(v_quotContext_237_);
v___x_252_ = l_Lean_addMacroScope(v_quotContext_237_, v___x_251_, v_currMacroScope_238_);
v___x_253_ = lean_box(0);
v___x_254_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__18));
v___x_255_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_255_, 0, v___x_240_);
lean_ctor_set(v___x_255_, 1, v___x_250_);
lean_ctor_set(v___x_255_, 2, v___x_252_);
lean_ctor_set(v___x_255_, 3, v___x_254_);
lean_inc_ref(v___x_246_);
v___x_256_ = l_Lean_Syntax_node2(v___x_240_, v___x_249_, v___x_255_, v___x_246_);
v___x_257_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__20));
v___x_258_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__21));
v___x_259_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_259_, 0, v___x_240_);
lean_ctor_set(v___x_259_, 1, v___x_258_);
v___x_326_ = l_Lean_TSyntax_getId(v_mod_226_);
lean_inc(v___x_326_);
v___x_327_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_253_, v___x_326_);
if (!lean_is_scalar(v___x_327_))
{
lean_object* v_val_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
lean_dec(v___x_326_);
v_val_329_ = lean_ctor_get(v___x_327_, 0);
lean_inc(v_val_329_);
lean_dec_ref_known(v___x_327_, 1);
v___x_330_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__79));
v___x_331_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__80));
v___x_332_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__58));
v___x_333_ = lean_string_intercalate(v___x_332_, v_val_329_);
v___x_334_ = lean_string_append(v___x_331_, v___x_333_);
lean_dec_ref(v___x_333_);
v___x_335_ = lean_box(2);
v___x_336_ = l_Lean_Syntax_mkNameLit(v___x_334_, v___x_335_);
v___x_337_ = lean_unsigned_to_nat(1u);
v___x_338_ = lean_mk_empty_array_with_capacity(v___x_337_);
v___x_339_ = lean_array_push(v___x_338_, v___x_336_);
v___x_340_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_340_, 0, v___x_335_);
lean_ctor_set(v___x_340_, 1, v___x_330_);
lean_ctor_set(v___x_340_, 2, v___x_339_);
v___y_261_ = v___x_340_;
goto v___jp_260_;
}
else
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_quoteNameMk(v___x_326_);
v___y_261_ = v___x_328_;
goto v___jp_260_;
}
v___jp_260_:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v___x_323_; 
lean_inc_ref_n(v___x_246_, 15);
lean_inc_ref_n(v___x_259_, 2);
lean_inc_n(v___x_240_, 31);
v___x_262_ = l_Lean_Syntax_node3(v___x_240_, v___x_257_, v___x_259_, v___x_246_, v___y_261_);
v___x_263_ = l_Lean_Syntax_node3(v___x_240_, v___x_244_, v___x_246_, v___x_246_, v___x_262_);
v___x_264_ = l_Lean_Syntax_node2(v___x_240_, v___x_248_, v___x_256_, v___x_263_);
v___x_265_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__23, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__23_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__23);
v___x_266_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__24));
lean_inc_n(v_currMacroScope_238_, 5);
lean_inc_n(v_quotContext_237_, 5);
v___x_267_ = l_Lean_addMacroScope(v_quotContext_237_, v___x_266_, v_currMacroScope_238_);
v___x_268_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_268_, 0, v___x_240_);
lean_ctor_set(v___x_268_, 1, v___x_265_);
lean_ctor_set(v___x_268_, 2, v___x_267_);
lean_ctor_set(v___x_268_, 3, v___x_253_);
lean_inc_ref(v___x_268_);
v___x_269_ = l_Lean_Syntax_node2(v___x_240_, v___x_249_, v___x_268_, v___x_246_);
v___x_270_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__26));
v___x_271_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__28));
v___x_272_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__30));
v___x_273_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__31));
v___x_274_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_240_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
v___x_275_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__33));
v___x_276_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__35, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__35_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__35);
v___x_277_ = lean_box(0);
v___x_278_ = l_Lean_addMacroScope(v_quotContext_237_, v___x_277_, v_currMacroScope_238_);
v___x_279_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__46));
v___x_280_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_280_, 0, v___x_240_);
lean_ctor_set(v___x_280_, 1, v___x_276_);
lean_ctor_set(v___x_280_, 2, v___x_278_);
lean_ctor_set(v___x_280_, 3, v___x_279_);
v___x_281_ = l_Lean_Syntax_node1(v___x_240_, v___x_275_, v___x_280_);
v___x_282_ = l_Lean_Syntax_node2(v___x_240_, v___x_272_, v___x_274_, v___x_281_);
v___x_283_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48));
v___x_284_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50);
v___x_285_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53));
v___x_286_ = l_Lean_addMacroScope(v_quotContext_237_, v___x_285_, v_currMacroScope_238_);
v___x_287_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__56));
v___x_288_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_288_, 0, v___x_240_);
lean_ctor_set(v___x_288_, 1, v___x_284_);
lean_ctor_set(v___x_288_, 2, v___x_286_);
lean_ctor_set(v___x_288_, 3, v___x_287_);
v___x_289_ = l_Lean_Syntax_node1(v___x_240_, v___x_244_, v_mod_226_);
v___x_290_ = l_Lean_Syntax_node2(v___x_240_, v___x_283_, v___x_288_, v___x_289_);
v___x_291_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__57));
v___x_292_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_240_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
v___x_293_ = l_Lean_Syntax_node3(v___x_240_, v___x_271_, v___x_282_, v___x_290_, v___x_292_);
v___x_294_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__58));
v___x_295_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_240_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v___x_296_ = l_Lean_Syntax_node3(v___x_240_, v___x_270_, v___x_293_, v___x_295_, v___x_268_);
v___x_297_ = l_Lean_Syntax_node3(v___x_240_, v___x_257_, v___x_259_, v___x_246_, v___x_296_);
v___x_298_ = l_Lean_Syntax_node3(v___x_240_, v___x_244_, v___x_246_, v___x_246_, v___x_297_);
v___x_299_ = l_Lean_Syntax_node2(v___x_240_, v___x_248_, v___x_269_, v___x_298_);
v___x_300_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__60, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__60_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__60);
v___x_301_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__61));
v___x_302_ = l_Lean_addMacroScope(v_quotContext_237_, v___x_301_, v_currMacroScope_238_);
v___x_303_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_303_, 0, v___x_240_);
lean_ctor_set(v___x_303_, 1, v___x_300_);
lean_ctor_set(v___x_303_, 2, v___x_302_);
lean_ctor_set(v___x_303_, 3, v___x_253_);
v___x_304_ = l_Lean_Syntax_node2(v___x_240_, v___x_249_, v___x_303_, v___x_246_);
v___x_305_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__63, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__63_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__63);
v___x_306_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__67));
v___x_307_ = l_Lean_addMacroScope(v_quotContext_237_, v___x_306_, v_currMacroScope_238_);
v___x_308_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__70));
v___x_309_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_309_, 0, v___x_240_);
lean_ctor_set(v___x_309_, 1, v___x_305_);
lean_ctor_set(v___x_309_, 2, v___x_307_);
lean_ctor_set(v___x_309_, 3, v___x_308_);
v___x_310_ = l_Lean_Syntax_node1(v___x_240_, v___x_244_, v_props_227_);
v___x_311_ = l_Lean_Syntax_node2(v___x_240_, v___x_283_, v___x_309_, v___x_310_);
v___x_312_ = l_Lean_Syntax_node3(v___x_240_, v___x_257_, v___x_259_, v___x_246_, v___x_311_);
v___x_313_ = l_Lean_Syntax_node3(v___x_240_, v___x_244_, v___x_246_, v___x_246_, v___x_312_);
v___x_314_ = l_Lean_Syntax_node2(v___x_240_, v___x_248_, v___x_304_, v___x_313_);
v___x_315_ = l_Lean_Syntax_node5(v___x_240_, v___x_244_, v___x_264_, v___x_246_, v___x_299_, v___x_246_, v___x_314_);
v___x_316_ = l_Lean_Syntax_node1(v___x_240_, v___x_247_, v___x_315_);
v___x_317_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__72));
v___x_318_ = l_Lean_Syntax_node1(v___x_240_, v___x_317_, v___x_246_);
v___x_319_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__73));
v___x_320_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_240_);
lean_ctor_set(v___x_320_, 1, v___x_319_);
v___x_321_ = l_Lean_Syntax_node6(v___x_240_, v___x_241_, v___x_243_, v___x_246_, v___x_316_, v___x_318_, v___x_246_, v___x_320_);
v___x_322_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__77, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__77_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__77);
v___x_323_ = 1;
return l_Lean_Elab_Term_elabTerm(v___x_321_, v___x_322_, v___x_323_, v___x_323_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___boxed(lean_object* v_mod_341_, lean_object* v_props_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux(v_mod_341_, v_props_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec(v_a_348_);
lean_dec_ref(v_a_347_);
lean_dec(v_a_346_);
lean_dec_ref(v_a_345_);
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
return v_res_350_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_351_ = lean_box(0);
v___x_352_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v___x_351_);
return v___x_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg(){
_start:
{
lean_object* v___x_355_; uint8_t v_tag_356_; 
v___x_355_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0);
v_tag_356_ = 1;
struct lean_results_1 _res = {v___x_355_, v_tag_356_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___boxed(lean_object* v___y_357_){
_start:
{
lean_object* v_res_358_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
v_res_358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_358_, 0, _res.v0);
}
return v_res_358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0(lean_object* v_00_u03b1_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___boxed(lean_object* v_00_u03b1_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0(v_00_u03b1_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
return v_res_377_;
}
}
static lean_object* _init_l_Lean_Widget_elabWidgetInstanceSpec___closed__1(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = ((lean_object*)(l_Lean_Widget_elabWidgetInstanceSpec___closed__0));
v___x_380_ = l_String_toRawSubstring_x27(v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabWidgetInstanceSpec(lean_object* v_x_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v___x_409_; uint8_t v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_Widget_widgetInstanceSpec___closed__3));
lean_inc(v_x_401_);
v___x_410_ = l_Lean_Syntax_isOfKind(v_x_401_, v___x_409_);
if (v___x_410_ == 0)
{
lean_dec(v_x_401_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
}
else
{
lean_object* v___x_413_; lean_object* v_mod_414_; lean_object* v___x_415_; uint8_t v___x_416_; 
v___x_413_ = lean_unsigned_to_nat(0u);
v_mod_414_ = l_Lean_Syntax_getArg(v_x_401_, v___x_413_);
v___x_415_ = ((lean_object*)(l_Lean_Widget_widgetInstanceSpec___closed__7));
lean_inc(v_mod_414_);
v___x_416_ = l_Lean_Syntax_isOfKind(v_mod_414_, v___x_415_);
if (v___x_416_ == 0)
{
lean_dec(v_mod_414_);
lean_dec(v_x_401_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
}
else
{
lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_419_ = lean_unsigned_to_nat(1u);
v___x_420_ = l_Lean_Syntax_getArg(v_x_401_, v___x_419_);
lean_dec(v_x_401_);
lean_inc(v___x_420_);
v___x_421_ = l_Lean_Syntax_matchesNull(v___x_420_, v___x_413_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_422_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_420_);
v___x_423_ = l_Lean_Syntax_matchesNull(v___x_420_, v___x_422_);
if (v___x_423_ == 0)
{
lean_dec(v___x_420_);
lean_dec(v_mod_414_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
}
else
{
lean_object* v_props_426_; 
v_props_426_ = l_Lean_Syntax_getArg(v___x_420_, v___x_419_);
lean_dec(v___x_420_);
return l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux(v_mod_414_, v_props_426_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
}
}
else
{
lean_object* v_toCold_429_; lean_object* v_ref_430_; lean_object* v_quotContext_431_; lean_object* v_currMacroScope_432_; uint8_t v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
lean_dec(v___x_420_);
v_toCold_429_ = lean_ctor_get(v_a_406_, 0);
v_ref_430_ = lean_ctor_get(v_a_406_, 2);
v_quotContext_431_ = lean_ctor_get(v_toCold_429_, 8);
v_currMacroScope_432_ = lean_ctor_get(v_toCold_429_, 9);
v___x_433_ = 0;
v___x_434_ = l_Lean_SourceInfo_fromRef(v_ref_430_, v___x_433_);
v___x_435_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48));
v___x_436_ = lean_obj_once(&l_Lean_Widget_elabWidgetInstanceSpec___closed__1, &l_Lean_Widget_elabWidgetInstanceSpec___closed__1_once, _init_l_Lean_Widget_elabWidgetInstanceSpec___closed__1);
v___x_437_ = ((lean_object*)(l_Lean_Widget_elabWidgetInstanceSpec___closed__4));
lean_inc(v_currMacroScope_432_);
lean_inc(v_quotContext_431_);
v___x_438_ = l_Lean_addMacroScope(v_quotContext_431_, v___x_437_, v_currMacroScope_432_);
v___x_439_ = ((lean_object*)(l_Lean_Widget_elabWidgetInstanceSpec___closed__7));
lean_inc_n(v___x_434_, 6);
v___x_440_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_440_, 0, v___x_434_);
lean_ctor_set(v___x_440_, 1, v___x_436_);
lean_ctor_set(v___x_440_, 2, v___x_438_);
lean_ctor_set(v___x_440_, 3, v___x_439_);
v___x_441_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__6));
v___x_442_ = ((lean_object*)(l_Lean_Widget_elabWidgetInstanceSpec___closed__9));
v___x_443_ = ((lean_object*)(l_Lean_Widget_elabWidgetInstanceSpec___closed__10));
v___x_444_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_434_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
v___x_445_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__7);
v___x_446_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_446_, 0, v___x_434_);
lean_ctor_set(v___x_446_, 1, v___x_441_);
lean_ctor_set(v___x_446_, 2, v___x_445_);
v___x_447_ = ((lean_object*)(l_Lean_Widget_elabWidgetInstanceSpec___closed__11));
v___x_448_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_448_, 0, v___x_434_);
lean_ctor_set(v___x_448_, 1, v___x_447_);
v___x_449_ = l_Lean_Syntax_node3(v___x_434_, v___x_442_, v___x_444_, v___x_446_, v___x_448_);
v___x_450_ = l_Lean_Syntax_node1(v___x_434_, v___x_441_, v___x_449_);
v___x_451_ = l_Lean_Syntax_node2(v___x_434_, v___x_435_, v___x_440_, v___x_450_);
return l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux(v_mod_414_, v___x_451_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_elabWidgetInstanceSpec___boxed(lean_object* v_x_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_){
_start:
{
lean_object* v_res_462_; 
{
struct lean_results_1 _res = l_Lean_Widget_elabWidgetInstanceSpec(v_x_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_);
v_res_462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_462_, 0, _res.v0);
}
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
lean_dec(v_a_458_);
lean_dec_ref(v_a_457_);
lean_dec(v_a_456_);
lean_dec_ref(v_a_455_);
return v_res_462_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg(){
_start:
{
lean_object* v___x_557_; uint8_t v_tag_558_; 
v___x_557_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg___closed__0);
v_tag_558_ = 1;
struct lean_results_1 _res = {v___x_557_, v_tag_558_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg___boxed(lean_object* v___y_559_){
_start:
{
lean_object* v_res_560_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg();
v_res_560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_560_, 0, _res.v0);
}
return v_res_560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0(lean_object* v_00_u03b1_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___boxed(lean_object* v_00_u03b1_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0(v_00_u03b1_567_, v___y_568_, v___y_569_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
return v_res_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg(lean_object* v_e_572_, lean_object* v___y_573_){
_start:
{
uint8_t v___x_575_; 
v___x_575_ = l_Lean_Expr_hasMVar(v_e_572_);
if (v___x_575_ == 0)
{
uint8_t v_tag_576_; 
v_tag_576_ = 0;
struct lean_results_1 _res = {v_e_572_, v_tag_576_};
return _res;
}
else
{
lean_object* v___x_577_; lean_object* v_mctx_578_; lean_object* v___x_579_; lean_object* v_fst_580_; lean_object* v_snd_581_; lean_object* v___x_582_; lean_object* v_cache_583_; lean_object* v_zetaDeltaFVarIds_584_; lean_object* v_postponed_585_; lean_object* v_diag_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_595_; 
v___x_577_ = lean_st_ref_get(v___y_573_);
v_mctx_578_ = lean_ctor_get(v___x_577_, 0);
lean_inc_ref(v_mctx_578_);
lean_dec(v___x_577_);
v___x_579_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_572_, v_mctx_578_);
v_fst_580_ = lean_ctor_get(v___x_579_, 0);
lean_inc(v_fst_580_);
v_snd_581_ = lean_ctor_get(v___x_579_, 1);
lean_inc(v_snd_581_);
lean_dec_ref(v___x_579_);
v___x_582_ = lean_st_ref_take(v___y_573_);
v_cache_583_ = lean_ctor_get(v___x_582_, 1);
v_zetaDeltaFVarIds_584_ = lean_ctor_get(v___x_582_, 2);
v_postponed_585_ = lean_ctor_get(v___x_582_, 3);
v_diag_586_ = lean_ctor_get(v___x_582_, 4);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_582_);
if (v_isSharedCheck_595_ == 0)
{
lean_object* v_unused_596_; 
v_unused_596_ = lean_ctor_get(v___x_582_, 0);
lean_dec(v_unused_596_);
v___x_588_ = v___x_582_;
v_isShared_589_ = v_isSharedCheck_595_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_diag_586_);
lean_inc(v_postponed_585_);
lean_inc(v_zetaDeltaFVarIds_584_);
lean_inc(v_cache_583_);
lean_dec(v___x_582_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_595_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_591_; 
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 0, v_snd_581_);
v___x_591_ = v___x_588_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_snd_581_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v_cache_583_);
lean_ctor_set(v_reuseFailAlloc_594_, 2, v_zetaDeltaFVarIds_584_);
lean_ctor_set(v_reuseFailAlloc_594_, 3, v_postponed_585_);
lean_ctor_set(v_reuseFailAlloc_594_, 4, v_diag_586_);
v___x_591_ = v_reuseFailAlloc_594_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; uint8_t v_tag_593_; 
v___x_592_ = lean_st_ref_put(v___y_573_, v___x_591_);
v_tag_593_ = 0;
struct lean_results_1 _res = {v_fst_580_, v_tag_593_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg___boxed(lean_object* v_e_597_, lean_object* v___y_598_, lean_object* v___y_599_){
_start:
{
lean_object* v_res_600_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg(v_e_597_, v___y_598_);
v_res_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_600_, 0, _res.v0);
}
lean_dec(v___y_598_);
return v_res_600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3(lean_object* v_e_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg(v_e_601_, v___y_605_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___boxed(lean_object* v_e_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3(v_e_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
return v_res_619_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_620_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__1(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0);
v___x_622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg(){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__1);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___boxed(lean_object* v___dummy_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg();
return v_res_626_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0);
v___x_628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg(){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___closed__0);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg___boxed(lean_object* v___dummy_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg();
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(uint64_t v_k_633_, lean_object* v_t_634_){
_start:
{
if (!lean_is_scalar(v_t_634_))
{
lean_object* v_k_635_; lean_object* v_v_636_; lean_object* v_l_637_; lean_object* v_r_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_1268_; 
v_k_635_ = lean_ctor_get(v_t_634_, 1);
v_v_636_ = lean_ctor_get(v_t_634_, 2);
v_l_637_ = lean_ctor_get(v_t_634_, 3);
v_r_638_ = lean_ctor_get(v_t_634_, 4);
v_isSharedCheck_1268_ = !lean_is_exclusive(v_t_634_);
if (v_isSharedCheck_1268_ == 0)
{
lean_object* v_unused_1269_; 
v_unused_1269_ = lean_ctor_get(v_t_634_, 0);
lean_dec(v_unused_1269_);
v___x_640_ = v_t_634_;
v_isShared_641_ = v_isSharedCheck_1268_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_r_638_);
lean_inc(v_l_637_);
lean_inc(v_v_636_);
lean_inc(v_k_635_);
lean_dec(v_t_634_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_1268_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
uint64_t v___x_642_; uint8_t v___x_643_; 
v___x_642_ = lean_unbox_uint64(v_k_635_);
v___x_643_ = lean_uint64_dec_lt(v_k_633_, v___x_642_);
if (v___x_643_ == 0)
{
uint64_t v___x_644_; uint8_t v___x_645_; 
v___x_644_ = lean_unbox_uint64(v_k_635_);
v___x_645_ = lean_uint64_dec_eq(v_k_633_, v___x_644_);
if (v___x_645_ == 0)
{
lean_object* v_impl_646_; lean_object* v___x_647_; 
v_impl_646_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(v_k_633_, v_r_638_);
v___x_647_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_646_))
{
if (!lean_is_scalar(v_l_637_))
{
lean_object* v_size_648_; lean_object* v_size_649_; lean_object* v_k_650_; lean_object* v_v_651_; lean_object* v_l_652_; lean_object* v_r_653_; lean_object* v___x_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v_size_648_ = lean_ctor_get(v_impl_646_, 0);
v_size_649_ = lean_ctor_get(v_l_637_, 0);
v_k_650_ = lean_ctor_get(v_l_637_, 1);
v_v_651_ = lean_ctor_get(v_l_637_, 2);
v_l_652_ = lean_ctor_get(v_l_637_, 3);
v_r_653_ = lean_ctor_get(v_l_637_, 4);
lean_inc(v_r_653_);
v___x_654_ = lean_unsigned_to_nat(3u);
v___x_655_ = lean_nat_mul(v___x_654_, v_size_648_);
v___x_656_ = lean_nat_dec_lt(v___x_655_, v_size_649_);
lean_dec(v___x_655_);
if (v___x_656_ == 0)
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_660_; 
lean_dec(v_r_653_);
v___x_657_ = lean_nat_add(v___x_647_, v_size_649_);
v___x_658_ = lean_nat_add(v___x_657_, v_size_648_);
lean_dec(v___x_657_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_impl_646_);
lean_ctor_set(v___x_640_, 0, v___x_658_);
v___x_660_ = v___x_640_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_661_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_661_, 3, v_l_637_);
lean_ctor_set(v_reuseFailAlloc_661_, 4, v_impl_646_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
else
{
lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_718_; 
lean_inc(v_l_652_);
lean_inc(v_v_651_);
lean_inc(v_k_650_);
lean_inc(v_size_649_);
v_isSharedCheck_718_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_718_ == 0)
{
lean_object* v_unused_719_; lean_object* v_unused_720_; lean_object* v_unused_721_; lean_object* v_unused_722_; lean_object* v_unused_723_; 
v_unused_719_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_719_);
v_unused_720_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_720_);
v_unused_721_ = lean_ctor_get(v_l_637_, 2);
lean_dec(v_unused_721_);
v_unused_722_ = lean_ctor_get(v_l_637_, 1);
lean_dec(v_unused_722_);
v_unused_723_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_723_);
v___x_663_ = v_l_637_;
v_isShared_664_ = v_isSharedCheck_718_;
goto v_resetjp_662_;
}
else
{
lean_dec(v_l_637_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_718_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v_size_665_; lean_object* v_size_666_; lean_object* v_k_667_; lean_object* v_v_668_; lean_object* v_l_669_; lean_object* v_r_670_; lean_object* v___x_671_; lean_object* v___x_672_; uint8_t v___x_673_; 
v_size_665_ = lean_ctor_get(v_l_652_, 0);
v_size_666_ = lean_ctor_get(v_r_653_, 0);
v_k_667_ = lean_ctor_get(v_r_653_, 1);
v_v_668_ = lean_ctor_get(v_r_653_, 2);
v_l_669_ = lean_ctor_get(v_r_653_, 3);
v_r_670_ = lean_ctor_get(v_r_653_, 4);
v___x_671_ = lean_unsigned_to_nat(2u);
v___x_672_ = lean_nat_mul(v___x_671_, v_size_665_);
v___x_673_ = lean_nat_dec_lt(v_size_666_, v___x_672_);
lean_dec(v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_702_; 
lean_inc(v_r_670_);
lean_inc(v_l_669_);
lean_inc(v_v_668_);
lean_inc(v_k_667_);
v_isSharedCheck_702_ = !lean_is_exclusive(v_r_653_);
if (v_isSharedCheck_702_ == 0)
{
lean_object* v_unused_703_; lean_object* v_unused_704_; lean_object* v_unused_705_; lean_object* v_unused_706_; lean_object* v_unused_707_; 
v_unused_703_ = lean_ctor_get(v_r_653_, 4);
lean_dec(v_unused_703_);
v_unused_704_ = lean_ctor_get(v_r_653_, 3);
lean_dec(v_unused_704_);
v_unused_705_ = lean_ctor_get(v_r_653_, 2);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_r_653_, 1);
lean_dec(v_unused_706_);
v_unused_707_ = lean_ctor_get(v_r_653_, 0);
lean_dec(v_unused_707_);
v___x_675_ = v_r_653_;
v_isShared_676_ = v_isSharedCheck_702_;
goto v_resetjp_674_;
}
else
{
lean_dec(v_r_653_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_702_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___x_690_; lean_object* v___y_692_; 
v___x_677_ = lean_nat_add(v___x_647_, v_size_649_);
lean_dec(v_size_649_);
v___x_678_ = lean_nat_add(v___x_677_, v_size_648_);
lean_dec(v___x_677_);
v___x_690_ = lean_nat_add(v___x_647_, v_size_665_);
if (!lean_is_scalar(v_l_669_))
{
lean_object* v_size_700_; 
v_size_700_ = lean_ctor_get(v_l_669_, 0);
lean_inc(v_size_700_);
v___y_692_ = v_size_700_;
goto v___jp_691_;
}
else
{
lean_object* v___x_701_; 
v___x_701_ = lean_unsigned_to_nat(0u);
v___y_692_ = v___x_701_;
goto v___jp_691_;
}
v___jp_679_:
{
lean_object* v___x_683_; lean_object* v___x_685_; 
v___x_683_ = lean_nat_add(v___y_680_, v___y_682_);
lean_dec(v___y_682_);
lean_dec(v___y_680_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 4, v_impl_646_);
lean_ctor_set(v___x_675_, 3, v_r_670_);
lean_ctor_set(v___x_675_, 2, v_v_636_);
lean_ctor_set(v___x_675_, 1, v_k_635_);
lean_ctor_set(v___x_675_, 0, v___x_683_);
v___x_685_ = v___x_675_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_689_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_689_, 3, v_r_670_);
lean_ctor_set(v_reuseFailAlloc_689_, 4, v_impl_646_);
v___x_685_ = v_reuseFailAlloc_689_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
lean_object* v___x_687_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v___x_685_);
lean_ctor_set(v___x_663_, 3, v___y_681_);
lean_ctor_set(v___x_663_, 2, v_v_668_);
lean_ctor_set(v___x_663_, 1, v_k_667_);
lean_ctor_set(v___x_663_, 0, v___x_678_);
v___x_687_ = v___x_663_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_688_, 1, v_k_667_);
lean_ctor_set(v_reuseFailAlloc_688_, 2, v_v_668_);
lean_ctor_set(v_reuseFailAlloc_688_, 3, v___y_681_);
lean_ctor_set(v_reuseFailAlloc_688_, 4, v___x_685_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
v___jp_691_:
{
lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_693_ = lean_nat_add(v___x_690_, v___y_692_);
lean_dec(v___y_692_);
lean_dec(v___x_690_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_l_669_);
lean_ctor_set(v___x_640_, 3, v_l_652_);
lean_ctor_set(v___x_640_, 2, v_v_651_);
lean_ctor_set(v___x_640_, 1, v_k_650_);
lean_ctor_set(v___x_640_, 0, v___x_693_);
v___x_695_ = v___x_640_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_k_650_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_v_651_);
lean_ctor_set(v_reuseFailAlloc_699_, 3, v_l_652_);
lean_ctor_set(v_reuseFailAlloc_699_, 4, v_l_669_);
v___x_695_ = v_reuseFailAlloc_699_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_696_; 
v___x_696_ = lean_nat_add(v___x_647_, v_size_648_);
if (!lean_is_scalar(v_r_670_))
{
lean_object* v_size_697_; 
v_size_697_ = lean_ctor_get(v_r_670_, 0);
lean_inc(v_size_697_);
v___y_680_ = v___x_696_;
v___y_681_ = v___x_695_;
v___y_682_ = v_size_697_;
goto v___jp_679_;
}
else
{
lean_object* v___x_698_; 
v___x_698_ = lean_unsigned_to_nat(0u);
v___y_680_ = v___x_696_;
v___y_681_ = v___x_695_;
v___y_682_ = v___x_698_;
goto v___jp_679_;
}
}
}
}
}
else
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_713_; 
v___x_708_ = lean_nat_add(v___x_647_, v_size_649_);
lean_dec(v_size_649_);
v___x_709_ = lean_nat_add(v___x_708_, v_size_648_);
lean_dec(v___x_708_);
v___x_710_ = lean_nat_add(v___x_647_, v_size_648_);
v___x_711_ = lean_nat_add(v___x_710_, v_size_666_);
lean_dec(v___x_710_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_impl_646_);
lean_ctor_set(v___x_663_, 3, v_r_653_);
lean_ctor_set(v___x_663_, 2, v_v_636_);
lean_ctor_set(v___x_663_, 1, v_k_635_);
lean_ctor_set(v___x_663_, 0, v___x_711_);
v___x_713_ = v___x_663_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v___x_711_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_717_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_717_, 3, v_r_653_);
lean_ctor_set(v_reuseFailAlloc_717_, 4, v_impl_646_);
v___x_713_ = v_reuseFailAlloc_717_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
lean_object* v___x_715_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v___x_713_);
lean_ctor_set(v___x_640_, 3, v_l_652_);
lean_ctor_set(v___x_640_, 2, v_v_651_);
lean_ctor_set(v___x_640_, 1, v_k_650_);
lean_ctor_set(v___x_640_, 0, v___x_709_);
v___x_715_ = v___x_640_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v_k_650_);
lean_ctor_set(v_reuseFailAlloc_716_, 2, v_v_651_);
lean_ctor_set(v_reuseFailAlloc_716_, 3, v_l_652_);
lean_ctor_set(v_reuseFailAlloc_716_, 4, v___x_713_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
}
}
}
else
{
lean_object* v_size_724_; lean_object* v___x_725_; lean_object* v___x_727_; 
v_size_724_ = lean_ctor_get(v_impl_646_, 0);
v___x_725_ = lean_nat_add(v___x_647_, v_size_724_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_impl_646_);
lean_ctor_set(v___x_640_, 0, v___x_725_);
v___x_727_ = v___x_640_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___x_725_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_728_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_728_, 3, v_l_637_);
lean_ctor_set(v_reuseFailAlloc_728_, 4, v_impl_646_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
return v___x_727_;
}
}
}
else
{
if (!lean_is_scalar(v_l_637_))
{
lean_object* v_l_729_; 
v_l_729_ = lean_ctor_get(v_l_637_, 3);
if (!lean_is_scalar(v_l_729_))
{
lean_object* v_r_730_; 
lean_inc_ref(v_l_729_);
v_r_730_ = lean_ctor_get(v_l_637_, 4);
lean_inc(v_r_730_);
if (!lean_is_scalar(v_r_730_))
{
lean_object* v_size_731_; lean_object* v_k_732_; lean_object* v_v_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_746_; 
v_size_731_ = lean_ctor_get(v_l_637_, 0);
v_k_732_ = lean_ctor_get(v_l_637_, 1);
v_v_733_ = lean_ctor_get(v_l_637_, 2);
v_isSharedCheck_746_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; lean_object* v_unused_748_; 
v_unused_747_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_747_);
v_unused_748_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_748_);
v___x_735_ = v_l_637_;
v_isShared_736_ = v_isSharedCheck_746_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_v_733_);
lean_inc(v_k_732_);
lean_inc(v_size_731_);
lean_dec(v_l_637_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_746_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v_size_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_741_; 
v_size_737_ = lean_ctor_get(v_r_730_, 0);
v___x_738_ = lean_nat_add(v___x_647_, v_size_731_);
lean_dec(v_size_731_);
v___x_739_ = lean_nat_add(v___x_647_, v_size_737_);
if (v_isShared_736_ == 0)
{
lean_ctor_set(v___x_735_, 4, v_impl_646_);
lean_ctor_set(v___x_735_, 3, v_r_730_);
lean_ctor_set(v___x_735_, 2, v_v_636_);
lean_ctor_set(v___x_735_, 1, v_k_635_);
lean_ctor_set(v___x_735_, 0, v___x_739_);
v___x_741_ = v___x_735_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_745_, 3, v_r_730_);
lean_ctor_set(v_reuseFailAlloc_745_, 4, v_impl_646_);
v___x_741_ = v_reuseFailAlloc_745_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
lean_object* v___x_743_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v___x_741_);
lean_ctor_set(v___x_640_, 3, v_l_729_);
lean_ctor_set(v___x_640_, 2, v_v_733_);
lean_ctor_set(v___x_640_, 1, v_k_732_);
lean_ctor_set(v___x_640_, 0, v___x_738_);
v___x_743_ = v___x_640_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___x_738_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v_k_732_);
lean_ctor_set(v_reuseFailAlloc_744_, 2, v_v_733_);
lean_ctor_set(v_reuseFailAlloc_744_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_744_, 4, v___x_741_);
v___x_743_ = v_reuseFailAlloc_744_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
return v___x_743_;
}
}
}
}
else
{
lean_object* v_k_749_; lean_object* v_v_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_761_; 
v_k_749_ = lean_ctor_get(v_l_637_, 1);
v_v_750_ = lean_ctor_get(v_l_637_, 2);
v_isSharedCheck_761_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; lean_object* v_unused_763_; lean_object* v_unused_764_; 
v_unused_762_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_763_);
v_unused_764_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_764_);
v___x_752_ = v_l_637_;
v_isShared_753_ = v_isSharedCheck_761_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_v_750_);
lean_inc(v_k_749_);
lean_dec(v_l_637_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_761_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = lean_unsigned_to_nat(3u);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 3, v_r_730_);
lean_ctor_set(v___x_752_, 2, v_v_636_);
lean_ctor_set(v___x_752_, 1, v_k_635_);
lean_ctor_set(v___x_752_, 0, v___x_647_);
v___x_756_ = v___x_752_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_760_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_760_, 3, v_r_730_);
lean_ctor_set(v_reuseFailAlloc_760_, 4, v_r_730_);
v___x_756_ = v_reuseFailAlloc_760_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_758_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v___x_756_);
lean_ctor_set(v___x_640_, 3, v_l_729_);
lean_ctor_set(v___x_640_, 2, v_v_750_);
lean_ctor_set(v___x_640_, 1, v_k_749_);
lean_ctor_set(v___x_640_, 0, v___x_754_);
v___x_758_ = v___x_640_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_k_749_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_v_750_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_759_, 4, v___x_756_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
}
}
}
else
{
lean_object* v_r_765_; 
v_r_765_ = lean_ctor_get(v_l_637_, 4);
lean_inc(v_r_765_);
if (!lean_is_scalar(v_r_765_))
{
lean_object* v_k_766_; lean_object* v_v_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_790_; 
lean_inc(v_l_729_);
v_k_766_ = lean_ctor_get(v_l_637_, 1);
v_v_767_ = lean_ctor_get(v_l_637_, 2);
v_isSharedCheck_790_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_790_ == 0)
{
lean_object* v_unused_791_; lean_object* v_unused_792_; lean_object* v_unused_793_; 
v_unused_791_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_792_);
v_unused_793_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_793_);
v___x_769_ = v_l_637_;
v_isShared_770_ = v_isSharedCheck_790_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_v_767_);
lean_inc(v_k_766_);
lean_dec(v_l_637_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_790_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v_k_771_; lean_object* v_v_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_786_; 
v_k_771_ = lean_ctor_get(v_r_765_, 1);
v_v_772_ = lean_ctor_get(v_r_765_, 2);
v_isSharedCheck_786_ = !lean_is_exclusive(v_r_765_);
if (v_isSharedCheck_786_ == 0)
{
lean_object* v_unused_787_; lean_object* v_unused_788_; lean_object* v_unused_789_; 
v_unused_787_ = lean_ctor_get(v_r_765_, 4);
lean_dec(v_unused_787_);
v_unused_788_ = lean_ctor_get(v_r_765_, 3);
lean_dec(v_unused_788_);
v_unused_789_ = lean_ctor_get(v_r_765_, 0);
lean_dec(v_unused_789_);
v___x_774_ = v_r_765_;
v_isShared_775_ = v_isSharedCheck_786_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_v_772_);
lean_inc(v_k_771_);
lean_dec(v_r_765_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_786_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_776_; lean_object* v___x_778_; 
v___x_776_ = lean_unsigned_to_nat(3u);
if (v_isShared_775_ == 0)
{
lean_ctor_set(v___x_774_, 4, v_l_729_);
lean_ctor_set(v___x_774_, 3, v_l_729_);
lean_ctor_set(v___x_774_, 2, v_v_767_);
lean_ctor_set(v___x_774_, 1, v_k_766_);
lean_ctor_set(v___x_774_, 0, v___x_647_);
v___x_778_ = v___x_774_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_785_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_785_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_785_, 4, v_l_729_);
v___x_778_ = v_reuseFailAlloc_785_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___x_780_; 
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 4, v_l_729_);
lean_ctor_set(v___x_769_, 2, v_v_636_);
lean_ctor_set(v___x_769_, 1, v_k_635_);
lean_ctor_set(v___x_769_, 0, v___x_647_);
v___x_780_ = v___x_769_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v_l_729_);
v___x_780_ = v_reuseFailAlloc_784_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_782_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v___x_780_);
lean_ctor_set(v___x_640_, 3, v___x_778_);
lean_ctor_set(v___x_640_, 2, v_v_772_);
lean_ctor_set(v___x_640_, 1, v_k_771_);
lean_ctor_set(v___x_640_, 0, v___x_776_);
v___x_782_ = v___x_640_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_k_771_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_v_772_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v___x_780_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
}
}
else
{
lean_object* v___x_794_; lean_object* v___x_796_; 
v___x_794_ = lean_unsigned_to_nat(2u);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_r_765_);
lean_ctor_set(v___x_640_, 0, v___x_794_);
v___x_796_ = v___x_640_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_797_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_797_, 3, v_l_637_);
lean_ctor_set(v_reuseFailAlloc_797_, 4, v_r_765_);
v___x_796_ = v_reuseFailAlloc_797_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
return v___x_796_;
}
}
}
}
else
{
lean_object* v___x_799_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_l_637_);
lean_ctor_set(v___x_640_, 0, v___x_647_);
v___x_799_ = v___x_640_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_800_, 3, v_l_637_);
lean_ctor_set(v_reuseFailAlloc_800_, 4, v_l_637_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
else
{
lean_del_object(v___x_640_);
lean_dec(v_v_636_);
lean_dec(v_k_635_);
if (!lean_is_scalar(v_l_637_))
{
if (!lean_is_scalar(v_r_638_))
{
lean_object* v_size_801_; lean_object* v_k_802_; lean_object* v_v_803_; lean_object* v_l_804_; lean_object* v_r_805_; lean_object* v_size_806_; lean_object* v_k_807_; lean_object* v_v_808_; lean_object* v_l_809_; lean_object* v_r_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v_size_801_ = lean_ctor_get(v_l_637_, 0);
v_k_802_ = lean_ctor_get(v_l_637_, 1);
v_v_803_ = lean_ctor_get(v_l_637_, 2);
v_l_804_ = lean_ctor_get(v_l_637_, 3);
v_r_805_ = lean_ctor_get(v_l_637_, 4);
lean_inc(v_r_805_);
v_size_806_ = lean_ctor_get(v_r_638_, 0);
v_k_807_ = lean_ctor_get(v_r_638_, 1);
v_v_808_ = lean_ctor_get(v_r_638_, 2);
v_l_809_ = lean_ctor_get(v_r_638_, 3);
lean_inc(v_l_809_);
v_r_810_ = lean_ctor_get(v_r_638_, 4);
v___x_811_ = lean_unsigned_to_nat(1u);
v___x_812_ = lean_nat_dec_lt(v_size_801_, v_size_806_);
if (v___x_812_ == 0)
{
lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_948_; 
lean_inc(v_l_804_);
lean_inc(v_v_803_);
lean_inc(v_k_802_);
v_isSharedCheck_948_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_948_ == 0)
{
lean_object* v_unused_949_; lean_object* v_unused_950_; lean_object* v_unused_951_; lean_object* v_unused_952_; lean_object* v_unused_953_; 
v_unused_949_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_949_);
v_unused_950_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_950_);
v_unused_951_ = lean_ctor_get(v_l_637_, 2);
lean_dec(v_unused_951_);
v_unused_952_ = lean_ctor_get(v_l_637_, 1);
lean_dec(v_unused_952_);
v_unused_953_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_953_);
v___x_814_ = v_l_637_;
v_isShared_815_ = v_isSharedCheck_948_;
goto v_resetjp_813_;
}
else
{
lean_dec(v_l_637_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_948_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_816_; lean_object* v_tree_817_; 
v___x_816_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_802_, v_v_803_, v_l_804_, v_r_805_);
v_tree_817_ = lean_ctor_get(v___x_816_, 2);
if (!lean_is_scalar(v_tree_817_))
{
lean_object* v_k_818_; lean_object* v_v_819_; lean_object* v_size_820_; lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v___x_823_; 
lean_inc_ref(v_tree_817_);
v_k_818_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_k_818_);
v_v_819_ = lean_ctor_get(v___x_816_, 1);
lean_inc(v_v_819_);
lean_dec_ref(v___x_816_);
v_size_820_ = lean_ctor_get(v_tree_817_, 0);
v___x_821_ = lean_unsigned_to_nat(3u);
v___x_822_ = lean_nat_mul(v___x_821_, v_size_820_);
v___x_823_ = lean_nat_dec_lt(v___x_822_, v_size_806_);
lean_dec(v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_827_; 
lean_dec(v_l_809_);
v___x_824_ = lean_nat_add(v___x_811_, v_size_820_);
v___x_825_ = lean_nat_add(v___x_824_, v_size_806_);
lean_dec(v___x_824_);
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v_r_638_);
lean_ctor_set(v___x_814_, 3, v_tree_817_);
lean_ctor_set(v___x_814_, 2, v_v_819_);
lean_ctor_set(v___x_814_, 1, v_k_818_);
lean_ctor_set(v___x_814_, 0, v___x_825_);
v___x_827_ = v___x_814_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v___x_825_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_k_818_);
lean_ctor_set(v_reuseFailAlloc_828_, 2, v_v_819_);
lean_ctor_set(v_reuseFailAlloc_828_, 3, v_tree_817_);
lean_ctor_set(v_reuseFailAlloc_828_, 4, v_r_638_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
else
{
lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_883_; 
lean_inc(v_r_810_);
lean_inc(v_v_808_);
lean_inc(v_k_807_);
lean_inc(v_size_806_);
v_isSharedCheck_883_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_883_ == 0)
{
lean_object* v_unused_884_; lean_object* v_unused_885_; lean_object* v_unused_886_; lean_object* v_unused_887_; lean_object* v_unused_888_; 
v_unused_884_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_885_);
v_unused_886_ = lean_ctor_get(v_r_638_, 2);
lean_dec(v_unused_886_);
v_unused_887_ = lean_ctor_get(v_r_638_, 1);
lean_dec(v_unused_887_);
v_unused_888_ = lean_ctor_get(v_r_638_, 0);
lean_dec(v_unused_888_);
v___x_830_ = v_r_638_;
v_isShared_831_ = v_isSharedCheck_883_;
goto v_resetjp_829_;
}
else
{
lean_dec(v_r_638_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_883_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v_size_832_; lean_object* v_k_833_; lean_object* v_v_834_; lean_object* v_l_835_; lean_object* v_r_836_; lean_object* v_size_837_; lean_object* v___x_838_; lean_object* v___x_839_; uint8_t v___x_840_; 
v_size_832_ = lean_ctor_get(v_l_809_, 0);
v_k_833_ = lean_ctor_get(v_l_809_, 1);
v_v_834_ = lean_ctor_get(v_l_809_, 2);
v_l_835_ = lean_ctor_get(v_l_809_, 3);
v_r_836_ = lean_ctor_get(v_l_809_, 4);
v_size_837_ = lean_ctor_get(v_r_810_, 0);
v___x_838_ = lean_unsigned_to_nat(2u);
v___x_839_ = lean_nat_mul(v___x_838_, v_size_837_);
v___x_840_ = lean_nat_dec_lt(v_size_832_, v___x_839_);
lean_dec(v___x_839_);
if (v___x_840_ == 0)
{
lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_868_; 
lean_inc(v_r_836_);
lean_inc(v_l_835_);
lean_inc(v_v_834_);
lean_inc(v_k_833_);
v_isSharedCheck_868_ = !lean_is_exclusive(v_l_809_);
if (v_isSharedCheck_868_ == 0)
{
lean_object* v_unused_869_; lean_object* v_unused_870_; lean_object* v_unused_871_; lean_object* v_unused_872_; lean_object* v_unused_873_; 
v_unused_869_ = lean_ctor_get(v_l_809_, 4);
lean_dec(v_unused_869_);
v_unused_870_ = lean_ctor_get(v_l_809_, 3);
lean_dec(v_unused_870_);
v_unused_871_ = lean_ctor_get(v_l_809_, 2);
lean_dec(v_unused_871_);
v_unused_872_ = lean_ctor_get(v_l_809_, 1);
lean_dec(v_unused_872_);
v_unused_873_ = lean_ctor_get(v_l_809_, 0);
lean_dec(v_unused_873_);
v___x_842_ = v_l_809_;
v_isShared_843_ = v_isSharedCheck_868_;
goto v_resetjp_841_;
}
else
{
lean_dec(v_l_809_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_868_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_858_; 
v___x_844_ = lean_nat_add(v___x_811_, v_size_820_);
v___x_845_ = lean_nat_add(v___x_844_, v_size_806_);
lean_dec(v_size_806_);
if (!lean_is_scalar(v_l_835_))
{
lean_object* v_size_866_; 
v_size_866_ = lean_ctor_get(v_l_835_, 0);
lean_inc(v_size_866_);
v___y_858_ = v_size_866_;
goto v___jp_857_;
}
else
{
lean_object* v___x_867_; 
v___x_867_ = lean_unsigned_to_nat(0u);
v___y_858_ = v___x_867_;
goto v___jp_857_;
}
v___jp_846_:
{
lean_object* v___x_850_; lean_object* v___x_852_; 
v___x_850_ = lean_nat_add(v___y_848_, v___y_849_);
lean_dec(v___y_849_);
lean_dec(v___y_848_);
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 4, v_r_810_);
lean_ctor_set(v___x_842_, 3, v_r_836_);
lean_ctor_set(v___x_842_, 2, v_v_808_);
lean_ctor_set(v___x_842_, 1, v_k_807_);
lean_ctor_set(v___x_842_, 0, v___x_850_);
v___x_852_ = v___x_842_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_850_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_k_807_);
lean_ctor_set(v_reuseFailAlloc_856_, 2, v_v_808_);
lean_ctor_set(v_reuseFailAlloc_856_, 3, v_r_836_);
lean_ctor_set(v_reuseFailAlloc_856_, 4, v_r_810_);
v___x_852_ = v_reuseFailAlloc_856_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
lean_object* v___x_854_; 
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 4, v___x_852_);
lean_ctor_set(v___x_830_, 3, v___y_847_);
lean_ctor_set(v___x_830_, 2, v_v_834_);
lean_ctor_set(v___x_830_, 1, v_k_833_);
lean_ctor_set(v___x_830_, 0, v___x_845_);
v___x_854_ = v___x_830_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_845_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v_k_833_);
lean_ctor_set(v_reuseFailAlloc_855_, 2, v_v_834_);
lean_ctor_set(v_reuseFailAlloc_855_, 3, v___y_847_);
lean_ctor_set(v_reuseFailAlloc_855_, 4, v___x_852_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
v___jp_857_:
{
lean_object* v___x_859_; lean_object* v___x_861_; 
v___x_859_ = lean_nat_add(v___x_844_, v___y_858_);
lean_dec(v___y_858_);
lean_dec(v___x_844_);
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v_l_835_);
lean_ctor_set(v___x_814_, 3, v_tree_817_);
lean_ctor_set(v___x_814_, 2, v_v_819_);
lean_ctor_set(v___x_814_, 1, v_k_818_);
lean_ctor_set(v___x_814_, 0, v___x_859_);
v___x_861_ = v___x_814_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_k_818_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v_v_819_);
lean_ctor_set(v_reuseFailAlloc_865_, 3, v_tree_817_);
lean_ctor_set(v_reuseFailAlloc_865_, 4, v_l_835_);
v___x_861_ = v_reuseFailAlloc_865_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
lean_object* v___x_862_; 
v___x_862_ = lean_nat_add(v___x_811_, v_size_837_);
if (!lean_is_scalar(v_r_836_))
{
lean_object* v_size_863_; 
v_size_863_ = lean_ctor_get(v_r_836_, 0);
lean_inc(v_size_863_);
v___y_847_ = v___x_861_;
v___y_848_ = v___x_862_;
v___y_849_ = v_size_863_;
goto v___jp_846_;
}
else
{
lean_object* v___x_864_; 
v___x_864_ = lean_unsigned_to_nat(0u);
v___y_847_ = v___x_861_;
v___y_848_ = v___x_862_;
v___y_849_ = v___x_864_;
goto v___jp_846_;
}
}
}
}
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_874_ = lean_nat_add(v___x_811_, v_size_820_);
v___x_875_ = lean_nat_add(v___x_874_, v_size_806_);
lean_dec(v_size_806_);
v___x_876_ = lean_nat_add(v___x_874_, v_size_832_);
lean_dec(v___x_874_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 4, v_l_809_);
lean_ctor_set(v___x_830_, 3, v_tree_817_);
lean_ctor_set(v___x_830_, 2, v_v_819_);
lean_ctor_set(v___x_830_, 1, v_k_818_);
lean_ctor_set(v___x_830_, 0, v___x_876_);
v___x_878_ = v___x_830_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_876_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_k_818_);
lean_ctor_set(v_reuseFailAlloc_882_, 2, v_v_819_);
lean_ctor_set(v_reuseFailAlloc_882_, 3, v_tree_817_);
lean_ctor_set(v_reuseFailAlloc_882_, 4, v_l_809_);
v___x_878_ = v_reuseFailAlloc_882_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
lean_object* v___x_880_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v_r_810_);
lean_ctor_set(v___x_814_, 3, v___x_878_);
lean_ctor_set(v___x_814_, 2, v_v_808_);
lean_ctor_set(v___x_814_, 1, v_k_807_);
lean_ctor_set(v___x_814_, 0, v___x_875_);
v___x_880_ = v___x_814_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_875_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_k_807_);
lean_ctor_set(v_reuseFailAlloc_881_, 2, v_v_808_);
lean_ctor_set(v_reuseFailAlloc_881_, 3, v___x_878_);
lean_ctor_set(v_reuseFailAlloc_881_, 4, v_r_810_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
return v___x_880_;
}
}
}
}
}
}
else
{
lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_942_; 
lean_inc(v_r_810_);
lean_inc(v_v_808_);
lean_inc(v_k_807_);
lean_inc(v_size_806_);
v_isSharedCheck_942_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_942_ == 0)
{
lean_object* v_unused_943_; lean_object* v_unused_944_; lean_object* v_unused_945_; lean_object* v_unused_946_; lean_object* v_unused_947_; 
v_unused_943_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_943_);
v_unused_944_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_944_);
v_unused_945_ = lean_ctor_get(v_r_638_, 2);
lean_dec(v_unused_945_);
v_unused_946_ = lean_ctor_get(v_r_638_, 1);
lean_dec(v_unused_946_);
v_unused_947_ = lean_ctor_get(v_r_638_, 0);
lean_dec(v_unused_947_);
v___x_890_ = v_r_638_;
v_isShared_891_ = v_isSharedCheck_942_;
goto v_resetjp_889_;
}
else
{
lean_dec(v_r_638_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_942_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
if (!lean_is_scalar(v_l_809_))
{
if (!lean_is_scalar(v_r_810_))
{
lean_object* v_k_892_; lean_object* v_v_893_; lean_object* v_size_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_898_; 
lean_inc(v_tree_817_);
v_k_892_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_k_892_);
v_v_893_ = lean_ctor_get(v___x_816_, 1);
lean_inc(v_v_893_);
lean_dec_ref(v___x_816_);
v_size_894_ = lean_ctor_get(v_l_809_, 0);
v___x_895_ = lean_nat_add(v___x_811_, v_size_806_);
lean_dec(v_size_806_);
v___x_896_ = lean_nat_add(v___x_811_, v_size_894_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 4, v_l_809_);
lean_ctor_set(v___x_890_, 3, v_tree_817_);
lean_ctor_set(v___x_890_, 2, v_v_893_);
lean_ctor_set(v___x_890_, 1, v_k_892_);
lean_ctor_set(v___x_890_, 0, v___x_896_);
v___x_898_ = v___x_890_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_896_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v_k_892_);
lean_ctor_set(v_reuseFailAlloc_902_, 2, v_v_893_);
lean_ctor_set(v_reuseFailAlloc_902_, 3, v_tree_817_);
lean_ctor_set(v_reuseFailAlloc_902_, 4, v_l_809_);
v___x_898_ = v_reuseFailAlloc_902_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_900_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v_r_810_);
lean_ctor_set(v___x_814_, 3, v___x_898_);
lean_ctor_set(v___x_814_, 2, v_v_808_);
lean_ctor_set(v___x_814_, 1, v_k_807_);
lean_ctor_set(v___x_814_, 0, v___x_895_);
v___x_900_ = v___x_814_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v___x_895_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_k_807_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v_v_808_);
lean_ctor_set(v_reuseFailAlloc_901_, 3, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_901_, 4, v_r_810_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
else
{
lean_object* v_k_903_; lean_object* v_v_904_; lean_object* v_k_905_; lean_object* v_v_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_920_; 
lean_dec(v_size_806_);
v_k_903_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_k_903_);
v_v_904_ = lean_ctor_get(v___x_816_, 1);
lean_inc(v_v_904_);
lean_dec_ref(v___x_816_);
v_k_905_ = lean_ctor_get(v_l_809_, 1);
v_v_906_ = lean_ctor_get(v_l_809_, 2);
v_isSharedCheck_920_ = !lean_is_exclusive(v_l_809_);
if (v_isSharedCheck_920_ == 0)
{
lean_object* v_unused_921_; lean_object* v_unused_922_; lean_object* v_unused_923_; 
v_unused_921_ = lean_ctor_get(v_l_809_, 4);
lean_dec(v_unused_921_);
v_unused_922_ = lean_ctor_get(v_l_809_, 3);
lean_dec(v_unused_922_);
v_unused_923_ = lean_ctor_get(v_l_809_, 0);
lean_dec(v_unused_923_);
v___x_908_ = v_l_809_;
v_isShared_909_ = v_isSharedCheck_920_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_v_906_);
lean_inc(v_k_905_);
lean_dec(v_l_809_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_920_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_910_; lean_object* v___x_912_; 
v___x_910_ = lean_unsigned_to_nat(3u);
if (v_isShared_909_ == 0)
{
lean_ctor_set(v___x_908_, 4, v_r_810_);
lean_ctor_set(v___x_908_, 3, v_r_810_);
lean_ctor_set(v___x_908_, 2, v_v_904_);
lean_ctor_set(v___x_908_, 1, v_k_903_);
lean_ctor_set(v___x_908_, 0, v___x_811_);
v___x_912_ = v___x_908_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_k_903_);
lean_ctor_set(v_reuseFailAlloc_919_, 2, v_v_904_);
lean_ctor_set(v_reuseFailAlloc_919_, 3, v_r_810_);
lean_ctor_set(v_reuseFailAlloc_919_, 4, v_r_810_);
v___x_912_ = v_reuseFailAlloc_919_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
lean_object* v___x_914_; 
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 3, v_r_810_);
lean_ctor_set(v___x_890_, 0, v___x_811_);
v___x_914_ = v___x_890_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_k_807_);
lean_ctor_set(v_reuseFailAlloc_918_, 2, v_v_808_);
lean_ctor_set(v_reuseFailAlloc_918_, 3, v_r_810_);
lean_ctor_set(v_reuseFailAlloc_918_, 4, v_r_810_);
v___x_914_ = v_reuseFailAlloc_918_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v___x_914_);
lean_ctor_set(v___x_814_, 3, v___x_912_);
lean_ctor_set(v___x_814_, 2, v_v_906_);
lean_ctor_set(v___x_814_, 1, v_k_905_);
lean_ctor_set(v___x_814_, 0, v___x_910_);
v___x_916_ = v___x_814_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_910_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_917_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_917_, 3, v___x_912_);
lean_ctor_set(v_reuseFailAlloc_917_, 4, v___x_914_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_810_))
{
lean_object* v_k_924_; lean_object* v_v_925_; lean_object* v___x_926_; lean_object* v___x_928_; 
lean_dec(v_size_806_);
v_k_924_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_k_924_);
v_v_925_ = lean_ctor_get(v___x_816_, 1);
lean_inc(v_v_925_);
lean_dec_ref(v___x_816_);
v___x_926_ = lean_unsigned_to_nat(3u);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 4, v_l_809_);
lean_ctor_set(v___x_890_, 2, v_v_925_);
lean_ctor_set(v___x_890_, 1, v_k_924_);
lean_ctor_set(v___x_890_, 0, v___x_811_);
v___x_928_ = v___x_890_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_k_924_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_v_925_);
lean_ctor_set(v_reuseFailAlloc_932_, 3, v_l_809_);
lean_ctor_set(v_reuseFailAlloc_932_, 4, v_l_809_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v_r_810_);
lean_ctor_set(v___x_814_, 3, v___x_928_);
lean_ctor_set(v___x_814_, 2, v_v_808_);
lean_ctor_set(v___x_814_, 1, v_k_807_);
lean_ctor_set(v___x_814_, 0, v___x_926_);
v___x_930_ = v___x_814_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_k_807_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v_v_808_);
lean_ctor_set(v_reuseFailAlloc_931_, 3, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_931_, 4, v_r_810_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
else
{
lean_object* v_k_933_; lean_object* v_v_934_; lean_object* v___x_936_; 
v_k_933_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_k_933_);
v_v_934_ = lean_ctor_get(v___x_816_, 1);
lean_inc(v_v_934_);
lean_dec_ref(v___x_816_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 3, v_r_810_);
v___x_936_ = v___x_890_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_size_806_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_k_807_);
lean_ctor_set(v_reuseFailAlloc_941_, 2, v_v_808_);
lean_ctor_set(v_reuseFailAlloc_941_, 3, v_r_810_);
lean_ctor_set(v_reuseFailAlloc_941_, 4, v_r_810_);
v___x_936_ = v_reuseFailAlloc_941_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_937_ = lean_unsigned_to_nat(2u);
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v___x_936_);
lean_ctor_set(v___x_814_, 3, v_r_810_);
lean_ctor_set(v___x_814_, 2, v_v_934_);
lean_ctor_set(v___x_814_, 1, v_k_933_);
lean_ctor_set(v___x_814_, 0, v___x_937_);
v___x_939_ = v___x_814_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_937_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v_k_933_);
lean_ctor_set(v_reuseFailAlloc_940_, 2, v_v_934_);
lean_ctor_set(v_reuseFailAlloc_940_, 3, v_r_810_);
lean_ctor_set(v_reuseFailAlloc_940_, 4, v___x_936_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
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
lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_1097_; 
lean_inc(v_r_810_);
lean_inc(v_v_808_);
lean_inc(v_k_807_);
v_isSharedCheck_1097_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; lean_object* v_unused_1099_; lean_object* v_unused_1100_; lean_object* v_unused_1101_; lean_object* v_unused_1102_; 
v_unused_1098_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_1098_);
v_unused_1099_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_1099_);
v_unused_1100_ = lean_ctor_get(v_r_638_, 2);
lean_dec(v_unused_1100_);
v_unused_1101_ = lean_ctor_get(v_r_638_, 1);
lean_dec(v_unused_1101_);
v_unused_1102_ = lean_ctor_get(v_r_638_, 0);
lean_dec(v_unused_1102_);
v___x_955_ = v_r_638_;
v_isShared_956_ = v_isSharedCheck_1097_;
goto v_resetjp_954_;
}
else
{
lean_dec(v_r_638_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_1097_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_957_; lean_object* v_tree_958_; 
v___x_957_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_807_, v_v_808_, v_l_809_, v_r_810_);
v_tree_958_ = lean_ctor_get(v___x_957_, 2);
if (!lean_is_scalar(v_tree_958_))
{
lean_object* v_k_959_; lean_object* v_v_960_; lean_object* v_size_961_; lean_object* v___x_962_; lean_object* v___x_963_; uint8_t v___x_964_; 
lean_inc_ref(v_tree_958_);
v_k_959_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_k_959_);
v_v_960_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_v_960_);
lean_dec_ref(v___x_957_);
v_size_961_ = lean_ctor_get(v_tree_958_, 0);
v___x_962_ = lean_unsigned_to_nat(3u);
v___x_963_ = lean_nat_mul(v___x_962_, v_size_961_);
v___x_964_ = lean_nat_dec_lt(v___x_963_, v_size_801_);
lean_dec(v___x_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_968_; 
lean_dec(v_r_805_);
v___x_965_ = lean_nat_add(v___x_811_, v_size_801_);
v___x_966_ = lean_nat_add(v___x_965_, v_size_961_);
lean_dec(v___x_965_);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v_tree_958_);
lean_ctor_set(v___x_955_, 3, v_l_637_);
lean_ctor_set(v___x_955_, 2, v_v_960_);
lean_ctor_set(v___x_955_, 1, v_k_959_);
lean_ctor_set(v___x_955_, 0, v___x_966_);
v___x_968_ = v___x_955_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_966_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_k_959_);
lean_ctor_set(v_reuseFailAlloc_969_, 2, v_v_960_);
lean_ctor_set(v_reuseFailAlloc_969_, 3, v_l_637_);
lean_ctor_set(v_reuseFailAlloc_969_, 4, v_tree_958_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
else
{
lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_1026_; 
lean_inc(v_l_804_);
lean_inc(v_v_803_);
lean_inc(v_k_802_);
lean_inc(v_size_801_);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_1026_ == 0)
{
lean_object* v_unused_1027_; lean_object* v_unused_1028_; lean_object* v_unused_1029_; lean_object* v_unused_1030_; lean_object* v_unused_1031_; 
v_unused_1027_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_1027_);
v_unused_1028_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_1028_);
v_unused_1029_ = lean_ctor_get(v_l_637_, 2);
lean_dec(v_unused_1029_);
v_unused_1030_ = lean_ctor_get(v_l_637_, 1);
lean_dec(v_unused_1030_);
v_unused_1031_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_1031_);
v___x_971_ = v_l_637_;
v_isShared_972_ = v_isSharedCheck_1026_;
goto v_resetjp_970_;
}
else
{
lean_dec(v_l_637_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_1026_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v_size_973_; lean_object* v_size_974_; lean_object* v_k_975_; lean_object* v_v_976_; lean_object* v_l_977_; lean_object* v_r_978_; lean_object* v___x_979_; lean_object* v___x_980_; uint8_t v___x_981_; 
v_size_973_ = lean_ctor_get(v_l_804_, 0);
v_size_974_ = lean_ctor_get(v_r_805_, 0);
v_k_975_ = lean_ctor_get(v_r_805_, 1);
v_v_976_ = lean_ctor_get(v_r_805_, 2);
v_l_977_ = lean_ctor_get(v_r_805_, 3);
v_r_978_ = lean_ctor_get(v_r_805_, 4);
v___x_979_ = lean_unsigned_to_nat(2u);
v___x_980_ = lean_nat_mul(v___x_979_, v_size_973_);
v___x_981_ = lean_nat_dec_lt(v_size_974_, v___x_980_);
lean_dec(v___x_980_);
if (v___x_981_ == 0)
{
lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_1010_; 
lean_inc(v_r_978_);
lean_inc(v_l_977_);
lean_inc(v_v_976_);
lean_inc(v_k_975_);
v_isSharedCheck_1010_ = !lean_is_exclusive(v_r_805_);
if (v_isSharedCheck_1010_ == 0)
{
lean_object* v_unused_1011_; lean_object* v_unused_1012_; lean_object* v_unused_1013_; lean_object* v_unused_1014_; lean_object* v_unused_1015_; 
v_unused_1011_ = lean_ctor_get(v_r_805_, 4);
lean_dec(v_unused_1011_);
v_unused_1012_ = lean_ctor_get(v_r_805_, 3);
lean_dec(v_unused_1012_);
v_unused_1013_ = lean_ctor_get(v_r_805_, 2);
lean_dec(v_unused_1013_);
v_unused_1014_ = lean_ctor_get(v_r_805_, 1);
lean_dec(v_unused_1014_);
v_unused_1015_ = lean_ctor_get(v_r_805_, 0);
lean_dec(v_unused_1015_);
v___x_983_ = v_r_805_;
v_isShared_984_ = v_isSharedCheck_1010_;
goto v_resetjp_982_;
}
else
{
lean_dec(v_r_805_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_1010_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___y_990_; lean_object* v___x_998_; lean_object* v___y_1000_; 
v___x_985_ = lean_nat_add(v___x_811_, v_size_801_);
lean_dec(v_size_801_);
v___x_986_ = lean_nat_add(v___x_985_, v_size_961_);
lean_dec(v___x_985_);
v___x_998_ = lean_nat_add(v___x_811_, v_size_973_);
if (!lean_is_scalar(v_l_977_))
{
lean_object* v_size_1008_; 
v_size_1008_ = lean_ctor_get(v_l_977_, 0);
lean_inc(v_size_1008_);
v___y_1000_ = v_size_1008_;
goto v___jp_999_;
}
else
{
lean_object* v___x_1009_; 
v___x_1009_ = lean_unsigned_to_nat(0u);
v___y_1000_ = v___x_1009_;
goto v___jp_999_;
}
v___jp_987_:
{
lean_object* v___x_991_; lean_object* v___x_993_; 
v___x_991_ = lean_nat_add(v___y_989_, v___y_990_);
lean_dec(v___y_990_);
lean_dec(v___y_989_);
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 4, v_tree_958_);
lean_ctor_set(v___x_983_, 3, v_r_978_);
lean_ctor_set(v___x_983_, 2, v_v_960_);
lean_ctor_set(v___x_983_, 1, v_k_959_);
lean_ctor_set(v___x_983_, 0, v___x_991_);
v___x_993_ = v___x_983_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_991_);
lean_ctor_set(v_reuseFailAlloc_997_, 1, v_k_959_);
lean_ctor_set(v_reuseFailAlloc_997_, 2, v_v_960_);
lean_ctor_set(v_reuseFailAlloc_997_, 3, v_r_978_);
lean_ctor_set(v_reuseFailAlloc_997_, 4, v_tree_958_);
v___x_993_ = v_reuseFailAlloc_997_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
lean_object* v___x_995_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v___x_993_);
lean_ctor_set(v___x_955_, 3, v___y_988_);
lean_ctor_set(v___x_955_, 2, v_v_976_);
lean_ctor_set(v___x_955_, 1, v_k_975_);
lean_ctor_set(v___x_955_, 0, v___x_986_);
v___x_995_ = v___x_955_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v_k_975_);
lean_ctor_set(v_reuseFailAlloc_996_, 2, v_v_976_);
lean_ctor_set(v_reuseFailAlloc_996_, 3, v___y_988_);
lean_ctor_set(v_reuseFailAlloc_996_, 4, v___x_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
v___jp_999_:
{
lean_object* v___x_1001_; lean_object* v___x_1003_; 
v___x_1001_ = lean_nat_add(v___x_998_, v___y_1000_);
lean_dec(v___y_1000_);
lean_dec(v___x_998_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 4, v_l_977_);
lean_ctor_set(v___x_971_, 0, v___x_1001_);
v___x_1003_ = v___x_971_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1001_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_k_802_);
lean_ctor_set(v_reuseFailAlloc_1007_, 2, v_v_803_);
lean_ctor_set(v_reuseFailAlloc_1007_, 3, v_l_804_);
lean_ctor_set(v_reuseFailAlloc_1007_, 4, v_l_977_);
v___x_1003_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_nat_add(v___x_811_, v_size_961_);
if (!lean_is_scalar(v_r_978_))
{
lean_object* v_size_1005_; 
v_size_1005_ = lean_ctor_get(v_r_978_, 0);
lean_inc(v_size_1005_);
v___y_988_ = v___x_1003_;
v___y_989_ = v___x_1004_;
v___y_990_ = v_size_1005_;
goto v___jp_987_;
}
else
{
lean_object* v___x_1006_; 
v___x_1006_ = lean_unsigned_to_nat(0u);
v___y_988_ = v___x_1003_;
v___y_989_ = v___x_1004_;
v___y_990_ = v___x_1006_;
goto v___jp_987_;
}
}
}
}
}
else
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1016_ = lean_nat_add(v___x_811_, v_size_801_);
lean_dec(v_size_801_);
v___x_1017_ = lean_nat_add(v___x_1016_, v_size_961_);
lean_dec(v___x_1016_);
v___x_1018_ = lean_nat_add(v___x_811_, v_size_961_);
v___x_1019_ = lean_nat_add(v___x_1018_, v_size_974_);
lean_dec(v___x_1018_);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v_tree_958_);
lean_ctor_set(v___x_955_, 3, v_r_805_);
lean_ctor_set(v___x_955_, 2, v_v_960_);
lean_ctor_set(v___x_955_, 1, v_k_959_);
lean_ctor_set(v___x_955_, 0, v___x_1019_);
v___x_1021_ = v___x_955_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v___x_1019_);
lean_ctor_set(v_reuseFailAlloc_1025_, 1, v_k_959_);
lean_ctor_set(v_reuseFailAlloc_1025_, 2, v_v_960_);
lean_ctor_set(v_reuseFailAlloc_1025_, 3, v_r_805_);
lean_ctor_set(v_reuseFailAlloc_1025_, 4, v_tree_958_);
v___x_1021_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1023_; 
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 4, v___x_1021_);
lean_ctor_set(v___x_971_, 0, v___x_1017_);
v___x_1023_ = v___x_971_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1017_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_k_802_);
lean_ctor_set(v_reuseFailAlloc_1024_, 2, v_v_803_);
lean_ctor_set(v_reuseFailAlloc_1024_, 3, v_l_804_);
lean_ctor_set(v_reuseFailAlloc_1024_, 4, v___x_1021_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_804_))
{
lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1055_; 
lean_inc_ref(v_l_804_);
lean_inc(v_v_803_);
lean_inc(v_k_802_);
lean_inc(v_size_801_);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_1055_ == 0)
{
lean_object* v_unused_1056_; lean_object* v_unused_1057_; lean_object* v_unused_1058_; lean_object* v_unused_1059_; lean_object* v_unused_1060_; 
v_unused_1056_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_1056_);
v_unused_1057_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_1057_);
v_unused_1058_ = lean_ctor_get(v_l_637_, 2);
lean_dec(v_unused_1058_);
v_unused_1059_ = lean_ctor_get(v_l_637_, 1);
lean_dec(v_unused_1059_);
v_unused_1060_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_1060_);
v___x_1033_ = v_l_637_;
v_isShared_1034_ = v_isSharedCheck_1055_;
goto v_resetjp_1032_;
}
else
{
lean_dec(v_l_637_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1055_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
if (!lean_is_scalar(v_r_805_))
{
lean_object* v_k_1035_; lean_object* v_v_1036_; lean_object* v_size_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1041_; 
lean_inc(v_tree_958_);
v_k_1035_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_k_1035_);
v_v_1036_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_v_1036_);
lean_dec_ref(v___x_957_);
v_size_1037_ = lean_ctor_get(v_r_805_, 0);
v___x_1038_ = lean_nat_add(v___x_811_, v_size_801_);
lean_dec(v_size_801_);
v___x_1039_ = lean_nat_add(v___x_811_, v_size_1037_);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v_tree_958_);
lean_ctor_set(v___x_955_, 3, v_r_805_);
lean_ctor_set(v___x_955_, 2, v_v_1036_);
lean_ctor_set(v___x_955_, 1, v_k_1035_);
lean_ctor_set(v___x_955_, 0, v___x_1039_);
v___x_1041_ = v___x_955_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1039_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v_k_1035_);
lean_ctor_set(v_reuseFailAlloc_1045_, 2, v_v_1036_);
lean_ctor_set(v_reuseFailAlloc_1045_, 3, v_r_805_);
lean_ctor_set(v_reuseFailAlloc_1045_, 4, v_tree_958_);
v___x_1041_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
lean_object* v___x_1043_; 
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 4, v___x_1041_);
lean_ctor_set(v___x_1033_, 0, v___x_1038_);
v___x_1043_ = v___x_1033_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1038_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_k_802_);
lean_ctor_set(v_reuseFailAlloc_1044_, 2, v_v_803_);
lean_ctor_set(v_reuseFailAlloc_1044_, 3, v_l_804_);
lean_ctor_set(v_reuseFailAlloc_1044_, 4, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
else
{
lean_object* v_k_1046_; lean_object* v_v_1047_; lean_object* v___x_1048_; lean_object* v___x_1050_; 
lean_dec(v_size_801_);
v_k_1046_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_k_1046_);
v_v_1047_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_v_1047_);
lean_dec_ref(v___x_957_);
v___x_1048_ = lean_unsigned_to_nat(3u);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v_r_805_);
lean_ctor_set(v___x_955_, 3, v_r_805_);
lean_ctor_set(v___x_955_, 2, v_v_1047_);
lean_ctor_set(v___x_955_, 1, v_k_1046_);
lean_ctor_set(v___x_955_, 0, v___x_811_);
v___x_1050_ = v___x_955_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_k_1046_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v_v_1047_);
lean_ctor_set(v_reuseFailAlloc_1054_, 3, v_r_805_);
lean_ctor_set(v_reuseFailAlloc_1054_, 4, v_r_805_);
v___x_1050_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 4, v___x_1050_);
lean_ctor_set(v___x_1033_, 0, v___x_1048_);
v___x_1052_ = v___x_1033_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1048_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_k_802_);
lean_ctor_set(v_reuseFailAlloc_1053_, 2, v_v_803_);
lean_ctor_set(v_reuseFailAlloc_1053_, 3, v_l_804_);
lean_ctor_set(v_reuseFailAlloc_1053_, 4, v___x_1050_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
return v___x_1052_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_805_))
{
lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1085_; 
lean_inc(v_l_804_);
lean_inc(v_v_803_);
lean_inc(v_k_802_);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_l_637_);
if (v_isSharedCheck_1085_ == 0)
{
lean_object* v_unused_1086_; lean_object* v_unused_1087_; lean_object* v_unused_1088_; lean_object* v_unused_1089_; lean_object* v_unused_1090_; 
v_unused_1086_ = lean_ctor_get(v_l_637_, 4);
lean_dec(v_unused_1086_);
v_unused_1087_ = lean_ctor_get(v_l_637_, 3);
lean_dec(v_unused_1087_);
v_unused_1088_ = lean_ctor_get(v_l_637_, 2);
lean_dec(v_unused_1088_);
v_unused_1089_ = lean_ctor_get(v_l_637_, 1);
lean_dec(v_unused_1089_);
v_unused_1090_ = lean_ctor_get(v_l_637_, 0);
lean_dec(v_unused_1090_);
v___x_1062_ = v_l_637_;
v_isShared_1063_ = v_isSharedCheck_1085_;
goto v_resetjp_1061_;
}
else
{
lean_dec(v_l_637_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1085_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v_k_1064_; lean_object* v_v_1065_; lean_object* v_k_1066_; lean_object* v_v_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1081_; 
v_k_1064_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_k_1064_);
v_v_1065_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_v_1065_);
lean_dec_ref(v___x_957_);
v_k_1066_ = lean_ctor_get(v_r_805_, 1);
v_v_1067_ = lean_ctor_get(v_r_805_, 2);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_r_805_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; lean_object* v_unused_1083_; lean_object* v_unused_1084_; 
v_unused_1082_ = lean_ctor_get(v_r_805_, 4);
lean_dec(v_unused_1082_);
v_unused_1083_ = lean_ctor_get(v_r_805_, 3);
lean_dec(v_unused_1083_);
v_unused_1084_ = lean_ctor_get(v_r_805_, 0);
lean_dec(v_unused_1084_);
v___x_1069_ = v_r_805_;
v_isShared_1070_ = v_isSharedCheck_1081_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_v_1067_);
lean_inc(v_k_1066_);
lean_dec(v_r_805_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1081_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1071_; lean_object* v___x_1073_; 
v___x_1071_ = lean_unsigned_to_nat(3u);
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 4, v_l_804_);
lean_ctor_set(v___x_1069_, 3, v_l_804_);
lean_ctor_set(v___x_1069_, 2, v_v_803_);
lean_ctor_set(v___x_1069_, 1, v_k_802_);
lean_ctor_set(v___x_1069_, 0, v___x_811_);
v___x_1073_ = v___x_1069_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_1080_, 1, v_k_802_);
lean_ctor_set(v_reuseFailAlloc_1080_, 2, v_v_803_);
lean_ctor_set(v_reuseFailAlloc_1080_, 3, v_l_804_);
lean_ctor_set(v_reuseFailAlloc_1080_, 4, v_l_804_);
v___x_1073_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
lean_object* v___x_1075_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v_l_804_);
lean_ctor_set(v___x_955_, 3, v_l_804_);
lean_ctor_set(v___x_955_, 2, v_v_1065_);
lean_ctor_set(v___x_955_, 1, v_k_1064_);
lean_ctor_set(v___x_955_, 0, v___x_811_);
v___x_1075_ = v___x_955_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_k_1064_);
lean_ctor_set(v_reuseFailAlloc_1079_, 2, v_v_1065_);
lean_ctor_set(v_reuseFailAlloc_1079_, 3, v_l_804_);
lean_ctor_set(v_reuseFailAlloc_1079_, 4, v_l_804_);
v___x_1075_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1077_; 
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 4, v___x_1075_);
lean_ctor_set(v___x_1062_, 3, v___x_1073_);
lean_ctor_set(v___x_1062_, 2, v_v_1067_);
lean_ctor_set(v___x_1062_, 1, v_k_1066_);
lean_ctor_set(v___x_1062_, 0, v___x_1071_);
v___x_1077_ = v___x_1062_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_1071_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_k_1066_);
lean_ctor_set(v_reuseFailAlloc_1078_, 2, v_v_1067_);
lean_ctor_set(v_reuseFailAlloc_1078_, 3, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1078_, 4, v___x_1075_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
}
}
}
else
{
lean_object* v_k_1091_; lean_object* v_v_1092_; lean_object* v___x_1093_; lean_object* v___x_1095_; 
v_k_1091_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_k_1091_);
v_v_1092_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_v_1092_);
lean_dec_ref(v___x_957_);
v___x_1093_ = lean_unsigned_to_nat(2u);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 4, v_r_805_);
lean_ctor_set(v___x_955_, 3, v_l_637_);
lean_ctor_set(v___x_955_, 2, v_v_1092_);
lean_ctor_set(v___x_955_, 1, v_k_1091_);
lean_ctor_set(v___x_955_, 0, v___x_1093_);
v___x_1095_ = v___x_955_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1093_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v_k_1091_);
lean_ctor_set(v_reuseFailAlloc_1096_, 2, v_v_1092_);
lean_ctor_set(v_reuseFailAlloc_1096_, 3, v_l_637_);
lean_ctor_set(v_reuseFailAlloc_1096_, 4, v_r_805_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
}
}
}
}
else
{
return v_l_637_;
}
}
else
{
return v_r_638_;
}
}
}
else
{
lean_object* v_impl_1103_; lean_object* v___x_1104_; 
v_impl_1103_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(v_k_633_, v_l_637_);
v___x_1104_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1103_))
{
if (!lean_is_scalar(v_r_638_))
{
lean_object* v_size_1105_; lean_object* v_size_1106_; lean_object* v_k_1107_; lean_object* v_v_1108_; lean_object* v_l_1109_; lean_object* v_r_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v_size_1105_ = lean_ctor_get(v_impl_1103_, 0);
v_size_1106_ = lean_ctor_get(v_r_638_, 0);
v_k_1107_ = lean_ctor_get(v_r_638_, 1);
v_v_1108_ = lean_ctor_get(v_r_638_, 2);
v_l_1109_ = lean_ctor_get(v_r_638_, 3);
lean_inc(v_l_1109_);
v_r_1110_ = lean_ctor_get(v_r_638_, 4);
v___x_1111_ = lean_unsigned_to_nat(3u);
v___x_1112_ = lean_nat_mul(v___x_1111_, v_size_1105_);
v___x_1113_ = lean_nat_dec_lt(v___x_1112_, v_size_1106_);
lean_dec(v___x_1112_);
if (v___x_1113_ == 0)
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1117_; 
lean_dec(v_l_1109_);
v___x_1114_ = lean_nat_add(v___x_1104_, v_size_1105_);
v___x_1115_ = lean_nat_add(v___x_1114_, v_size_1106_);
lean_dec(v___x_1114_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 3, v_impl_1103_);
lean_ctor_set(v___x_640_, 0, v___x_1115_);
v___x_1117_ = v___x_640_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v___x_1115_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1118_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1118_, 3, v_impl_1103_);
lean_ctor_set(v_reuseFailAlloc_1118_, 4, v_r_638_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
else
{
lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1173_; 
lean_inc(v_r_1110_);
lean_inc(v_v_1108_);
lean_inc(v_k_1107_);
lean_inc(v_size_1106_);
v_isSharedCheck_1173_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_1173_ == 0)
{
lean_object* v_unused_1174_; lean_object* v_unused_1175_; lean_object* v_unused_1176_; lean_object* v_unused_1177_; lean_object* v_unused_1178_; 
v_unused_1174_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_1174_);
v_unused_1175_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_1175_);
v_unused_1176_ = lean_ctor_get(v_r_638_, 2);
lean_dec(v_unused_1176_);
v_unused_1177_ = lean_ctor_get(v_r_638_, 1);
lean_dec(v_unused_1177_);
v_unused_1178_ = lean_ctor_get(v_r_638_, 0);
lean_dec(v_unused_1178_);
v___x_1120_ = v_r_638_;
v_isShared_1121_ = v_isSharedCheck_1173_;
goto v_resetjp_1119_;
}
else
{
lean_dec(v_r_638_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1173_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v_size_1122_; lean_object* v_k_1123_; lean_object* v_v_1124_; lean_object* v_l_1125_; lean_object* v_r_1126_; lean_object* v_size_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; 
v_size_1122_ = lean_ctor_get(v_l_1109_, 0);
v_k_1123_ = lean_ctor_get(v_l_1109_, 1);
v_v_1124_ = lean_ctor_get(v_l_1109_, 2);
v_l_1125_ = lean_ctor_get(v_l_1109_, 3);
v_r_1126_ = lean_ctor_get(v_l_1109_, 4);
v_size_1127_ = lean_ctor_get(v_r_1110_, 0);
v___x_1128_ = lean_unsigned_to_nat(2u);
v___x_1129_ = lean_nat_mul(v___x_1128_, v_size_1127_);
v___x_1130_ = lean_nat_dec_lt(v_size_1122_, v___x_1129_);
lean_dec(v___x_1129_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1158_; 
lean_inc(v_r_1126_);
lean_inc(v_l_1125_);
lean_inc(v_v_1124_);
lean_inc(v_k_1123_);
v_isSharedCheck_1158_ = !lean_is_exclusive(v_l_1109_);
if (v_isSharedCheck_1158_ == 0)
{
lean_object* v_unused_1159_; lean_object* v_unused_1160_; lean_object* v_unused_1161_; lean_object* v_unused_1162_; lean_object* v_unused_1163_; 
v_unused_1159_ = lean_ctor_get(v_l_1109_, 4);
lean_dec(v_unused_1159_);
v_unused_1160_ = lean_ctor_get(v_l_1109_, 3);
lean_dec(v_unused_1160_);
v_unused_1161_ = lean_ctor_get(v_l_1109_, 2);
lean_dec(v_unused_1161_);
v_unused_1162_ = lean_ctor_get(v_l_1109_, 1);
lean_dec(v_unused_1162_);
v_unused_1163_ = lean_ctor_get(v_l_1109_, 0);
lean_dec(v_unused_1163_);
v___x_1132_ = v_l_1109_;
v_isShared_1133_ = v_isSharedCheck_1158_;
goto v_resetjp_1131_;
}
else
{
lean_dec(v_l_1109_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1158_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1148_; 
v___x_1134_ = lean_nat_add(v___x_1104_, v_size_1105_);
v___x_1135_ = lean_nat_add(v___x_1134_, v_size_1106_);
lean_dec(v_size_1106_);
if (!lean_is_scalar(v_l_1125_))
{
lean_object* v_size_1156_; 
v_size_1156_ = lean_ctor_get(v_l_1125_, 0);
lean_inc(v_size_1156_);
v___y_1148_ = v_size_1156_;
goto v___jp_1147_;
}
else
{
lean_object* v___x_1157_; 
v___x_1157_ = lean_unsigned_to_nat(0u);
v___y_1148_ = v___x_1157_;
goto v___jp_1147_;
}
v___jp_1136_:
{
lean_object* v___x_1140_; lean_object* v___x_1142_; 
v___x_1140_ = lean_nat_add(v___y_1137_, v___y_1139_);
lean_dec(v___y_1139_);
lean_dec(v___y_1137_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_1110_);
lean_ctor_set(v___x_1132_, 3, v_r_1126_);
lean_ctor_set(v___x_1132_, 2, v_v_1108_);
lean_ctor_set(v___x_1132_, 1, v_k_1107_);
lean_ctor_set(v___x_1132_, 0, v___x_1140_);
v___x_1142_ = v___x_1132_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___x_1140_);
lean_ctor_set(v_reuseFailAlloc_1146_, 1, v_k_1107_);
lean_ctor_set(v_reuseFailAlloc_1146_, 2, v_v_1108_);
lean_ctor_set(v_reuseFailAlloc_1146_, 3, v_r_1126_);
lean_ctor_set(v_reuseFailAlloc_1146_, 4, v_r_1110_);
v___x_1142_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1144_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1142_);
lean_ctor_set(v___x_1120_, 3, v___y_1138_);
lean_ctor_set(v___x_1120_, 2, v_v_1124_);
lean_ctor_set(v___x_1120_, 1, v_k_1123_);
lean_ctor_set(v___x_1120_, 0, v___x_1135_);
v___x_1144_ = v___x_1120_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_k_1123_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_v_1124_);
lean_ctor_set(v_reuseFailAlloc_1145_, 3, v___y_1138_);
lean_ctor_set(v_reuseFailAlloc_1145_, 4, v___x_1142_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
return v___x_1144_;
}
}
}
v___jp_1147_:
{
lean_object* v___x_1149_; lean_object* v___x_1151_; 
v___x_1149_ = lean_nat_add(v___x_1134_, v___y_1148_);
lean_dec(v___y_1148_);
lean_dec(v___x_1134_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_l_1125_);
lean_ctor_set(v___x_640_, 3, v_impl_1103_);
lean_ctor_set(v___x_640_, 0, v___x_1149_);
v___x_1151_ = v___x_640_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v___x_1149_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1155_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1155_, 3, v_impl_1103_);
lean_ctor_set(v_reuseFailAlloc_1155_, 4, v_l_1125_);
v___x_1151_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
lean_object* v___x_1152_; 
v___x_1152_ = lean_nat_add(v___x_1104_, v_size_1127_);
if (!lean_is_scalar(v_r_1126_))
{
lean_object* v_size_1153_; 
v_size_1153_ = lean_ctor_get(v_r_1126_, 0);
lean_inc(v_size_1153_);
v___y_1137_ = v___x_1152_;
v___y_1138_ = v___x_1151_;
v___y_1139_ = v_size_1153_;
goto v___jp_1136_;
}
else
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_unsigned_to_nat(0u);
v___y_1137_ = v___x_1152_;
v___y_1138_ = v___x_1151_;
v___y_1139_ = v___x_1154_;
goto v___jp_1136_;
}
}
}
}
}
else
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1168_; 
v___x_1164_ = lean_nat_add(v___x_1104_, v_size_1105_);
v___x_1165_ = lean_nat_add(v___x_1164_, v_size_1106_);
lean_dec(v_size_1106_);
v___x_1166_ = lean_nat_add(v___x_1164_, v_size_1122_);
lean_dec(v___x_1164_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_l_1109_);
lean_ctor_set(v___x_1120_, 3, v_impl_1103_);
lean_ctor_set(v___x_1120_, 2, v_v_636_);
lean_ctor_set(v___x_1120_, 1, v_k_635_);
lean_ctor_set(v___x_1120_, 0, v___x_1166_);
v___x_1168_ = v___x_1120_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1172_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1172_, 3, v_impl_1103_);
lean_ctor_set(v_reuseFailAlloc_1172_, 4, v_l_1109_);
v___x_1168_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
lean_object* v___x_1170_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_r_1110_);
lean_ctor_set(v___x_640_, 3, v___x_1168_);
lean_ctor_set(v___x_640_, 2, v_v_1108_);
lean_ctor_set(v___x_640_, 1, v_k_1107_);
lean_ctor_set(v___x_640_, 0, v___x_1165_);
v___x_1170_ = v___x_640_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v___x_1165_);
lean_ctor_set(v_reuseFailAlloc_1171_, 1, v_k_1107_);
lean_ctor_set(v_reuseFailAlloc_1171_, 2, v_v_1108_);
lean_ctor_set(v_reuseFailAlloc_1171_, 3, v___x_1168_);
lean_ctor_set(v_reuseFailAlloc_1171_, 4, v_r_1110_);
v___x_1170_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
return v___x_1170_;
}
}
}
}
}
}
else
{
lean_object* v_size_1179_; lean_object* v___x_1180_; lean_object* v___x_1182_; 
v_size_1179_ = lean_ctor_get(v_impl_1103_, 0);
v___x_1180_ = lean_nat_add(v___x_1104_, v_size_1179_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 3, v_impl_1103_);
lean_ctor_set(v___x_640_, 0, v___x_1180_);
v___x_1182_ = v___x_640_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1180_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1183_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1183_, 3, v_impl_1103_);
lean_ctor_set(v_reuseFailAlloc_1183_, 4, v_r_638_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
else
{
if (!lean_is_scalar(v_r_638_))
{
lean_object* v_l_1184_; 
v_l_1184_ = lean_ctor_get(v_r_638_, 3);
lean_inc(v_l_1184_);
if (!lean_is_scalar(v_l_1184_))
{
lean_object* v_r_1185_; 
v_r_1185_ = lean_ctor_get(v_r_638_, 4);
lean_inc(v_r_1185_);
if (!lean_is_scalar(v_r_1185_))
{
lean_object* v_size_1186_; lean_object* v_k_1187_; lean_object* v_v_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1201_; 
v_size_1186_ = lean_ctor_get(v_r_638_, 0);
v_k_1187_ = lean_ctor_get(v_r_638_, 1);
v_v_1188_ = lean_ctor_get(v_r_638_, 2);
v_isSharedCheck_1201_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_1201_ == 0)
{
lean_object* v_unused_1202_; lean_object* v_unused_1203_; 
v_unused_1202_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_1202_);
v_unused_1203_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_1203_);
v___x_1190_ = v_r_638_;
v_isShared_1191_ = v_isSharedCheck_1201_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_v_1188_);
lean_inc(v_k_1187_);
lean_inc(v_size_1186_);
lean_dec(v_r_638_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1201_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v_size_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1196_; 
v_size_1192_ = lean_ctor_get(v_l_1184_, 0);
v___x_1193_ = lean_nat_add(v___x_1104_, v_size_1186_);
lean_dec(v_size_1186_);
v___x_1194_ = lean_nat_add(v___x_1104_, v_size_1192_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 4, v_l_1184_);
lean_ctor_set(v___x_1190_, 3, v_impl_1103_);
lean_ctor_set(v___x_1190_, 2, v_v_636_);
lean_ctor_set(v___x_1190_, 1, v_k_635_);
lean_ctor_set(v___x_1190_, 0, v___x_1194_);
v___x_1196_ = v___x_1190_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1200_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1200_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1200_, 3, v_impl_1103_);
lean_ctor_set(v_reuseFailAlloc_1200_, 4, v_l_1184_);
v___x_1196_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
lean_object* v___x_1198_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_r_1185_);
lean_ctor_set(v___x_640_, 3, v___x_1196_);
lean_ctor_set(v___x_640_, 2, v_v_1188_);
lean_ctor_set(v___x_640_, 1, v_k_1187_);
lean_ctor_set(v___x_640_, 0, v___x_1193_);
v___x_1198_ = v___x_640_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1193_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_k_1187_);
lean_ctor_set(v_reuseFailAlloc_1199_, 2, v_v_1188_);
lean_ctor_set(v_reuseFailAlloc_1199_, 3, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1199_, 4, v_r_1185_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
else
{
lean_object* v_k_1204_; lean_object* v_v_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1228_; 
v_k_1204_ = lean_ctor_get(v_r_638_, 1);
v_v_1205_ = lean_ctor_get(v_r_638_, 2);
v_isSharedCheck_1228_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; lean_object* v_unused_1230_; lean_object* v_unused_1231_; 
v_unused_1229_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_1229_);
v_unused_1230_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_1230_);
v_unused_1231_ = lean_ctor_get(v_r_638_, 0);
lean_dec(v_unused_1231_);
v___x_1207_ = v_r_638_;
v_isShared_1208_ = v_isSharedCheck_1228_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_v_1205_);
lean_inc(v_k_1204_);
lean_dec(v_r_638_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1228_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v_k_1209_; lean_object* v_v_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1224_; 
v_k_1209_ = lean_ctor_get(v_l_1184_, 1);
v_v_1210_ = lean_ctor_get(v_l_1184_, 2);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_l_1184_);
if (v_isSharedCheck_1224_ == 0)
{
lean_object* v_unused_1225_; lean_object* v_unused_1226_; lean_object* v_unused_1227_; 
v_unused_1225_ = lean_ctor_get(v_l_1184_, 4);
lean_dec(v_unused_1225_);
v_unused_1226_ = lean_ctor_get(v_l_1184_, 3);
lean_dec(v_unused_1226_);
v_unused_1227_ = lean_ctor_get(v_l_1184_, 0);
lean_dec(v_unused_1227_);
v___x_1212_ = v_l_1184_;
v_isShared_1213_ = v_isSharedCheck_1224_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_v_1210_);
lean_inc(v_k_1209_);
lean_dec(v_l_1184_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1224_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1214_; lean_object* v___x_1216_; 
v___x_1214_ = lean_unsigned_to_nat(3u);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 4, v_r_1185_);
lean_ctor_set(v___x_1212_, 3, v_r_1185_);
lean_ctor_set(v___x_1212_, 2, v_v_636_);
lean_ctor_set(v___x_1212_, 1, v_k_635_);
lean_ctor_set(v___x_1212_, 0, v___x_1104_);
v___x_1216_ = v___x_1212_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1104_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1223_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1223_, 3, v_r_1185_);
lean_ctor_set(v_reuseFailAlloc_1223_, 4, v_r_1185_);
v___x_1216_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1218_; 
if (v_isShared_1208_ == 0)
{
lean_ctor_set(v___x_1207_, 3, v_r_1185_);
lean_ctor_set(v___x_1207_, 0, v___x_1104_);
v___x_1218_ = v___x_1207_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1104_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_k_1204_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_v_1205_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v_r_1185_);
lean_ctor_set(v_reuseFailAlloc_1222_, 4, v_r_1185_);
v___x_1218_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
lean_object* v___x_1220_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v___x_1218_);
lean_ctor_set(v___x_640_, 3, v___x_1216_);
lean_ctor_set(v___x_640_, 2, v_v_1210_);
lean_ctor_set(v___x_640_, 1, v_k_1209_);
lean_ctor_set(v___x_640_, 0, v___x_1214_);
v___x_1220_ = v___x_640_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___x_1214_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_k_1209_);
lean_ctor_set(v_reuseFailAlloc_1221_, 2, v_v_1210_);
lean_ctor_set(v_reuseFailAlloc_1221_, 3, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1221_, 4, v___x_1218_);
v___x_1220_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
return v___x_1220_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1232_; 
v_r_1232_ = lean_ctor_get(v_r_638_, 4);
lean_inc(v_r_1232_);
if (!lean_is_scalar(v_r_1232_))
{
lean_object* v_k_1233_; lean_object* v_v_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1245_; 
v_k_1233_ = lean_ctor_get(v_r_638_, 1);
v_v_1234_ = lean_ctor_get(v_r_638_, 2);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_1245_ == 0)
{
lean_object* v_unused_1246_; lean_object* v_unused_1247_; lean_object* v_unused_1248_; 
v_unused_1246_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_1246_);
v_unused_1247_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_1247_);
v_unused_1248_ = lean_ctor_get(v_r_638_, 0);
lean_dec(v_unused_1248_);
v___x_1236_ = v_r_638_;
v_isShared_1237_ = v_isSharedCheck_1245_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_v_1234_);
lean_inc(v_k_1233_);
lean_dec(v_r_638_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1245_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; lean_object* v___x_1240_; 
v___x_1238_ = lean_unsigned_to_nat(3u);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_l_1184_);
lean_ctor_set(v___x_1236_, 2, v_v_636_);
lean_ctor_set(v___x_1236_, 1, v_k_635_);
lean_ctor_set(v___x_1236_, 0, v___x_1104_);
v___x_1240_ = v___x_1236_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v___x_1104_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1244_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1244_, 3, v_l_1184_);
lean_ctor_set(v_reuseFailAlloc_1244_, 4, v_l_1184_);
v___x_1240_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
lean_object* v___x_1242_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v_r_1232_);
lean_ctor_set(v___x_640_, 3, v___x_1240_);
lean_ctor_set(v___x_640_, 2, v_v_1234_);
lean_ctor_set(v___x_640_, 1, v_k_1233_);
lean_ctor_set(v___x_640_, 0, v___x_1238_);
v___x_1242_ = v___x_640_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v___x_1238_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_k_1233_);
lean_ctor_set(v_reuseFailAlloc_1243_, 2, v_v_1234_);
lean_ctor_set(v_reuseFailAlloc_1243_, 3, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1243_, 4, v_r_1232_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
else
{
lean_object* v_size_1249_; lean_object* v_k_1250_; lean_object* v_v_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1262_; 
v_size_1249_ = lean_ctor_get(v_r_638_, 0);
v_k_1250_ = lean_ctor_get(v_r_638_, 1);
v_v_1251_ = lean_ctor_get(v_r_638_, 2);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_r_638_);
if (v_isSharedCheck_1262_ == 0)
{
lean_object* v_unused_1263_; lean_object* v_unused_1264_; 
v_unused_1263_ = lean_ctor_get(v_r_638_, 4);
lean_dec(v_unused_1263_);
v_unused_1264_ = lean_ctor_get(v_r_638_, 3);
lean_dec(v_unused_1264_);
v___x_1253_ = v_r_638_;
v_isShared_1254_ = v_isSharedCheck_1262_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_v_1251_);
lean_inc(v_k_1250_);
lean_inc(v_size_1249_);
lean_dec(v_r_638_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1262_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1256_; 
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 3, v_r_1232_);
v___x_1256_ = v___x_1253_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_size_1249_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_k_1250_);
lean_ctor_set(v_reuseFailAlloc_1261_, 2, v_v_1251_);
lean_ctor_set(v_reuseFailAlloc_1261_, 3, v_r_1232_);
lean_ctor_set(v_reuseFailAlloc_1261_, 4, v_r_1232_);
v___x_1256_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
lean_object* v___x_1257_; lean_object* v___x_1259_; 
v___x_1257_ = lean_unsigned_to_nat(2u);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 4, v___x_1256_);
lean_ctor_set(v___x_640_, 3, v_r_1232_);
lean_ctor_set(v___x_640_, 0, v___x_1257_);
v___x_1259_ = v___x_640_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v___x_1257_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1260_, 3, v_r_1232_);
lean_ctor_set(v_reuseFailAlloc_1260_, 4, v___x_1256_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
}
}
}
}
else
{
lean_object* v___x_1266_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 3, v_r_638_);
lean_ctor_set(v___x_640_, 0, v___x_1104_);
v___x_1266_ = v___x_640_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v___x_1104_);
lean_ctor_set(v_reuseFailAlloc_1267_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_1267_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_1267_, 3, v_r_638_);
lean_ctor_set(v_reuseFailAlloc_1267_, 4, v_r_638_);
v___x_1266_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
return v___x_1266_;
}
}
}
}
}
}
else
{
return v_t_634_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg___boxed(lean_object* v_k_1270_, lean_object* v_t_1271_){
_start:
{
uint64_t v_k_boxed_1272_; lean_object* v_res_1273_; 
v_k_boxed_1272_ = lean_unbox_uint64(v_k_1270_);
lean_dec_ref(v_k_1270_);
v_res_1273_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(v_k_boxed_1272_, v_t_1271_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___lam__0(uint64_t v_h_1274_, lean_object* v_st_1275_){
_start:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(v_h_1274_, v_st_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___lam__0___boxed(lean_object* v_h_1277_, lean_object* v_st_1278_){
_start:
{
uint64_t v_h_boxed_1279_; lean_object* v_res_1280_; 
v_h_boxed_1279_ = lean_unbox_uint64(v_h_1277_);
lean_dec_ref(v_h_1277_);
v_res_1280_ = l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___lam__0(v_h_boxed_1279_, v_st_1278_);
return v_res_1280_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1281_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg___closed__0);
v___x_1282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1281_);
return v___x_1282_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0);
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
return v___x_1284_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16___redArg();
return v___x_1285_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0);
v___x_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
return v___x_1287_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__4(void){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1288_ = lean_unsigned_to_nat(0u);
v___x_1289_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0);
v___x_1290_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1289_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
lean_ctor_set(v___x_1290_, 2, v___x_1288_);
return v___x_1290_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12___redArg();
return v___x_1291_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__6(void){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1292_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
return v___x_1293_;
}
}
static lean_object* _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1294_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5);
v___x_1295_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__6, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__6_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__6);
v___x_1296_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__4, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__4_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__4);
v___x_1297_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__3, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__3_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__3);
v___x_1298_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__0);
v___x_1299_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2);
v___x_1300_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
lean_ctor_set(v___x_1300_, 1, v___x_1298_);
lean_ctor_set(v___x_1300_, 2, v___x_1297_);
lean_ctor_set(v___x_1300_, 3, v___x_1298_);
lean_ctor_set(v___x_1300_, 4, v___x_1298_);
lean_ctor_set(v___x_1300_, 5, v___x_1298_);
lean_ctor_set(v___x_1300_, 6, v___x_1296_);
lean_ctor_set(v___x_1300_, 7, v___x_1295_);
lean_ctor_set(v___x_1300_, 8, v___x_1294_);
return v___x_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg(uint64_t v_h_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v___x_1305_; lean_object* v___f_1306_; lean_object* v___x_1307_; lean_object* v_env_1308_; lean_object* v_nextMacroScope_1309_; lean_object* v_ngen_1310_; lean_object* v_auxDeclNGen_1311_; lean_object* v_traceState_1312_; lean_object* v_recordedDeps_1313_; lean_object* v_messages_1314_; lean_object* v_infoState_1315_; lean_object* v_snapshotTasks_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1344_; 
v___x_1305_ = lean_box_uint64(v_h_1301_);
v___f_1306_ = lean_alloc_closure((void*)(l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1306_, 0, v___x_1305_);
v___x_1307_ = lean_st_ref_take(v___y_1303_);
v_env_1308_ = lean_ctor_get(v___x_1307_, 0);
v_nextMacroScope_1309_ = lean_ctor_get(v___x_1307_, 1);
v_ngen_1310_ = lean_ctor_get(v___x_1307_, 2);
v_auxDeclNGen_1311_ = lean_ctor_get(v___x_1307_, 3);
v_traceState_1312_ = lean_ctor_get(v___x_1307_, 4);
v_recordedDeps_1313_ = lean_ctor_get(v___x_1307_, 6);
v_messages_1314_ = lean_ctor_get(v___x_1307_, 7);
v_infoState_1315_ = lean_ctor_get(v___x_1307_, 8);
v_snapshotTasks_1316_ = lean_ctor_get(v___x_1307_, 9);
v_isSharedCheck_1344_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1344_ == 0)
{
lean_object* v_unused_1345_; 
v_unused_1345_ = lean_ctor_get(v___x_1307_, 5);
lean_dec(v_unused_1345_);
v___x_1318_ = v___x_1307_;
v_isShared_1319_ = v_isSharedCheck_1344_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_snapshotTasks_1316_);
lean_inc(v_infoState_1315_);
lean_inc(v_messages_1314_);
lean_inc(v_recordedDeps_1313_);
lean_inc(v_traceState_1312_);
lean_inc(v_auxDeclNGen_1311_);
lean_inc(v_ngen_1310_);
lean_inc(v_nextMacroScope_1309_);
lean_inc(v_env_1308_);
lean_dec(v___x_1307_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1344_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1324_; 
v___x_1320_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_1321_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v___x_1320_, v_env_1308_, v___f_1306_);
v___x_1322_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 5, v___x_1322_);
lean_ctor_set(v___x_1318_, 0, v___x_1321_);
v___x_1324_ = v___x_1318_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v___x_1321_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_nextMacroScope_1309_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_ngen_1310_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v_auxDeclNGen_1311_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v_traceState_1312_);
lean_ctor_set(v_reuseFailAlloc_1343_, 5, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1343_, 6, v_recordedDeps_1313_);
lean_ctor_set(v_reuseFailAlloc_1343_, 7, v_messages_1314_);
lean_ctor_set(v_reuseFailAlloc_1343_, 8, v_infoState_1315_);
lean_ctor_set(v_reuseFailAlloc_1343_, 9, v_snapshotTasks_1316_);
v___x_1324_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v_mctx_1327_; lean_object* v_zetaDeltaFVarIds_1328_; lean_object* v_postponed_1329_; lean_object* v_diag_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1341_; 
v___x_1325_ = lean_st_ref_put(v___y_1303_, v___x_1324_);
v___x_1326_ = lean_st_ref_take(v___y_1302_);
v_mctx_1327_ = lean_ctor_get(v___x_1326_, 0);
v_zetaDeltaFVarIds_1328_ = lean_ctor_get(v___x_1326_, 2);
v_postponed_1329_ = lean_ctor_get(v___x_1326_, 3);
v_diag_1330_ = lean_ctor_get(v___x_1326_, 4);
v_isSharedCheck_1341_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1341_ == 0)
{
lean_object* v_unused_1342_; 
v_unused_1342_ = lean_ctor_get(v___x_1326_, 1);
lean_dec(v_unused_1342_);
v___x_1332_ = v___x_1326_;
v_isShared_1333_ = v_isSharedCheck_1341_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_diag_1330_);
lean_inc(v_postponed_1329_);
lean_inc(v_zetaDeltaFVarIds_1328_);
lean_inc(v_mctx_1327_);
lean_dec(v___x_1326_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1341_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1337_; 
v___x_1334_ = lean_box(0);
v___x_1335_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 1, v___x_1335_);
v___x_1337_ = v___x_1332_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_mctx_1327_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v___x_1335_);
lean_ctor_set(v_reuseFailAlloc_1340_, 2, v_zetaDeltaFVarIds_1328_);
lean_ctor_set(v_reuseFailAlloc_1340_, 3, v_postponed_1329_);
lean_ctor_set(v_reuseFailAlloc_1340_, 4, v_diag_1330_);
v___x_1337_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; uint8_t v_tag_1339_; 
v___x_1338_ = lean_st_ref_put(v___y_1302_, v___x_1337_);
v_tag_1339_ = 0;
struct lean_results_1 _res = {v___x_1334_, v_tag_1339_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___boxed(lean_object* v_h_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
uint64_t v_h_boxed_1350_; lean_object* v_res_1351_; 
v_h_boxed_1350_ = lean_unbox_uint64(v_h_1346_);
lean_dec_ref(v_h_1346_);
{
struct lean_results_1 _res = l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg(v_h_boxed_1350_, v___y_1347_, v___y_1348_);
v_res_1351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1351_, 0, _res.v0);
}
lean_dec(v___y_1348_);
lean_dec(v___y_1347_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg(lean_object* v_t_1352_, uint64_t v_k_1353_, lean_object* v_fallback_1354_){
_start:
{
if (!lean_is_scalar(v_t_1352_))
{
lean_object* v_k_1355_; lean_object* v_v_1356_; lean_object* v_l_1357_; lean_object* v_r_1358_; uint64_t v___x_1359_; uint8_t v___x_1360_; 
v_k_1355_ = lean_ctor_get(v_t_1352_, 1);
v_v_1356_ = lean_ctor_get(v_t_1352_, 2);
v_l_1357_ = lean_ctor_get(v_t_1352_, 3);
v_r_1358_ = lean_ctor_get(v_t_1352_, 4);
v___x_1359_ = lean_unbox_uint64(v_k_1355_);
v___x_1360_ = lean_uint64_dec_lt(v_k_1353_, v___x_1359_);
if (v___x_1360_ == 0)
{
uint64_t v___x_1361_; uint8_t v___x_1362_; 
v___x_1361_ = lean_unbox_uint64(v_k_1355_);
v___x_1362_ = lean_uint64_dec_eq(v_k_1353_, v___x_1361_);
if (v___x_1362_ == 0)
{
v_t_1352_ = v_r_1358_;
goto _start;
}
else
{
lean_inc(v_v_1356_);
return v_v_1356_;
}
}
else
{
v_t_1352_ = v_l_1357_;
goto _start;
}
}
else
{
lean_inc(v_fallback_1354_);
return v_fallback_1354_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg___boxed(lean_object* v_t_1365_, lean_object* v_k_1366_, lean_object* v_fallback_1367_){
_start:
{
uint64_t v_k_boxed_1368_; lean_object* v_res_1369_; 
v_k_boxed_1368_ = lean_unbox_uint64(v_k_1366_);
lean_dec_ref(v_k_1366_);
v_res_1369_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg(v_t_1365_, v_k_boxed_1368_, v_fallback_1367_);
lean_dec(v_fallback_1367_);
lean_dec(v_t_1365_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(uint64_t v_k_1370_, lean_object* v_v_1371_, lean_object* v_t_1372_){
_start:
{
if (!lean_is_scalar(v_t_1372_))
{
lean_object* v_size_1373_; lean_object* v_k_1374_; lean_object* v_v_1375_; lean_object* v_l_1376_; lean_object* v_r_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_1643_; 
v_size_1373_ = lean_ctor_get(v_t_1372_, 0);
v_k_1374_ = lean_ctor_get(v_t_1372_, 1);
v_v_1375_ = lean_ctor_get(v_t_1372_, 2);
v_l_1376_ = lean_ctor_get(v_t_1372_, 3);
v_r_1377_ = lean_ctor_get(v_t_1372_, 4);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_t_1372_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1379_ = v_t_1372_;
v_isShared_1380_ = v_isSharedCheck_1643_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_r_1377_);
lean_inc(v_l_1376_);
lean_inc(v_v_1375_);
lean_inc(v_k_1374_);
lean_inc(v_size_1373_);
lean_dec(v_t_1372_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_1643_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
uint64_t v___x_1381_; uint8_t v___x_1382_; 
v___x_1381_ = lean_unbox_uint64(v_k_1374_);
v___x_1382_ = lean_uint64_dec_lt(v_k_1370_, v___x_1381_);
if (v___x_1382_ == 0)
{
uint64_t v___x_1383_; uint8_t v___x_1384_; 
v___x_1383_ = lean_unbox_uint64(v_k_1374_);
v___x_1384_ = lean_uint64_dec_eq(v_k_1370_, v___x_1383_);
if (v___x_1384_ == 0)
{
lean_object* v_impl_1385_; lean_object* v___x_1386_; 
lean_dec(v_size_1373_);
v_impl_1385_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(v_k_1370_, v_v_1371_, v_r_1377_);
v___x_1386_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1376_))
{
lean_object* v_size_1387_; lean_object* v_size_1388_; lean_object* v_k_1389_; lean_object* v_v_1390_; lean_object* v_l_1391_; lean_object* v_r_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; uint8_t v___x_1395_; 
v_size_1387_ = lean_ctor_get(v_l_1376_, 0);
v_size_1388_ = lean_ctor_get(v_impl_1385_, 0);
v_k_1389_ = lean_ctor_get(v_impl_1385_, 1);
v_v_1390_ = lean_ctor_get(v_impl_1385_, 2);
v_l_1391_ = lean_ctor_get(v_impl_1385_, 3);
lean_inc(v_l_1391_);
v_r_1392_ = lean_ctor_get(v_impl_1385_, 4);
v___x_1393_ = lean_unsigned_to_nat(3u);
v___x_1394_ = lean_nat_mul(v___x_1393_, v_size_1387_);
v___x_1395_ = lean_nat_dec_lt(v___x_1394_, v_size_1388_);
lean_dec(v___x_1394_);
if (v___x_1395_ == 0)
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1399_; 
lean_dec(v_l_1391_);
v___x_1396_ = lean_nat_add(v___x_1386_, v_size_1387_);
v___x_1397_ = lean_nat_add(v___x_1396_, v_size_1388_);
lean_dec(v___x_1396_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_impl_1385_);
lean_ctor_set(v___x_1379_, 0, v___x_1397_);
v___x_1399_ = v___x_1379_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v___x_1397_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1400_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1400_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1400_, 4, v_impl_1385_);
v___x_1399_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
return v___x_1399_;
}
}
else
{
lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1455_; 
lean_inc(v_r_1392_);
lean_inc(v_v_1390_);
lean_inc(v_k_1389_);
lean_inc(v_size_1388_);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_impl_1385_);
if (v_isSharedCheck_1455_ == 0)
{
lean_object* v_unused_1456_; lean_object* v_unused_1457_; lean_object* v_unused_1458_; lean_object* v_unused_1459_; lean_object* v_unused_1460_; 
v_unused_1456_ = lean_ctor_get(v_impl_1385_, 4);
lean_dec(v_unused_1456_);
v_unused_1457_ = lean_ctor_get(v_impl_1385_, 3);
lean_dec(v_unused_1457_);
v_unused_1458_ = lean_ctor_get(v_impl_1385_, 2);
lean_dec(v_unused_1458_);
v_unused_1459_ = lean_ctor_get(v_impl_1385_, 1);
lean_dec(v_unused_1459_);
v_unused_1460_ = lean_ctor_get(v_impl_1385_, 0);
lean_dec(v_unused_1460_);
v___x_1402_ = v_impl_1385_;
v_isShared_1403_ = v_isSharedCheck_1455_;
goto v_resetjp_1401_;
}
else
{
lean_dec(v_impl_1385_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1455_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v_size_1404_; lean_object* v_k_1405_; lean_object* v_v_1406_; lean_object* v_l_1407_; lean_object* v_r_1408_; lean_object* v_size_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v_size_1404_ = lean_ctor_get(v_l_1391_, 0);
v_k_1405_ = lean_ctor_get(v_l_1391_, 1);
v_v_1406_ = lean_ctor_get(v_l_1391_, 2);
v_l_1407_ = lean_ctor_get(v_l_1391_, 3);
v_r_1408_ = lean_ctor_get(v_l_1391_, 4);
v_size_1409_ = lean_ctor_get(v_r_1392_, 0);
v___x_1410_ = lean_unsigned_to_nat(2u);
v___x_1411_ = lean_nat_mul(v___x_1410_, v_size_1409_);
v___x_1412_ = lean_nat_dec_lt(v_size_1404_, v___x_1411_);
lean_dec(v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1440_; 
lean_inc(v_r_1408_);
lean_inc(v_l_1407_);
lean_inc(v_v_1406_);
lean_inc(v_k_1405_);
v_isSharedCheck_1440_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1440_ == 0)
{
lean_object* v_unused_1441_; lean_object* v_unused_1442_; lean_object* v_unused_1443_; lean_object* v_unused_1444_; lean_object* v_unused_1445_; 
v_unused_1441_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1441_);
v_unused_1442_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1442_);
v_unused_1443_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1444_);
v_unused_1445_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1445_);
v___x_1414_ = v_l_1391_;
v_isShared_1415_ = v_isSharedCheck_1440_;
goto v_resetjp_1413_;
}
else
{
lean_dec(v_l_1391_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1440_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1430_; 
v___x_1416_ = lean_nat_add(v___x_1386_, v_size_1387_);
v___x_1417_ = lean_nat_add(v___x_1416_, v_size_1388_);
lean_dec(v_size_1388_);
if (!lean_is_scalar(v_l_1407_))
{
lean_object* v_size_1438_; 
v_size_1438_ = lean_ctor_get(v_l_1407_, 0);
lean_inc(v_size_1438_);
v___y_1430_ = v_size_1438_;
goto v___jp_1429_;
}
else
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_unsigned_to_nat(0u);
v___y_1430_ = v___x_1439_;
goto v___jp_1429_;
}
v___jp_1418_:
{
lean_object* v___x_1422_; lean_object* v___x_1424_; 
v___x_1422_ = lean_nat_add(v___y_1419_, v___y_1421_);
lean_dec(v___y_1421_);
lean_dec(v___y_1419_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 4, v_r_1392_);
lean_ctor_set(v___x_1414_, 3, v_r_1408_);
lean_ctor_set(v___x_1414_, 2, v_v_1390_);
lean_ctor_set(v___x_1414_, 1, v_k_1389_);
lean_ctor_set(v___x_1414_, 0, v___x_1422_);
v___x_1424_ = v___x_1414_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1428_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1428_, 3, v_r_1408_);
lean_ctor_set(v_reuseFailAlloc_1428_, 4, v_r_1392_);
v___x_1424_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
lean_object* v___x_1426_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1424_);
lean_ctor_set(v___x_1402_, 3, v___y_1420_);
lean_ctor_set(v___x_1402_, 2, v_v_1406_);
lean_ctor_set(v___x_1402_, 1, v_k_1405_);
lean_ctor_set(v___x_1402_, 0, v___x_1417_);
v___x_1426_ = v___x_1402_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v_k_1405_);
lean_ctor_set(v_reuseFailAlloc_1427_, 2, v_v_1406_);
lean_ctor_set(v_reuseFailAlloc_1427_, 3, v___y_1420_);
lean_ctor_set(v_reuseFailAlloc_1427_, 4, v___x_1424_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
v___jp_1429_:
{
lean_object* v___x_1431_; lean_object* v___x_1433_; 
v___x_1431_ = lean_nat_add(v___x_1416_, v___y_1430_);
lean_dec(v___y_1430_);
lean_dec(v___x_1416_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_l_1407_);
lean_ctor_set(v___x_1379_, 0, v___x_1431_);
v___x_1433_ = v___x_1379_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1437_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1437_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1437_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1437_, 4, v_l_1407_);
v___x_1433_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
lean_object* v___x_1434_; 
v___x_1434_ = lean_nat_add(v___x_1386_, v_size_1409_);
if (!lean_is_scalar(v_r_1408_))
{
lean_object* v_size_1435_; 
v_size_1435_ = lean_ctor_get(v_r_1408_, 0);
lean_inc(v_size_1435_);
v___y_1419_ = v___x_1434_;
v___y_1420_ = v___x_1433_;
v___y_1421_ = v_size_1435_;
goto v___jp_1418_;
}
else
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_unsigned_to_nat(0u);
v___y_1419_ = v___x_1434_;
v___y_1420_ = v___x_1433_;
v___y_1421_ = v___x_1436_;
goto v___jp_1418_;
}
}
}
}
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1450_; 
v___x_1446_ = lean_nat_add(v___x_1386_, v_size_1387_);
v___x_1447_ = lean_nat_add(v___x_1446_, v_size_1388_);
lean_dec(v_size_1388_);
v___x_1448_ = lean_nat_add(v___x_1446_, v_size_1404_);
lean_dec(v___x_1446_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v_l_1391_);
lean_ctor_set(v___x_1402_, 3, v_l_1376_);
lean_ctor_set(v___x_1402_, 2, v_v_1375_);
lean_ctor_set(v___x_1402_, 1, v_k_1374_);
lean_ctor_set(v___x_1402_, 0, v___x_1448_);
v___x_1450_ = v___x_1402_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1454_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1454_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1454_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1454_, 4, v_l_1391_);
v___x_1450_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
lean_object* v___x_1452_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_r_1392_);
lean_ctor_set(v___x_1379_, 3, v___x_1450_);
lean_ctor_set(v___x_1379_, 2, v_v_1390_);
lean_ctor_set(v___x_1379_, 1, v_k_1389_);
lean_ctor_set(v___x_1379_, 0, v___x_1447_);
v___x_1452_ = v___x_1379_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1453_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1453_, 3, v___x_1450_);
lean_ctor_set(v_reuseFailAlloc_1453_, 4, v_r_1392_);
v___x_1452_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
return v___x_1452_;
}
}
}
}
}
}
else
{
lean_object* v_l_1461_; 
v_l_1461_ = lean_ctor_get(v_impl_1385_, 3);
lean_inc(v_l_1461_);
if (!lean_is_scalar(v_l_1461_))
{
lean_object* v_r_1462_; lean_object* v_k_1463_; lean_object* v_v_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1487_; 
v_r_1462_ = lean_ctor_get(v_impl_1385_, 4);
v_k_1463_ = lean_ctor_get(v_impl_1385_, 1);
v_v_1464_ = lean_ctor_get(v_impl_1385_, 2);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_impl_1385_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; lean_object* v_unused_1489_; 
v_unused_1488_ = lean_ctor_get(v_impl_1385_, 3);
lean_dec(v_unused_1488_);
v_unused_1489_ = lean_ctor_get(v_impl_1385_, 0);
lean_dec(v_unused_1489_);
v___x_1466_ = v_impl_1385_;
v_isShared_1467_ = v_isSharedCheck_1487_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_r_1462_);
lean_inc(v_v_1464_);
lean_inc(v_k_1463_);
lean_dec(v_impl_1385_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1487_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v_k_1468_; lean_object* v_v_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1483_; 
v_k_1468_ = lean_ctor_get(v_l_1461_, 1);
v_v_1469_ = lean_ctor_get(v_l_1461_, 2);
v_isSharedCheck_1483_ = !lean_is_exclusive(v_l_1461_);
if (v_isSharedCheck_1483_ == 0)
{
lean_object* v_unused_1484_; lean_object* v_unused_1485_; lean_object* v_unused_1486_; 
v_unused_1484_ = lean_ctor_get(v_l_1461_, 4);
lean_dec(v_unused_1484_);
v_unused_1485_ = lean_ctor_get(v_l_1461_, 3);
lean_dec(v_unused_1485_);
v_unused_1486_ = lean_ctor_get(v_l_1461_, 0);
lean_dec(v_unused_1486_);
v___x_1471_ = v_l_1461_;
v_isShared_1472_ = v_isSharedCheck_1483_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_v_1469_);
lean_inc(v_k_1468_);
lean_dec(v_l_1461_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1483_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1473_; lean_object* v___x_1475_; 
v___x_1473_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1462_, 2);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 4, v_r_1462_);
lean_ctor_set(v___x_1471_, 3, v_r_1462_);
lean_ctor_set(v___x_1471_, 2, v_v_1375_);
lean_ctor_set(v___x_1471_, 1, v_k_1374_);
lean_ctor_set(v___x_1471_, 0, v___x_1386_);
v___x_1475_ = v___x_1471_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1386_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1482_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1482_, 3, v_r_1462_);
lean_ctor_set(v_reuseFailAlloc_1482_, 4, v_r_1462_);
v___x_1475_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
lean_object* v___x_1477_; 
lean_inc(v_r_1462_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 3, v_r_1462_);
lean_ctor_set(v___x_1466_, 0, v___x_1386_);
v___x_1477_ = v___x_1466_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v___x_1386_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_k_1463_);
lean_ctor_set(v_reuseFailAlloc_1481_, 2, v_v_1464_);
lean_ctor_set(v_reuseFailAlloc_1481_, 3, v_r_1462_);
lean_ctor_set(v_reuseFailAlloc_1481_, 4, v_r_1462_);
v___x_1477_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
lean_object* v___x_1479_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1477_);
lean_ctor_set(v___x_1379_, 3, v___x_1475_);
lean_ctor_set(v___x_1379_, 2, v_v_1469_);
lean_ctor_set(v___x_1379_, 1, v_k_1468_);
lean_ctor_set(v___x_1379_, 0, v___x_1473_);
v___x_1479_ = v___x_1379_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1473_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_k_1468_);
lean_ctor_set(v_reuseFailAlloc_1480_, 2, v_v_1469_);
lean_ctor_set(v_reuseFailAlloc_1480_, 3, v___x_1475_);
lean_ctor_set(v_reuseFailAlloc_1480_, 4, v___x_1477_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
}
}
}
}
else
{
lean_object* v_r_1490_; 
v_r_1490_ = lean_ctor_get(v_impl_1385_, 4);
lean_inc(v_r_1490_);
if (!lean_is_scalar(v_r_1490_))
{
lean_object* v_k_1491_; lean_object* v_v_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1503_; 
v_k_1491_ = lean_ctor_get(v_impl_1385_, 1);
v_v_1492_ = lean_ctor_get(v_impl_1385_, 2);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_impl_1385_);
if (v_isSharedCheck_1503_ == 0)
{
lean_object* v_unused_1504_; lean_object* v_unused_1505_; lean_object* v_unused_1506_; 
v_unused_1504_ = lean_ctor_get(v_impl_1385_, 4);
lean_dec(v_unused_1504_);
v_unused_1505_ = lean_ctor_get(v_impl_1385_, 3);
lean_dec(v_unused_1505_);
v_unused_1506_ = lean_ctor_get(v_impl_1385_, 0);
lean_dec(v_unused_1506_);
v___x_1494_ = v_impl_1385_;
v_isShared_1495_ = v_isSharedCheck_1503_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_v_1492_);
lean_inc(v_k_1491_);
lean_dec(v_impl_1385_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1503_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1496_; lean_object* v___x_1498_; 
v___x_1496_ = lean_unsigned_to_nat(3u);
if (v_isShared_1495_ == 0)
{
lean_ctor_set(v___x_1494_, 4, v_l_1461_);
lean_ctor_set(v___x_1494_, 2, v_v_1375_);
lean_ctor_set(v___x_1494_, 1, v_k_1374_);
lean_ctor_set(v___x_1494_, 0, v___x_1386_);
v___x_1498_ = v___x_1494_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v___x_1386_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1502_, 3, v_l_1461_);
lean_ctor_set(v_reuseFailAlloc_1502_, 4, v_l_1461_);
v___x_1498_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
lean_object* v___x_1500_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_r_1490_);
lean_ctor_set(v___x_1379_, 3, v___x_1498_);
lean_ctor_set(v___x_1379_, 2, v_v_1492_);
lean_ctor_set(v___x_1379_, 1, v_k_1491_);
lean_ctor_set(v___x_1379_, 0, v___x_1496_);
v___x_1500_ = v___x_1379_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_k_1491_);
lean_ctor_set(v_reuseFailAlloc_1501_, 2, v_v_1492_);
lean_ctor_set(v_reuseFailAlloc_1501_, 3, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1501_, 4, v_r_1490_);
v___x_1500_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
return v___x_1500_;
}
}
}
}
else
{
lean_object* v___x_1507_; lean_object* v___x_1509_; 
v___x_1507_ = lean_unsigned_to_nat(2u);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_impl_1385_);
lean_ctor_set(v___x_1379_, 3, v_r_1490_);
lean_ctor_set(v___x_1379_, 0, v___x_1507_);
v___x_1509_ = v___x_1379_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1507_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v_r_1490_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v_impl_1385_);
v___x_1509_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
return v___x_1509_;
}
}
}
}
}
else
{
lean_object* v___x_1511_; lean_object* v___x_1513_; 
lean_dec(v_v_1375_);
lean_dec(v_k_1374_);
v___x_1511_ = lean_box_uint64(v_k_1370_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 2, v_v_1371_);
lean_ctor_set(v___x_1379_, 1, v___x_1511_);
v___x_1513_ = v___x_1379_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v_size_1373_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v___x_1511_);
lean_ctor_set(v_reuseFailAlloc_1514_, 2, v_v_1371_);
lean_ctor_set(v_reuseFailAlloc_1514_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1514_, 4, v_r_1377_);
v___x_1513_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
return v___x_1513_;
}
}
}
else
{
lean_object* v_impl_1515_; lean_object* v___x_1516_; 
lean_dec(v_size_1373_);
v_impl_1515_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(v_k_1370_, v_v_1371_, v_l_1376_);
v___x_1516_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1377_))
{
lean_object* v_size_1517_; lean_object* v_size_1518_; lean_object* v_k_1519_; lean_object* v_v_1520_; lean_object* v_l_1521_; lean_object* v_r_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; 
v_size_1517_ = lean_ctor_get(v_r_1377_, 0);
v_size_1518_ = lean_ctor_get(v_impl_1515_, 0);
v_k_1519_ = lean_ctor_get(v_impl_1515_, 1);
v_v_1520_ = lean_ctor_get(v_impl_1515_, 2);
v_l_1521_ = lean_ctor_get(v_impl_1515_, 3);
v_r_1522_ = lean_ctor_get(v_impl_1515_, 4);
lean_inc(v_r_1522_);
v___x_1523_ = lean_unsigned_to_nat(3u);
v___x_1524_ = lean_nat_mul(v___x_1523_, v_size_1517_);
v___x_1525_ = lean_nat_dec_lt(v___x_1524_, v_size_1518_);
lean_dec(v___x_1524_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1529_; 
lean_dec(v_r_1522_);
v___x_1526_ = lean_nat_add(v___x_1516_, v_size_1518_);
v___x_1527_ = lean_nat_add(v___x_1526_, v_size_1517_);
lean_dec(v___x_1526_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 3, v_impl_1515_);
lean_ctor_set(v___x_1379_, 0, v___x_1527_);
v___x_1529_ = v___x_1379_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1527_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1530_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1530_, 3, v_impl_1515_);
lean_ctor_set(v_reuseFailAlloc_1530_, 4, v_r_1377_);
v___x_1529_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
return v___x_1529_;
}
}
else
{
lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1587_; 
lean_inc(v_l_1521_);
lean_inc(v_v_1520_);
lean_inc(v_k_1519_);
lean_inc(v_size_1518_);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_impl_1515_);
if (v_isSharedCheck_1587_ == 0)
{
lean_object* v_unused_1588_; lean_object* v_unused_1589_; lean_object* v_unused_1590_; lean_object* v_unused_1591_; lean_object* v_unused_1592_; 
v_unused_1588_ = lean_ctor_get(v_impl_1515_, 4);
lean_dec(v_unused_1588_);
v_unused_1589_ = lean_ctor_get(v_impl_1515_, 3);
lean_dec(v_unused_1589_);
v_unused_1590_ = lean_ctor_get(v_impl_1515_, 2);
lean_dec(v_unused_1590_);
v_unused_1591_ = lean_ctor_get(v_impl_1515_, 1);
lean_dec(v_unused_1591_);
v_unused_1592_ = lean_ctor_get(v_impl_1515_, 0);
lean_dec(v_unused_1592_);
v___x_1532_ = v_impl_1515_;
v_isShared_1533_ = v_isSharedCheck_1587_;
goto v_resetjp_1531_;
}
else
{
lean_dec(v_impl_1515_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1587_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v_size_1534_; lean_object* v_size_1535_; lean_object* v_k_1536_; lean_object* v_v_1537_; lean_object* v_l_1538_; lean_object* v_r_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; uint8_t v___x_1542_; 
v_size_1534_ = lean_ctor_get(v_l_1521_, 0);
v_size_1535_ = lean_ctor_get(v_r_1522_, 0);
v_k_1536_ = lean_ctor_get(v_r_1522_, 1);
v_v_1537_ = lean_ctor_get(v_r_1522_, 2);
v_l_1538_ = lean_ctor_get(v_r_1522_, 3);
v_r_1539_ = lean_ctor_get(v_r_1522_, 4);
v___x_1540_ = lean_unsigned_to_nat(2u);
v___x_1541_ = lean_nat_mul(v___x_1540_, v_size_1534_);
v___x_1542_ = lean_nat_dec_lt(v_size_1535_, v___x_1541_);
lean_dec(v___x_1541_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1571_; 
lean_inc(v_r_1539_);
lean_inc(v_l_1538_);
lean_inc(v_v_1537_);
lean_inc(v_k_1536_);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_r_1522_);
if (v_isSharedCheck_1571_ == 0)
{
lean_object* v_unused_1572_; lean_object* v_unused_1573_; lean_object* v_unused_1574_; lean_object* v_unused_1575_; lean_object* v_unused_1576_; 
v_unused_1572_ = lean_ctor_get(v_r_1522_, 4);
lean_dec(v_unused_1572_);
v_unused_1573_ = lean_ctor_get(v_r_1522_, 3);
lean_dec(v_unused_1573_);
v_unused_1574_ = lean_ctor_get(v_r_1522_, 2);
lean_dec(v_unused_1574_);
v_unused_1575_ = lean_ctor_get(v_r_1522_, 1);
lean_dec(v_unused_1575_);
v_unused_1576_ = lean_ctor_get(v_r_1522_, 0);
lean_dec(v_unused_1576_);
v___x_1544_ = v_r_1522_;
v_isShared_1545_ = v_isSharedCheck_1571_;
goto v_resetjp_1543_;
}
else
{
lean_dec(v_r_1522_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1571_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___x_1559_; lean_object* v___y_1561_; 
v___x_1546_ = lean_nat_add(v___x_1516_, v_size_1518_);
lean_dec(v_size_1518_);
v___x_1547_ = lean_nat_add(v___x_1546_, v_size_1517_);
lean_dec(v___x_1546_);
v___x_1559_ = lean_nat_add(v___x_1516_, v_size_1534_);
if (!lean_is_scalar(v_l_1538_))
{
lean_object* v_size_1569_; 
v_size_1569_ = lean_ctor_get(v_l_1538_, 0);
lean_inc(v_size_1569_);
v___y_1561_ = v_size_1569_;
goto v___jp_1560_;
}
else
{
lean_object* v___x_1570_; 
v___x_1570_ = lean_unsigned_to_nat(0u);
v___y_1561_ = v___x_1570_;
goto v___jp_1560_;
}
v___jp_1548_:
{
lean_object* v___x_1552_; lean_object* v___x_1554_; 
v___x_1552_ = lean_nat_add(v___y_1549_, v___y_1551_);
lean_dec(v___y_1551_);
lean_dec(v___y_1549_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 4, v_r_1377_);
lean_ctor_set(v___x_1544_, 3, v_r_1539_);
lean_ctor_set(v___x_1544_, 2, v_v_1375_);
lean_ctor_set(v___x_1544_, 1, v_k_1374_);
lean_ctor_set(v___x_1544_, 0, v___x_1552_);
v___x_1554_ = v___x_1544_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v___x_1552_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1558_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1558_, 3, v_r_1539_);
lean_ctor_set(v_reuseFailAlloc_1558_, 4, v_r_1377_);
v___x_1554_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
lean_object* v___x_1556_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 4, v___x_1554_);
lean_ctor_set(v___x_1532_, 3, v___y_1550_);
lean_ctor_set(v___x_1532_, 2, v_v_1537_);
lean_ctor_set(v___x_1532_, 1, v_k_1536_);
lean_ctor_set(v___x_1532_, 0, v___x_1547_);
v___x_1556_ = v___x_1532_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v___x_1547_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v_k_1536_);
lean_ctor_set(v_reuseFailAlloc_1557_, 2, v_v_1537_);
lean_ctor_set(v_reuseFailAlloc_1557_, 3, v___y_1550_);
lean_ctor_set(v_reuseFailAlloc_1557_, 4, v___x_1554_);
v___x_1556_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
return v___x_1556_;
}
}
}
v___jp_1560_:
{
lean_object* v___x_1562_; lean_object* v___x_1564_; 
v___x_1562_ = lean_nat_add(v___x_1559_, v___y_1561_);
lean_dec(v___y_1561_);
lean_dec(v___x_1559_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_l_1538_);
lean_ctor_set(v___x_1379_, 3, v_l_1521_);
lean_ctor_set(v___x_1379_, 2, v_v_1520_);
lean_ctor_set(v___x_1379_, 1, v_k_1519_);
lean_ctor_set(v___x_1379_, 0, v___x_1562_);
v___x_1564_ = v___x_1379_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v___x_1562_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_k_1519_);
lean_ctor_set(v_reuseFailAlloc_1568_, 2, v_v_1520_);
lean_ctor_set(v_reuseFailAlloc_1568_, 3, v_l_1521_);
lean_ctor_set(v_reuseFailAlloc_1568_, 4, v_l_1538_);
v___x_1564_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_nat_add(v___x_1516_, v_size_1517_);
if (!lean_is_scalar(v_r_1539_))
{
lean_object* v_size_1566_; 
v_size_1566_ = lean_ctor_get(v_r_1539_, 0);
lean_inc(v_size_1566_);
v___y_1549_ = v___x_1565_;
v___y_1550_ = v___x_1564_;
v___y_1551_ = v_size_1566_;
goto v___jp_1548_;
}
else
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_unsigned_to_nat(0u);
v___y_1549_ = v___x_1565_;
v___y_1550_ = v___x_1564_;
v___y_1551_ = v___x_1567_;
goto v___jp_1548_;
}
}
}
}
}
else
{
lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1582_; 
v___x_1577_ = lean_nat_add(v___x_1516_, v_size_1518_);
lean_dec(v_size_1518_);
v___x_1578_ = lean_nat_add(v___x_1577_, v_size_1517_);
lean_dec(v___x_1577_);
v___x_1579_ = lean_nat_add(v___x_1516_, v_size_1517_);
v___x_1580_ = lean_nat_add(v___x_1579_, v_size_1535_);
lean_dec(v___x_1579_);
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 4, v_r_1377_);
lean_ctor_set(v___x_1532_, 3, v_r_1522_);
lean_ctor_set(v___x_1532_, 2, v_v_1375_);
lean_ctor_set(v___x_1532_, 1, v_k_1374_);
lean_ctor_set(v___x_1532_, 0, v___x_1580_);
v___x_1582_ = v___x_1532_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1586_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1586_, 3, v_r_1522_);
lean_ctor_set(v_reuseFailAlloc_1586_, 4, v_r_1377_);
v___x_1582_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_object* v___x_1584_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1582_);
lean_ctor_set(v___x_1379_, 3, v_l_1521_);
lean_ctor_set(v___x_1379_, 2, v_v_1520_);
lean_ctor_set(v___x_1379_, 1, v_k_1519_);
lean_ctor_set(v___x_1379_, 0, v___x_1578_);
v___x_1584_ = v___x_1379_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v___x_1578_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_k_1519_);
lean_ctor_set(v_reuseFailAlloc_1585_, 2, v_v_1520_);
lean_ctor_set(v_reuseFailAlloc_1585_, 3, v_l_1521_);
lean_ctor_set(v_reuseFailAlloc_1585_, 4, v___x_1582_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
}
}
else
{
lean_object* v_l_1593_; 
v_l_1593_ = lean_ctor_get(v_impl_1515_, 3);
if (!lean_is_scalar(v_l_1593_))
{
lean_object* v_r_1594_; lean_object* v_k_1595_; lean_object* v_v_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1607_; 
lean_inc_ref(v_l_1593_);
v_r_1594_ = lean_ctor_get(v_impl_1515_, 4);
v_k_1595_ = lean_ctor_get(v_impl_1515_, 1);
v_v_1596_ = lean_ctor_get(v_impl_1515_, 2);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_impl_1515_);
if (v_isSharedCheck_1607_ == 0)
{
lean_object* v_unused_1608_; lean_object* v_unused_1609_; 
v_unused_1608_ = lean_ctor_get(v_impl_1515_, 3);
lean_dec(v_unused_1608_);
v_unused_1609_ = lean_ctor_get(v_impl_1515_, 0);
lean_dec(v_unused_1609_);
v___x_1598_ = v_impl_1515_;
v_isShared_1599_ = v_isSharedCheck_1607_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_r_1594_);
lean_inc(v_v_1596_);
lean_inc(v_k_1595_);
lean_dec(v_impl_1515_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1607_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1600_; lean_object* v___x_1602_; 
v___x_1600_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1594_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 3, v_r_1594_);
lean_ctor_set(v___x_1598_, 2, v_v_1375_);
lean_ctor_set(v___x_1598_, 1, v_k_1374_);
lean_ctor_set(v___x_1598_, 0, v___x_1516_);
v___x_1602_ = v___x_1598_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1516_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1606_, 3, v_r_1594_);
lean_ctor_set(v_reuseFailAlloc_1606_, 4, v_r_1594_);
v___x_1602_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1604_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1602_);
lean_ctor_set(v___x_1379_, 3, v_l_1593_);
lean_ctor_set(v___x_1379_, 2, v_v_1596_);
lean_ctor_set(v___x_1379_, 1, v_k_1595_);
lean_ctor_set(v___x_1379_, 0, v___x_1600_);
v___x_1604_ = v___x_1379_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v_k_1595_);
lean_ctor_set(v_reuseFailAlloc_1605_, 2, v_v_1596_);
lean_ctor_set(v_reuseFailAlloc_1605_, 3, v_l_1593_);
lean_ctor_set(v_reuseFailAlloc_1605_, 4, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
}
}
else
{
lean_object* v_r_1610_; 
v_r_1610_ = lean_ctor_get(v_impl_1515_, 4);
lean_inc(v_r_1610_);
if (!lean_is_scalar(v_r_1610_))
{
lean_object* v_k_1611_; lean_object* v_v_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1635_; 
lean_inc(v_l_1593_);
v_k_1611_ = lean_ctor_get(v_impl_1515_, 1);
v_v_1612_ = lean_ctor_get(v_impl_1515_, 2);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_impl_1515_);
if (v_isSharedCheck_1635_ == 0)
{
lean_object* v_unused_1636_; lean_object* v_unused_1637_; lean_object* v_unused_1638_; 
v_unused_1636_ = lean_ctor_get(v_impl_1515_, 4);
lean_dec(v_unused_1636_);
v_unused_1637_ = lean_ctor_get(v_impl_1515_, 3);
lean_dec(v_unused_1637_);
v_unused_1638_ = lean_ctor_get(v_impl_1515_, 0);
lean_dec(v_unused_1638_);
v___x_1614_ = v_impl_1515_;
v_isShared_1615_ = v_isSharedCheck_1635_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_v_1612_);
lean_inc(v_k_1611_);
lean_dec(v_impl_1515_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1635_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v_k_1616_; lean_object* v_v_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1631_; 
v_k_1616_ = lean_ctor_get(v_r_1610_, 1);
v_v_1617_ = lean_ctor_get(v_r_1610_, 2);
v_isSharedCheck_1631_ = !lean_is_exclusive(v_r_1610_);
if (v_isSharedCheck_1631_ == 0)
{
lean_object* v_unused_1632_; lean_object* v_unused_1633_; lean_object* v_unused_1634_; 
v_unused_1632_ = lean_ctor_get(v_r_1610_, 4);
lean_dec(v_unused_1632_);
v_unused_1633_ = lean_ctor_get(v_r_1610_, 3);
lean_dec(v_unused_1633_);
v_unused_1634_ = lean_ctor_get(v_r_1610_, 0);
lean_dec(v_unused_1634_);
v___x_1619_ = v_r_1610_;
v_isShared_1620_ = v_isSharedCheck_1631_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_v_1617_);
lean_inc(v_k_1616_);
lean_dec(v_r_1610_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1631_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1621_ = lean_unsigned_to_nat(3u);
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 4, v_l_1593_);
lean_ctor_set(v___x_1619_, 3, v_l_1593_);
lean_ctor_set(v___x_1619_, 2, v_v_1612_);
lean_ctor_set(v___x_1619_, 1, v_k_1611_);
lean_ctor_set(v___x_1619_, 0, v___x_1516_);
v___x_1623_ = v___x_1619_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___x_1516_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v_k_1611_);
lean_ctor_set(v_reuseFailAlloc_1630_, 2, v_v_1612_);
lean_ctor_set(v_reuseFailAlloc_1630_, 3, v_l_1593_);
lean_ctor_set(v_reuseFailAlloc_1630_, 4, v_l_1593_);
v___x_1623_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1625_; 
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 4, v_l_1593_);
lean_ctor_set(v___x_1614_, 2, v_v_1375_);
lean_ctor_set(v___x_1614_, 1, v_k_1374_);
lean_ctor_set(v___x_1614_, 0, v___x_1516_);
v___x_1625_ = v___x_1614_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1516_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1629_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1629_, 3, v_l_1593_);
lean_ctor_set(v_reuseFailAlloc_1629_, 4, v_l_1593_);
v___x_1625_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
lean_object* v___x_1627_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1625_);
lean_ctor_set(v___x_1379_, 3, v___x_1623_);
lean_ctor_set(v___x_1379_, 2, v_v_1617_);
lean_ctor_set(v___x_1379_, 1, v_k_1616_);
lean_ctor_set(v___x_1379_, 0, v___x_1621_);
v___x_1627_ = v___x_1379_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_k_1616_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_v_1617_);
lean_ctor_set(v_reuseFailAlloc_1628_, 3, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1628_, 4, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
}
}
}
else
{
lean_object* v___x_1639_; lean_object* v___x_1641_; 
v___x_1639_ = lean_unsigned_to_nat(2u);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_r_1610_);
lean_ctor_set(v___x_1379_, 3, v_impl_1515_);
lean_ctor_set(v___x_1379_, 0, v___x_1639_);
v___x_1641_ = v___x_1379_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1639_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1642_, 3, v_impl_1515_);
lean_ctor_set(v_reuseFailAlloc_1642_, 4, v_r_1610_);
v___x_1641_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
return v___x_1641_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1644_ = lean_unsigned_to_nat(1u);
v___x_1645_ = lean_box_uint64(v_k_1370_);
v___x_1646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1644_);
lean_ctor_set(v___x_1646_, 1, v___x_1645_);
lean_ctor_set(v___x_1646_, 2, v_v_1371_);
lean_ctor_set(v___x_1646_, 3, v_t_1372_);
lean_ctor_set(v___x_1646_, 4, v_t_1372_);
return v___x_1646_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg___boxed(lean_object* v_k_1647_, lean_object* v_v_1648_, lean_object* v_t_1649_){
_start:
{
uint64_t v_k_boxed_1650_; lean_object* v_res_1651_; 
v_k_boxed_1650_ = lean_unbox_uint64(v_k_1647_);
lean_dec_ref(v_k_1647_);
v_res_1651_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(v_k_boxed_1650_, v_v_1648_, v_t_1649_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg___lam__0(lean_object* v_wi_1652_, lean_object* v_s_1653_){
_start:
{
uint64_t v_javascriptHash_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v_javascriptHash_1654_ = lean_ctor_get_uint64(v_wi_1652_, sizeof(void*)*2);
v___x_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1655_, 0, v_wi_1652_);
v___x_1656_ = lean_box(0);
v___x_1657_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg(v_s_1653_, v_javascriptHash_1654_, v___x_1656_);
v___x_1658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1655_);
lean_ctor_set(v___x_1658_, 1, v___x_1657_);
v___x_1659_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(v_javascriptHash_1654_, v___x_1658_, v_s_1653_);
return v___x_1659_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg(lean_object* v_wi_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v___f_1664_; lean_object* v___x_1665_; lean_object* v_env_1666_; lean_object* v_nextMacroScope_1667_; lean_object* v_ngen_1668_; lean_object* v_auxDeclNGen_1669_; lean_object* v_traceState_1670_; lean_object* v_recordedDeps_1671_; lean_object* v_messages_1672_; lean_object* v_infoState_1673_; lean_object* v_snapshotTasks_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1702_; 
v___f_1664_ = lean_alloc_closure((void*)(l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1664_, 0, v_wi_1660_);
v___x_1665_ = lean_st_ref_take(v___y_1662_);
v_env_1666_ = lean_ctor_get(v___x_1665_, 0);
v_nextMacroScope_1667_ = lean_ctor_get(v___x_1665_, 1);
v_ngen_1668_ = lean_ctor_get(v___x_1665_, 2);
v_auxDeclNGen_1669_ = lean_ctor_get(v___x_1665_, 3);
v_traceState_1670_ = lean_ctor_get(v___x_1665_, 4);
v_recordedDeps_1671_ = lean_ctor_get(v___x_1665_, 6);
v_messages_1672_ = lean_ctor_get(v___x_1665_, 7);
v_infoState_1673_ = lean_ctor_get(v___x_1665_, 8);
v_snapshotTasks_1674_ = lean_ctor_get(v___x_1665_, 9);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___x_1665_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; 
v_unused_1703_ = lean_ctor_get(v___x_1665_, 5);
lean_dec(v_unused_1703_);
v___x_1676_ = v___x_1665_;
v_isShared_1677_ = v_isSharedCheck_1702_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_snapshotTasks_1674_);
lean_inc(v_infoState_1673_);
lean_inc(v_messages_1672_);
lean_inc(v_recordedDeps_1671_);
lean_inc(v_traceState_1670_);
lean_inc(v_auxDeclNGen_1669_);
lean_inc(v_ngen_1668_);
lean_inc(v_nextMacroScope_1667_);
lean_inc(v_env_1666_);
lean_dec(v___x_1665_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1702_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1682_; 
v___x_1678_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_1679_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v___x_1678_, v_env_1666_, v___f_1664_);
v___x_1680_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1);
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 5, v___x_1680_);
lean_ctor_set(v___x_1676_, 0, v___x_1679_);
v___x_1682_ = v___x_1676_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1679_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_nextMacroScope_1667_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_ngen_1668_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v_auxDeclNGen_1669_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v_traceState_1670_);
lean_ctor_set(v_reuseFailAlloc_1701_, 5, v___x_1680_);
lean_ctor_set(v_reuseFailAlloc_1701_, 6, v_recordedDeps_1671_);
lean_ctor_set(v_reuseFailAlloc_1701_, 7, v_messages_1672_);
lean_ctor_set(v_reuseFailAlloc_1701_, 8, v_infoState_1673_);
lean_ctor_set(v_reuseFailAlloc_1701_, 9, v_snapshotTasks_1674_);
v___x_1682_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v_mctx_1685_; lean_object* v_zetaDeltaFVarIds_1686_; lean_object* v_postponed_1687_; lean_object* v_diag_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1699_; 
v___x_1683_ = lean_st_ref_put(v___y_1662_, v___x_1682_);
v___x_1684_ = lean_st_ref_take(v___y_1661_);
v_mctx_1685_ = lean_ctor_get(v___x_1684_, 0);
v_zetaDeltaFVarIds_1686_ = lean_ctor_get(v___x_1684_, 2);
v_postponed_1687_ = lean_ctor_get(v___x_1684_, 3);
v_diag_1688_ = lean_ctor_get(v___x_1684_, 4);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; 
v_unused_1700_ = lean_ctor_get(v___x_1684_, 1);
lean_dec(v_unused_1700_);
v___x_1690_ = v___x_1684_;
v_isShared_1691_ = v_isSharedCheck_1699_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_diag_1688_);
lean_inc(v_postponed_1687_);
lean_inc(v_zetaDeltaFVarIds_1686_);
lean_inc(v_mctx_1685_);
lean_dec(v___x_1684_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1699_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1692_ = lean_box(0);
v___x_1693_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 1, v___x_1693_);
v___x_1695_ = v___x_1690_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_mctx_1685_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v___x_1693_);
lean_ctor_set(v_reuseFailAlloc_1698_, 2, v_zetaDeltaFVarIds_1686_);
lean_ctor_set(v_reuseFailAlloc_1698_, 3, v_postponed_1687_);
lean_ctor_set(v_reuseFailAlloc_1698_, 4, v_diag_1688_);
v___x_1695_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
lean_object* v___x_1696_; uint8_t v_tag_1697_; 
v___x_1696_ = lean_st_ref_put(v___y_1661_, v___x_1695_);
v_tag_1697_ = 0;
struct lean_results_1 _res = {v___x_1692_, v_tag_1697_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg___boxed(lean_object* v_wi_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v_res_1708_; 
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg(v_wi_1704_, v___y_1705_, v___y_1706_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec(v___y_1706_);
lean_dec(v___y_1705_);
return v_res_1708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg(lean_object* v_ext_1709_, lean_object* v_b_1710_, uint8_t v_kind_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
lean_object* v_toCold_1716_; lean_object* v_currNamespace_1717_; lean_object* v___x_1718_; lean_object* v_env_1719_; lean_object* v_nextMacroScope_1720_; lean_object* v_ngen_1721_; lean_object* v_auxDeclNGen_1722_; lean_object* v_traceState_1723_; lean_object* v_recordedDeps_1724_; lean_object* v_messages_1725_; lean_object* v_infoState_1726_; lean_object* v_snapshotTasks_1727_; lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1754_; 
v_toCold_1716_ = lean_ctor_get(v___y_1713_, 0);
v_currNamespace_1717_ = lean_ctor_get(v_toCold_1716_, 4);
v___x_1718_ = lean_st_ref_take(v___y_1714_);
v_env_1719_ = lean_ctor_get(v___x_1718_, 0);
v_nextMacroScope_1720_ = lean_ctor_get(v___x_1718_, 1);
v_ngen_1721_ = lean_ctor_get(v___x_1718_, 2);
v_auxDeclNGen_1722_ = lean_ctor_get(v___x_1718_, 3);
v_traceState_1723_ = lean_ctor_get(v___x_1718_, 4);
v_recordedDeps_1724_ = lean_ctor_get(v___x_1718_, 6);
v_messages_1725_ = lean_ctor_get(v___x_1718_, 7);
v_infoState_1726_ = lean_ctor_get(v___x_1718_, 8);
v_snapshotTasks_1727_ = lean_ctor_get(v___x_1718_, 9);
v_isSharedCheck_1754_ = !lean_is_exclusive(v___x_1718_);
if (v_isSharedCheck_1754_ == 0)
{
lean_object* v_unused_1755_; 
v_unused_1755_ = lean_ctor_get(v___x_1718_, 5);
lean_dec(v_unused_1755_);
v___x_1729_ = v___x_1718_;
v_isShared_1730_ = v_isSharedCheck_1754_;
goto v_resetjp_1728_;
}
else
{
lean_inc(v_snapshotTasks_1727_);
lean_inc(v_infoState_1726_);
lean_inc(v_messages_1725_);
lean_inc(v_recordedDeps_1724_);
lean_inc(v_traceState_1723_);
lean_inc(v_auxDeclNGen_1722_);
lean_inc(v_ngen_1721_);
lean_inc(v_nextMacroScope_1720_);
lean_inc(v_env_1719_);
lean_dec(v___x_1718_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1754_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1734_; 
lean_inc(v_currNamespace_1717_);
v___x_1731_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_1719_, v_ext_1709_, v_b_1710_, v_kind_1711_, v_currNamespace_1717_);
v___x_1732_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1);
if (v_isShared_1730_ == 0)
{
lean_ctor_set(v___x_1729_, 5, v___x_1732_);
lean_ctor_set(v___x_1729_, 0, v___x_1731_);
v___x_1734_ = v___x_1729_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1731_);
lean_ctor_set(v_reuseFailAlloc_1753_, 1, v_nextMacroScope_1720_);
lean_ctor_set(v_reuseFailAlloc_1753_, 2, v_ngen_1721_);
lean_ctor_set(v_reuseFailAlloc_1753_, 3, v_auxDeclNGen_1722_);
lean_ctor_set(v_reuseFailAlloc_1753_, 4, v_traceState_1723_);
lean_ctor_set(v_reuseFailAlloc_1753_, 5, v___x_1732_);
lean_ctor_set(v_reuseFailAlloc_1753_, 6, v_recordedDeps_1724_);
lean_ctor_set(v_reuseFailAlloc_1753_, 7, v_messages_1725_);
lean_ctor_set(v_reuseFailAlloc_1753_, 8, v_infoState_1726_);
lean_ctor_set(v_reuseFailAlloc_1753_, 9, v_snapshotTasks_1727_);
v___x_1734_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v_mctx_1737_; lean_object* v_zetaDeltaFVarIds_1738_; lean_object* v_postponed_1739_; lean_object* v_diag_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1751_; 
v___x_1735_ = lean_st_ref_put(v___y_1714_, v___x_1734_);
v___x_1736_ = lean_st_ref_take(v___y_1712_);
v_mctx_1737_ = lean_ctor_get(v___x_1736_, 0);
v_zetaDeltaFVarIds_1738_ = lean_ctor_get(v___x_1736_, 2);
v_postponed_1739_ = lean_ctor_get(v___x_1736_, 3);
v_diag_1740_ = lean_ctor_get(v___x_1736_, 4);
v_isSharedCheck_1751_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1751_ == 0)
{
lean_object* v_unused_1752_; 
v_unused_1752_ = lean_ctor_get(v___x_1736_, 1);
lean_dec(v_unused_1752_);
v___x_1742_ = v___x_1736_;
v_isShared_1743_ = v_isSharedCheck_1751_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_diag_1740_);
lean_inc(v_postponed_1739_);
lean_inc(v_zetaDeltaFVarIds_1738_);
lean_inc(v_mctx_1737_);
lean_dec(v___x_1736_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1751_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1747_; 
v___x_1744_ = lean_box(0);
v___x_1745_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7);
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 1, v___x_1745_);
v___x_1747_ = v___x_1742_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v_mctx_1737_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v___x_1745_);
lean_ctor_set(v_reuseFailAlloc_1750_, 2, v_zetaDeltaFVarIds_1738_);
lean_ctor_set(v_reuseFailAlloc_1750_, 3, v_postponed_1739_);
lean_ctor_set(v_reuseFailAlloc_1750_, 4, v_diag_1740_);
v___x_1747_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v___x_1748_; uint8_t v_tag_1749_; 
v___x_1748_ = lean_st_ref_put(v___y_1712_, v___x_1747_);
v_tag_1749_ = 0;
struct lean_results_1 _res = {v___x_1744_, v_tag_1749_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg___boxed(lean_object* v_ext_1756_, lean_object* v_b_1757_, lean_object* v_kind_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
uint8_t v_kind_boxed_1763_; lean_object* v_res_1764_; 
v_kind_boxed_1763_ = lean_unbox(v_kind_1758_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg(v_ext_1756_, v_b_1757_, v_kind_boxed_1763_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
return v_res_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetScoped___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__5(uint64_t v_h_1765_, lean_object* v_n_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; uint8_t v___x_1777_; 
v___x_1774_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_1775_ = lean_box_uint64(v_h_1765_);
v___x_1776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1775_);
lean_ctor_set(v___x_1776_, 1, v_n_1766_);
v___x_1777_ = 2;
return l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg(v___x_1774_, v___x_1776_, v___x_1777_, v___y_1770_, v___y_1771_, v___y_1772_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__5___boxed(lean_object* v_h_1780_, lean_object* v_n_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
uint64_t v_h_boxed_1789_; lean_object* v_res_1790_; 
v_h_boxed_1789_ = lean_unbox_uint64(v_h_1780_);
lean_dec_ref(v_h_1780_);
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetScoped___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__5(v_h_boxed_1789_, v_n_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_);
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
lean_dec(v___y_1785_);
lean_dec_ref(v___y_1784_);
lean_dec(v___y_1783_);
lean_dec_ref(v___y_1782_);
return v_res_1790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4(uint64_t v_h_1791_, lean_object* v_n_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v___x_1803_; 
v___x_1800_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_1801_ = lean_box_uint64(v_h_1791_);
v___x_1802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
lean_ctor_set(v___x_1802_, 1, v_n_1792_);
v___x_1803_ = 0;
return l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg(v___x_1800_, v___x_1802_, v___x_1803_, v___y_1796_, v___y_1797_, v___y_1798_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4___boxed(lean_object* v_h_1806_, lean_object* v_n_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
uint64_t v_h_boxed_1815_; lean_object* v_res_1816_; 
v_h_boxed_1815_ = lean_unbox_uint64(v_h_1806_);
lean_dec_ref(v_h_1806_);
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4(v_h_boxed_1815_, v_n_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v_res_1816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1816_, 0, _res.v0);
}
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
return v_res_1816_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0(lean_object* v_env_1817_, lean_object* v_nm_1818_){
_start:
{
uint8_t v___x_1819_; uint8_t v___x_1820_; 
v___x_1819_ = 1;
v___x_1820_ = l_Lean_Environment_contains(v_env_1817_, v_nm_1818_, v___x_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0___boxed(lean_object* v_env_1821_, lean_object* v_nm_1822_){
_start:
{
uint8_t v_res_1823_; lean_object* v_r_1824_; 
v_res_1823_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0(v_env_1821_, v_nm_1822_);
lean_dec(v_nm_1822_);
lean_dec_ref(v_env_1821_);
v_r_1824_ = lean_box(v_res_1823_);
return v_r_1824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__1(lean_object* v_env_1825_, lean_object* v_declName_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
uint8_t v___x_1829_; lean_object* v_env_1830_; uint8_t v___x_1831_; 
v___x_1829_ = 0;
v_env_1830_ = l_Lean_Environment_setExporting(v_env_1825_, v___x_1829_);
v___x_1831_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0(v_env_1830_, v_declName_1826_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; uint8_t v___x_1833_; 
lean_inc(v_declName_1826_);
v___x_1832_ = l_Lean_mkPrivateName(v_env_1830_, v_declName_1826_);
v___x_1833_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0(v_env_1830_, v___x_1832_);
lean_dec(v___x_1832_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; 
v___x_1834_ = l_Lean_privateToUserName_x3f(v_declName_1826_);
if (!lean_is_scalar(v___x_1834_))
{
lean_object* v_val_1837_; uint8_t v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; 
v_val_1837_ = lean_ctor_get(v___x_1834_, 0);
lean_inc(v_val_1837_);
lean_dec_ref_known(v___x_1834_, 1);
v___x_1838_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__0(v_env_1830_, v_val_1837_);
lean_dec(v_val_1837_);
lean_dec_ref(v_env_1830_);
v___x_1839_ = lean_box(v___x_1838_);
v___x_1840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1839_);
lean_ctor_set(v___x_1840_, 1, v___y_1828_);
return v___x_1840_;
}
else
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
lean_dec_ref(v_env_1830_);
v___x_1835_ = lean_box(v___x_1833_);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
lean_ctor_set(v___x_1836_, 1, v___y_1828_);
return v___x_1836_;
}
}
else
{
lean_object* v___x_1841_; lean_object* v___x_1842_; 
lean_dec_ref(v_env_1830_);
lean_dec(v_declName_1826_);
v___x_1841_ = lean_box(v___x_1833_);
v___x_1842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1841_);
lean_ctor_set(v___x_1842_, 1, v___y_1828_);
return v___x_1842_;
}
}
else
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
lean_dec_ref(v_env_1830_);
lean_dec(v_declName_1826_);
v___x_1843_ = lean_box(v___x_1831_);
v___x_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1843_);
lean_ctor_set(v___x_1844_, 1, v___y_1828_);
return v___x_1844_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__1___boxed(lean_object* v_env_1845_, lean_object* v_declName_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
lean_object* v_res_1849_; 
v_res_1849_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__1(v_env_1845_, v_declName_1846_, v___y_1847_, v___y_1848_);
lean_dec_ref(v___y_1847_);
return v_res_1849_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18(lean_object* v_msgData_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_){
_start:
{
lean_object* v___x_1856_; lean_object* v_env_1857_; uint8_t v___x_1858_; lean_object* v_env_1859_; lean_object* v___x_1860_; lean_object* v_toCold_1861_; lean_object* v_mctx_1862_; lean_object* v_lctx_1863_; lean_object* v_options_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; uint8_t v_tag_1867_; 
v___x_1856_ = lean_st_ref_get(v___y_1854_);
v_env_1857_ = lean_ctor_get(v___x_1856_, 0);
lean_inc_ref(v_env_1857_);
lean_dec(v___x_1856_);
v___x_1858_ = 0;
v_env_1859_ = l_Lean_Environment_setRecordingDeps(v_env_1857_, v___x_1858_);
v___x_1860_ = lean_st_ref_get(v___y_1852_);
v_toCold_1861_ = lean_ctor_get(v___y_1853_, 0);
v_mctx_1862_ = lean_ctor_get(v___x_1860_, 0);
lean_inc_ref(v_mctx_1862_);
lean_dec(v___x_1860_);
v_lctx_1863_ = lean_ctor_get(v___y_1851_, 2);
v_options_1864_ = lean_ctor_get(v_toCold_1861_, 2);
lean_inc_ref(v_options_1864_);
lean_inc_ref(v_lctx_1863_);
v___x_1865_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1865_, 0, v_env_1859_);
lean_ctor_set(v___x_1865_, 1, v_mctx_1862_);
lean_ctor_set(v___x_1865_, 2, v_lctx_1863_);
lean_ctor_set(v___x_1865_, 3, v_options_1864_);
v___x_1866_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1865_);
lean_ctor_set(v___x_1866_, 1, v_msgData_1850_);
v_tag_1867_ = 0;
struct lean_results_1 _res = {v___x_1866_, v_tag_1867_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18___boxed(lean_object* v_msgData_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18(v_msgData_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg(lean_object* v_cls_1877_, lean_object* v_msg_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_){
_start:
{
lean_object* v_ref_1884_; lean_object* v___y_1885_; uint8_t v___y_1886_; lean_object* v___x_1887_; lean_object* v_traceState_1888_; lean_object* v_env_1889_; lean_object* v_nextMacroScope_1890_; lean_object* v_ngen_1891_; lean_object* v_auxDeclNGen_1892_; lean_object* v_cache_1893_; lean_object* v_recordedDeps_1894_; lean_object* v_messages_1895_; lean_object* v_infoState_1896_; lean_object* v_snapshotTasks_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1925_; 
v_ref_1884_ = lean_ctor_get(v___y_1881_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18(v_msg_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
v___x_1887_ = lean_st_ref_take(v___y_1882_);
v_traceState_1888_ = lean_ctor_get(v___x_1887_, 4);
v_env_1889_ = lean_ctor_get(v___x_1887_, 0);
v_nextMacroScope_1890_ = lean_ctor_get(v___x_1887_, 1);
v_ngen_1891_ = lean_ctor_get(v___x_1887_, 2);
v_auxDeclNGen_1892_ = lean_ctor_get(v___x_1887_, 3);
v_cache_1893_ = lean_ctor_get(v___x_1887_, 5);
v_recordedDeps_1894_ = lean_ctor_get(v___x_1887_, 6);
v_messages_1895_ = lean_ctor_get(v___x_1887_, 7);
v_infoState_1896_ = lean_ctor_get(v___x_1887_, 8);
v_snapshotTasks_1897_ = lean_ctor_get(v___x_1887_, 9);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1887_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1899_ = v___x_1887_;
v_isShared_1900_ = v_isSharedCheck_1925_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_snapshotTasks_1897_);
lean_inc(v_infoState_1896_);
lean_inc(v_messages_1895_);
lean_inc(v_recordedDeps_1894_);
lean_inc(v_cache_1893_);
lean_inc(v_traceState_1888_);
lean_inc(v_auxDeclNGen_1892_);
lean_inc(v_ngen_1891_);
lean_inc(v_nextMacroScope_1890_);
lean_inc(v_env_1889_);
lean_dec(v___x_1887_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1925_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
uint64_t v_tid_1901_; lean_object* v_traces_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1924_; 
v_tid_1901_ = lean_ctor_get_uint64(v_traceState_1888_, sizeof(void*)*1);
v_traces_1902_ = lean_ctor_get(v_traceState_1888_, 0);
v_isSharedCheck_1924_ = !lean_is_exclusive(v_traceState_1888_);
if (v_isSharedCheck_1924_ == 0)
{
v___x_1904_ = v_traceState_1888_;
v_isShared_1905_ = v_isSharedCheck_1924_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_traces_1902_);
lean_dec(v_traceState_1888_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1924_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; double v___x_1908_; uint8_t v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1917_; 
v___x_1906_ = lean_box(0);
v___x_1907_ = lean_box(0);
v___x_1908_ = lean_float_of_bits(0ULL);
v___x_1909_ = 0;
v___x_1910_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__34));
v___x_1911_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1911_, 0, v_cls_1877_);
lean_ctor_set(v___x_1911_, 1, v___x_1907_);
lean_ctor_set(v___x_1911_, 2, v___x_1910_);
lean_ctor_set_float(v___x_1911_, sizeof(void*)*3, v___x_1908_);
lean_ctor_set_float(v___x_1911_, sizeof(void*)*3 + 8, v___x_1908_);
lean_ctor_set_uint8(v___x_1911_, sizeof(void*)*3 + 16, v___x_1909_);
v___x_1912_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg___closed__0));
v___x_1913_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1911_);
lean_ctor_set(v___x_1913_, 1, v___y_1885_);
lean_ctor_set(v___x_1913_, 2, v___x_1912_);
lean_inc(v_ref_1884_);
v___x_1914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1914_, 0, v_ref_1884_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = l_Lean_PersistentArray_push___redArg(v_traces_1902_, v___x_1914_);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v___x_1915_);
v___x_1917_ = v___x_1904_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v___x_1915_);
lean_ctor_set_uint64(v_reuseFailAlloc_1923_, sizeof(void*)*1, v_tid_1901_);
v___x_1917_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1919_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 4, v___x_1917_);
v___x_1919_ = v___x_1899_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_env_1889_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_nextMacroScope_1890_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v_ngen_1891_);
lean_ctor_set(v_reuseFailAlloc_1922_, 3, v_auxDeclNGen_1892_);
lean_ctor_set(v_reuseFailAlloc_1922_, 4, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1922_, 5, v_cache_1893_);
lean_ctor_set(v_reuseFailAlloc_1922_, 6, v_recordedDeps_1894_);
lean_ctor_set(v_reuseFailAlloc_1922_, 7, v_messages_1895_);
lean_ctor_set(v_reuseFailAlloc_1922_, 8, v_infoState_1896_);
lean_ctor_set(v_reuseFailAlloc_1922_, 9, v_snapshotTasks_1897_);
v___x_1919_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
lean_object* v___x_1920_; uint8_t v_tag_1921_; 
v___x_1920_ = lean_st_ref_put(v___y_1882_, v___x_1919_);
v_tag_1921_ = 0;
struct lean_results_1 _res = {v___x_1906_, v_tag_1921_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg___boxed(lean_object* v_cls_1926_, lean_object* v_msg_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
lean_object* v_res_1933_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg(v_cls_1926_, v_msg_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_);
v_res_1933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1933_, 0, _res.v0);
}
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
return v_res_1933_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5(lean_object* v_as_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_){
_start:
{
if (!lean_is_scalar(v_as_1937_))
{
lean_object* v_toCold_1947_; lean_object* v_options_1948_; uint8_t v_hasTrace_1949_; 
v_toCold_1947_ = lean_ctor_get(v___y_1942_, 0);
v_options_1948_ = lean_ctor_get(v_toCold_1947_, 2);
v_hasTrace_1949_ = lean_ctor_get_uint8(v_options_1948_, sizeof(void*)*1);
if (v_hasTrace_1949_ == 0)
{
lean_object* v_tail_1950_; 
v_tail_1950_ = lean_ctor_get(v_as_1937_, 1);
lean_inc(v_tail_1950_);
lean_dec_ref_known(v_as_1937_, 2);
v_as_1937_ = v_tail_1950_;
goto _start;
}
else
{
lean_object* v_head_1953_; lean_object* v_tail_1954_; lean_object* v_fst_1955_; lean_object* v_snd_1956_; lean_object* v_inheritedTraceOptions_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; uint8_t v___x_1960_; 
v_head_1953_ = lean_ctor_get(v_as_1937_, 0);
lean_inc(v_head_1953_);
v_tail_1954_ = lean_ctor_get(v_as_1937_, 1);
lean_inc(v_tail_1954_);
lean_dec_ref_known(v_as_1937_, 2);
v_fst_1955_ = lean_ctor_get(v_head_1953_, 0);
lean_inc_n(v_fst_1955_, 2);
v_snd_1956_ = lean_ctor_get(v_head_1953_, 1);
lean_inc(v_snd_1956_);
lean_dec(v_head_1953_);
v_inheritedTraceOptions_1957_ = lean_ctor_get(v_toCold_1947_, 11);
v___x_1958_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__1));
v___x_1959_ = l_Lean_Name_append(v___x_1958_, v_fst_1955_);
v___x_1960_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1957_, v_options_1948_, v___x_1959_);
lean_dec(v___x_1959_);
if (v___x_1960_ == 0)
{
lean_dec(v_snd_1956_);
lean_dec(v_fst_1955_);
v_as_1937_ = v_tail_1954_;
goto _start;
}
else
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___y_1965_; uint8_t v___y_1966_; 
v___x_1963_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1963_, 0, v_snd_1956_);
v___x_1964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1963_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg(v_fst_1955_, v___x_1964_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
v___y_1965_ = _res.v0;
v___y_1966_ = _res.v1;
}
if (v___y_1966_ == 0)
{
lean_dec(v___y_1965_);
v_as_1937_ = v_tail_1954_;
goto _start;
}
else
{
lean_dec(v_tail_1954_);
struct lean_results_1 _res = {v___y_1965_, v___y_1966_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1945_; uint8_t v_tag_1946_; 
v___x_1945_ = lean_box(0);
v_tag_1946_ = 0;
struct lean_results_1 _res = {v___x_1945_, v_tag_1946_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___boxed(lean_object* v_as_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
lean_object* v_res_1977_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5(v_as_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v_res_1977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1977_, 0, _res.v0);
}
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
return v_res_1977_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg(lean_object* v_x_1978_, lean_object* v___y_1979_){
_start:
{
if (lean_ptr_tag(v_x_1978_) == 0)
{
lean_object* v_a_1980_; lean_object* v___x_1981_; 
v_a_1980_ = lean_ctor_get(v_x_1978_, 0);
lean_inc(v_a_1980_);
v___x_1981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1981_, 0, v_a_1980_);
lean_ctor_set(v___x_1981_, 1, v___y_1979_);
return v___x_1981_;
}
else
{
lean_object* v_a_1982_; lean_object* v___x_1983_; 
v_a_1982_ = lean_ctor_get(v_x_1978_, 0);
lean_inc(v_a_1982_);
v___x_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1983_, 0, v_a_1982_);
lean_ctor_set(v___x_1983_, 1, v___y_1979_);
return v___x_1983_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg___boxed(lean_object* v_x_1984_, lean_object* v___y_1985_){
_start:
{
lean_object* v_res_1986_; 
v_res_1986_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg(v_x_1984_, v___y_1985_);
lean_dec_ref(v_x_1984_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__2(lean_object* v_env_1987_, lean_object* v_stx_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_1987_, v_stx_1988_, v___y_1989_, v___y_1990_);
if (lean_ptr_tag(v___x_1991_) == 0)
{
lean_object* v_a_1992_; 
v_a_1992_ = lean_ctor_get(v___x_1991_, 0);
lean_inc(v_a_1992_);
if (!lean_is_scalar(v_a_1992_))
{
lean_object* v_val_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2031_; 
v_val_2003_ = lean_ctor_get(v_a_1992_, 0);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_a_1992_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2005_ = v_a_1992_;
v_isShared_2006_ = v_isSharedCheck_2031_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_val_2003_);
lean_dec(v_a_1992_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2031_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v_snd_2007_; 
v_snd_2007_ = lean_ctor_get(v_val_2003_, 1);
lean_inc(v_snd_2007_);
lean_dec(v_val_2003_);
if (lean_obj_tag(v_snd_2007_) == 0)
{
lean_object* v_a_2008_; lean_object* v_a_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2017_; 
lean_del_object(v___x_2005_);
v_a_2008_ = lean_ctor_get(v___x_1991_, 1);
lean_inc(v_a_2008_);
lean_dec_ref_known(v___x_1991_, 2);
v_a_2009_ = lean_ctor_get(v_snd_2007_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v_snd_2007_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2011_ = v_snd_2007_;
v_isShared_2012_ = v_isSharedCheck_2017_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_a_2009_);
lean_dec(v_snd_2007_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2017_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2014_; 
if (v_isShared_2012_ == 0)
{
v___x_2014_ = v___x_2011_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_a_2009_);
v___x_2014_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_2015_; 
v___x_2015_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg(v___x_2014_, v_a_2008_);
lean_dec_ref(v___x_2014_);
return v___x_2015_;
}
}
}
else
{
lean_object* v_a_2018_; lean_object* v_a_2019_; lean_object* v___x_2021_; uint8_t v_isShared_2022_; uint8_t v_isSharedCheck_2030_; 
v_a_2018_ = lean_ctor_get(v___x_1991_, 1);
lean_inc(v_a_2018_);
lean_dec_ref_known(v___x_1991_, 2);
v_a_2019_ = lean_ctor_get(v_snd_2007_, 0);
v_isSharedCheck_2030_ = !lean_is_exclusive(v_snd_2007_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2021_ = v_snd_2007_;
v_isShared_2022_ = v_isSharedCheck_2030_;
goto v_resetjp_2020_;
}
else
{
lean_inc(v_a_2019_);
lean_dec(v_snd_2007_);
v___x_2021_ = lean_box(0);
v_isShared_2022_ = v_isSharedCheck_2030_;
goto v_resetjp_2020_;
}
v_resetjp_2020_:
{
lean_object* v___x_2024_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 0, v_a_2019_);
v___x_2024_ = v___x_2005_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_a_2019_);
v___x_2024_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2026_; 
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 0, v___x_2024_);
v___x_2026_ = v___x_2021_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v___x_2024_);
v___x_2026_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; 
v___x_2027_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg(v___x_2026_, v_a_2018_);
lean_dec_ref(v___x_2026_);
return v___x_2027_;
}
}
}
}
}
}
else
{
lean_object* v_a_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2001_; 
v_a_1993_ = lean_ctor_get(v___x_1991_, 1);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___x_1991_);
if (v_isSharedCheck_2001_ == 0)
{
lean_object* v_unused_2002_; 
v_unused_2002_ = lean_ctor_get(v___x_1991_, 0);
lean_dec(v_unused_2002_);
v___x_1995_ = v___x_1991_;
v_isShared_1996_ = v_isSharedCheck_2001_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_a_1993_);
lean_dec(v___x_1991_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2001_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1997_; lean_object* v___x_1999_; 
v___x_1997_ = lean_box(0);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 0, v___x_1997_);
v___x_1999_ = v___x_1995_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v___x_1997_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_a_1993_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
}
else
{
lean_object* v_a_2032_; lean_object* v_a_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2040_; 
v_a_2032_ = lean_ctor_get(v___x_1991_, 0);
v_a_2033_ = lean_ctor_get(v___x_1991_, 1);
v_isSharedCheck_2040_ = !lean_is_exclusive(v___x_1991_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2035_ = v___x_1991_;
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_a_2033_);
lean_inc(v_a_2032_);
lean_dec(v___x_1991_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2038_; 
if (v_isShared_2036_ == 0)
{
v___x_2038_ = v___x_2035_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v_a_2032_);
lean_ctor_set(v_reuseFailAlloc_2039_, 1, v_a_2033_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
return v___x_2038_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__2___boxed(lean_object* v_env_2041_, lean_object* v_stx_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v_res_2045_; 
v_res_2045_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__2(v_env_2041_, v_stx_2042_, v___y_2043_, v___y_2044_);
lean_dec_ref(v___y_2043_);
lean_dec_ref(v_env_2041_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25(lean_object* v_x_2053_, lean_object* v_x_2054_){
_start:
{
if (!lean_is_scalar(v_x_2054_))
{
lean_object* v_head_2055_; lean_object* v_tail_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2078_; 
v_head_2055_ = lean_ctor_get(v_x_2054_, 0);
v_tail_2056_ = lean_ctor_get(v_x_2054_, 1);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_x_2054_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_2058_ = v_x_2054_;
v_isShared_2059_ = v_isSharedCheck_2078_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_tail_2056_);
lean_inc(v_head_2055_);
lean_dec(v_x_2054_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2078_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v_before_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2076_; 
v_before_2060_ = lean_ctor_get(v_head_2055_, 0);
v_isSharedCheck_2076_ = !lean_is_exclusive(v_head_2055_);
if (v_isSharedCheck_2076_ == 0)
{
lean_object* v_unused_2077_; 
v_unused_2077_ = lean_ctor_get(v_head_2055_, 1);
lean_dec(v_unused_2077_);
v___x_2062_ = v_head_2055_;
v_isShared_2063_ = v_isSharedCheck_2076_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_before_2060_);
lean_dec(v_head_2055_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2076_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v___x_2064_; lean_object* v___x_2066_; 
v___x_2064_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__0));
if (v_isShared_2063_ == 0)
{
lean_ctor_set_tag(v___x_2062_, 8);
lean_ctor_set(v___x_2062_, 1, v___x_2064_);
lean_ctor_set(v___x_2062_, 0, v_x_2053_);
v___x_2066_ = v___x_2062_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v_x_2053_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v___x_2064_);
v___x_2066_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__3));
if (v_isShared_2059_ == 0)
{
lean_ctor_set_tag(v___x_2058_, 8);
lean_ctor_set(v___x_2058_, 1, v___x_2067_);
lean_ctor_set(v___x_2058_, 0, v___x_2066_);
v___x_2069_ = v___x_2058_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v___x_2066_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2070_ = l_Lean_MessageData_ofSyntax(v_before_2060_);
v___x_2071_ = l_Lean_indentD(v___x_2070_);
v___x_2072_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2069_);
lean_ctor_set(v___x_2072_, 1, v___x_2071_);
v_x_2053_ = v___x_2072_;
v_x_2054_ = v_tail_2056_;
goto _start;
}
}
}
}
}
else
{
return v_x_2053_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__24(lean_object* v_opts_2079_, lean_object* v_opt_2080_){
_start:
{
lean_object* v_name_2081_; lean_object* v_defValue_2082_; lean_object* v_map_2083_; lean_object* v___x_2084_; 
v_name_2081_ = lean_ctor_get(v_opt_2080_, 0);
v_defValue_2082_ = lean_ctor_get(v_opt_2080_, 1);
v_map_2083_ = lean_ctor_get(v_opts_2079_, 0);
v___x_2084_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2083_, v_name_2081_);
if (!lean_is_scalar(v___x_2084_))
{
lean_object* v_val_2086_; 
v_val_2086_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_val_2086_);
lean_dec_ref_known(v___x_2084_, 1);
if (lean_obj_tag(v_val_2086_) == 1)
{
uint8_t v_v_2087_; 
v_v_2087_ = lean_ctor_get_uint8(v_val_2086_, 0);
lean_dec_ref_known(v_val_2086_, 0);
return v_v_2087_;
}
else
{
uint8_t v___x_2088_; 
lean_dec(v_val_2086_);
v___x_2088_ = lean_unbox(v_defValue_2082_);
return v___x_2088_;
}
}
else
{
uint8_t v___x_2085_; 
v___x_2085_ = lean_unbox(v_defValue_2082_);
return v___x_2085_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__24___boxed(lean_object* v_opts_2089_, lean_object* v_opt_2090_){
_start:
{
uint8_t v_res_2091_; lean_object* v_r_2092_; 
v_res_2091_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__24(v_opts_2089_, v_opt_2090_);
lean_dec_ref(v_opt_2090_);
lean_dec_ref(v_opts_2089_);
v_r_2092_ = lean_box(v_res_2091_);
return v_r_2092_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg(lean_object* v_msgData_2098_, lean_object* v_macroStack_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; uint8_t v___x_2104_; 
v___x_2102_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2100_);
v___x_2103_ = l_Lean_Elab_pp_macroStack;
v___x_2104_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__24(v___x_2102_, v___x_2103_);
lean_dec_ref(v___x_2102_);
if (v___x_2104_ == 0)
{
uint8_t v_tag_2105_; 
lean_dec(v_macroStack_2099_);
v_tag_2105_ = 0;
struct lean_results_1 _res = {v_msgData_2098_, v_tag_2105_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_2099_))
{
lean_object* v_head_2107_; lean_object* v_after_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2123_; 
v_head_2107_ = lean_ctor_get(v_macroStack_2099_, 0);
lean_inc(v_head_2107_);
v_after_2108_ = lean_ctor_get(v_head_2107_, 1);
v_isSharedCheck_2123_ = !lean_is_exclusive(v_head_2107_);
if (v_isSharedCheck_2123_ == 0)
{
lean_object* v_unused_2124_; 
v_unused_2124_ = lean_ctor_get(v_head_2107_, 0);
lean_dec(v_unused_2124_);
v___x_2110_ = v_head_2107_;
v_isShared_2111_ = v_isSharedCheck_2123_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_after_2108_);
lean_dec(v_head_2107_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2123_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2112_; lean_object* v___x_2114_; 
v___x_2112_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25___closed__0));
if (v_isShared_2111_ == 0)
{
lean_ctor_set_tag(v___x_2110_, 8);
lean_ctor_set(v___x_2110_, 1, v___x_2112_);
lean_ctor_set(v___x_2110_, 0, v_msgData_2098_);
v___x_2114_ = v___x_2110_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_msgData_2098_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v___x_2112_);
v___x_2114_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v_msgData_2119_; lean_object* v___x_2120_; uint8_t v_tag_2121_; 
v___x_2115_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___closed__2));
v___x_2116_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2114_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
v___x_2117_ = l_Lean_MessageData_ofSyntax(v_after_2108_);
v___x_2118_ = l_Lean_indentD(v___x_2117_);
v_msgData_2119_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_2119_, 0, v___x_2116_);
lean_ctor_set(v_msgData_2119_, 1, v___x_2118_);
v___x_2120_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19_spec__25(v_msgData_2119_, v_macroStack_2099_);
v_tag_2121_ = 0;
struct lean_results_1 _res = {v___x_2120_, v_tag_2121_};
return _res;
}
}
}
else
{
uint8_t v_tag_2106_; 
v_tag_2106_ = 0;
struct lean_results_1 _res = {v_msgData_2098_, v_tag_2106_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg___boxed(lean_object* v_msgData_2125_, lean_object* v_macroStack_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
lean_object* v_res_2129_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg(v_msgData_2125_, v_macroStack_2126_, v___y_2127_);
v_res_2129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2129_, 0, _res.v0);
}
lean_dec_ref(v___y_2127_);
return v_res_2129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(lean_object* v_msg_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
lean_object* v_ref_2138_; lean_object* v_macroStack_2139_; lean_object* v___x_2140_; lean_object* v___y_2141_; uint8_t v___y_2142_; lean_object* v___y_2143_; uint8_t v___y_2144_; lean_object* v___x_2145_; uint8_t v_tag_2146_; 
v_ref_2138_ = lean_ctor_get(v___y_2135_, 2);
v_macroStack_2139_ = lean_ctor_get(v___y_2131_, 1);
v___x_2140_ = l_Lean_Elab_getBetterRef(v_ref_2138_, v_macroStack_2139_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__18(v_msg_2130_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
v___y_2141_ = _res.v0;
v___y_2142_ = _res.v1;
}
lean_inc(v_macroStack_2139_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg(v___y_2141_, v_macroStack_2139_, v___y_2135_);
v___y_2143_ = _res.v0;
v___y_2144_ = _res.v1;
}
v___x_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2140_);
lean_ctor_set(v___x_2145_, 1, v___y_2143_);
v_tag_2146_ = 1;
struct lean_results_1 _res = {v___x_2145_, v_tag_2146_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg___boxed(lean_object* v_msg_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(v_msg_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec(v___y_2149_);
lean_dec_ref(v___y_2148_);
return v_res_2155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg(lean_object* v_ref_2156_, lean_object* v_msg_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v_toCold_2165_; lean_object* v_currRecDepth_2166_; lean_object* v_ref_2167_; uint16_t v_optionFlags_2168_; uint8_t v_suppressElabErrors_2169_; uint8_t v_checkDeprecated_2170_; uint8_t v_isRecordingDeps_2171_; lean_object* v_ref_2172_; lean_object* v___x_2173_; lean_object* v___y_2174_; uint8_t v___y_2175_; 
v_toCold_2165_ = lean_ctor_get(v___y_2162_, 0);
v_currRecDepth_2166_ = lean_ctor_get(v___y_2162_, 1);
v_ref_2167_ = lean_ctor_get(v___y_2162_, 2);
v_optionFlags_2168_ = lean_ctor_get_uint16(v___y_2162_, sizeof(void*)*3);
v_suppressElabErrors_2169_ = lean_ctor_get_uint8(v___y_2162_, sizeof(void*)*3 + 2);
v_checkDeprecated_2170_ = lean_ctor_get_uint8(v___y_2162_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2171_ = lean_ctor_get_uint8(v___y_2162_, sizeof(void*)*3 + 4);
v_ref_2172_ = l_Lean_replaceRef(v_ref_2156_, v_ref_2167_);
lean_inc(v_currRecDepth_2166_);
lean_inc_ref(v_toCold_2165_);
v___x_2173_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2173_, 0, v_toCold_2165_);
lean_ctor_set(v___x_2173_, 1, v_currRecDepth_2166_);
lean_ctor_set(v___x_2173_, 2, v_ref_2172_);
lean_ctor_set_uint16(v___x_2173_, sizeof(void*)*3, v_optionFlags_2168_);
lean_ctor_set_uint8(v___x_2173_, sizeof(void*)*3 + 2, v_suppressElabErrors_2169_);
lean_ctor_set_uint8(v___x_2173_, sizeof(void*)*3 + 3, v_checkDeprecated_2170_);
lean_ctor_set_uint8(v___x_2173_, sizeof(void*)*3 + 4, v_isRecordingDeps_2171_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(v_msg_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___x_2173_, v___y_2163_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
lean_dec_ref_known(v___x_2173_, 3);
struct lean_results_1 _res = {v___y_2174_, v___y_2175_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg___boxed(lean_object* v_ref_2176_, lean_object* v_msg_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
lean_object* v_res_2185_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg(v_ref_2176_, v_msg_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_);
v_res_2185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2185_, 0, _res.v0);
}
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
lean_dec(v___y_2181_);
lean_dec_ref(v___y_2180_);
lean_dec(v___y_2179_);
lean_dec_ref(v___y_2178_);
lean_dec(v_ref_2176_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__5(lean_object* v_env_2186_, lean_object* v_currNamespace_2187_, lean_object* v_openDecls_2188_, lean_object* v_n_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2192_ = l_Lean_ResolveName_resolveNamespace(v_env_2186_, v_currNamespace_2187_, v_openDecls_2188_, v_n_2189_);
v___x_2193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2192_);
lean_ctor_set(v___x_2193_, 1, v___y_2191_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__5___boxed(lean_object* v_env_2194_, lean_object* v_currNamespace_2195_, lean_object* v_openDecls_2196_, lean_object* v_n_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__5(v_env_2194_, v_currNamespace_2195_, v_openDecls_2196_, v_n_2197_, v___y_2198_, v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v_env_2194_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__4(lean_object* v_env_2201_, lean_object* v___x_2202_, lean_object* v_currNamespace_2203_, lean_object* v_openDecls_2204_, lean_object* v_n_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; 
v___x_2208_ = l_Lean_ResolveName_resolveGlobalName(v_env_2201_, v___x_2202_, v_currNamespace_2203_, v_openDecls_2204_, v_n_2205_);
v___x_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2208_);
lean_ctor_set(v___x_2209_, 1, v___y_2207_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__4___boxed(lean_object* v_env_2210_, lean_object* v___x_2211_, lean_object* v_currNamespace_2212_, lean_object* v_openDecls_2213_, lean_object* v_n_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_){
_start:
{
lean_object* v_res_2217_; 
v_res_2217_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__4(v_env_2210_, v___x_2211_, v_currNamespace_2212_, v_openDecls_2213_, v_n_2214_, v___y_2215_, v___y_2216_);
lean_dec_ref(v___y_2215_);
lean_dec_ref(v___x_2211_);
lean_dec_ref(v_env_2210_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___lam__0(lean_object* v_addEntryFn_2218_, lean_object* v_entry_2219_, lean_object* v_s_2220_){
_start:
{
lean_object* v_importedEntries_2221_; lean_object* v_state_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2230_; 
v_importedEntries_2221_ = lean_ctor_get(v_s_2220_, 0);
v_state_2222_ = lean_ctor_get(v_s_2220_, 1);
v_isSharedCheck_2230_ = !lean_is_exclusive(v_s_2220_);
if (v_isSharedCheck_2230_ == 0)
{
v___x_2224_ = v_s_2220_;
v_isShared_2225_ = v_isSharedCheck_2230_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_state_2222_);
lean_inc(v_importedEntries_2221_);
lean_dec(v_s_2220_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2230_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v_state_2226_; lean_object* v___x_2228_; 
v_state_2226_ = lean_apply_2(v_addEntryFn_2218_, v_state_2222_, v_entry_2219_);
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 1, v_state_2226_);
v___x_2228_ = v___x_2224_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v_importedEntries_2221_);
lean_ctor_set(v_reuseFailAlloc_2229_, 1, v_state_2226_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg(lean_object* v_keys_2231_, lean_object* v_k_2232_, uint8_t v_miss_2233_, size_t v_i_2234_){
_start:
{
size_t v___x_2235_; uint8_t v___x_2236_; 
v___x_2235_ = lean_array_size(v_keys_2231_);
v___x_2236_ = lean_usize_dec_lt(v_i_2234_, v___x_2235_);
if (v___x_2236_ == 0)
{
return v_miss_2233_;
}
else
{
lean_object* v_key_2237_; uint8_t v___x_2238_; 
v_key_2237_ = lean_array_uget_borrowed(v_keys_2231_, v_i_2234_);
v___x_2238_ = l_Lean_instBEqExtraModUse_beq(v_k_2232_, v_key_2237_);
if (v___x_2238_ == 0)
{
size_t v___x_2239_; size_t v___x_2240_; 
v___x_2239_ = ((size_t)1ULL);
v___x_2240_ = lean_usize_add(v_i_2234_, v___x_2239_);
v_i_2234_ = v___x_2240_;
goto _start;
}
else
{
return v___x_2238_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg___boxed(lean_object* v_keys_2242_, lean_object* v_k_2243_, lean_object* v_miss_2244_, lean_object* v_i_2245_){
_start:
{
uint8_t v_miss_boxed_2246_; size_t v_i_boxed_2247_; uint8_t v_res_2248_; lean_object* v_r_2249_; 
v_miss_boxed_2246_ = lean_unbox(v_miss_2244_);
v_i_boxed_2247_ = lean_unbox_usize(v_i_2245_);
lean_dec(v_i_2245_);
v_res_2248_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg(v_keys_2242_, v_k_2243_, v_miss_boxed_2246_, v_i_boxed_2247_);
lean_dec_ref(v_k_2243_);
lean_dec_ref(v_keys_2242_);
v_r_2249_ = lean_box(v_res_2248_);
return v_r_2249_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg(lean_object* v_x_2250_, size_t v_x_2251_, lean_object* v_x_2252_){
_start:
{
if (lean_ptr_tag(v_x_2250_) == 0)
{
lean_object* v_es_2253_; lean_object* v___x_2254_; size_t v___x_2255_; size_t v___x_2256_; lean_object* v_j_2257_; lean_object* v___x_2258_; 
v_es_2253_ = lean_ctor_get(v_x_2250_, 0);
v___x_2254_ = lean_box(2);
v___x_2255_ = ((size_t)31ULL);
v___x_2256_ = lean_usize_land(v_x_2251_, v___x_2255_);
v_j_2257_ = lean_usize_to_nat(v___x_2256_);
v___x_2258_ = lean_array_get_borrowed(v___x_2254_, v_es_2253_, v_j_2257_);
lean_dec(v_j_2257_);
switch(lean_obj_tag(v___x_2258_))
{
case 0:
{
lean_object* v_key_2259_; uint8_t v___x_2260_; 
v_key_2259_ = lean_ctor_get(v___x_2258_, 0);
v___x_2260_ = l_Lean_instBEqExtraModUse_beq(v_x_2252_, v_key_2259_);
return v___x_2260_;
}
case 1:
{
lean_object* v_node_2261_; size_t v___x_2262_; size_t v___x_2263_; 
v_node_2261_ = lean_ctor_get(v___x_2258_, 0);
v___x_2262_ = ((size_t)5ULL);
v___x_2263_ = lean_usize_shift_right(v_x_2251_, v___x_2262_);
v_x_2250_ = v_node_2261_;
v_x_2251_ = v___x_2263_;
goto _start;
}
case 2:
{
uint8_t v___x_2265_; 
v___x_2265_ = 0;
return v___x_2265_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2266_; uint8_t v___x_2267_; size_t v_i_2268_; uint8_t v___x_2269_; 
v_ks_2266_ = lean_ctor_get(v_x_2250_, 0);
v___x_2267_ = 0;
v_i_2268_ = ((size_t)0ULL);
v___x_2269_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg(v_ks_2266_, v_x_2252_, v___x_2267_, v_i_2268_);
return v___x_2269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg___boxed(lean_object* v_x_2270_, lean_object* v_x_2271_, lean_object* v_x_2272_){
_start:
{
size_t v_x_26531__boxed_2273_; uint8_t v_res_2274_; lean_object* v_r_2275_; 
v_x_26531__boxed_2273_ = lean_unbox_usize(v_x_2271_);
lean_dec(v_x_2271_);
v_res_2274_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg(v_x_2270_, v_x_26531__boxed_2273_, v_x_2272_);
lean_dec_ref(v_x_2272_);
lean_dec_ref(v_x_2270_);
v_r_2275_ = lean_box(v_res_2274_);
return v_r_2275_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg(lean_object* v_x_2276_, lean_object* v_x_2277_){
_start:
{
uint64_t v___x_2278_; size_t v___x_2279_; uint8_t v___x_2280_; 
v___x_2278_ = l_Lean_instHashableExtraModUse_hash(v_x_2277_);
v___x_2279_ = lean_uint64_to_usize(v___x_2278_);
v___x_2280_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg(v_x_2276_, v___x_2279_, v_x_2277_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg___boxed(lean_object* v_x_2281_, lean_object* v_x_2282_){
_start:
{
uint8_t v_res_2283_; lean_object* v_r_2284_; 
v_res_2283_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg(v_x_2281_, v_x_2282_);
lean_dec_ref(v_x_2282_);
lean_dec_ref(v_x_2281_);
v_r_2284_ = lean_box(v_res_2283_);
return v_r_2284_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__0(void){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_2285_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__1(void){
_start:
{
lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2286_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__0);
v___x_2287_ = lean_thunk_pure(v___x_2286_);
return v___x_2287_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__2(void){
_start:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2288_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__1);
v___x_2289_ = lean_box(0);
v___x_2290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2289_);
lean_ctor_set(v___x_2290_, 1, v___x_2288_);
return v___x_2290_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__3(void){
_start:
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2291_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__2);
v___x_2292_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2291_);
return v___x_2292_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__7(void){
_start:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2297_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__6));
v___x_2298_ = l_Lean_stringToMessageData(v___x_2297_);
return v___x_2298_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__9(void){
_start:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__8));
v___x_2301_ = l_Lean_stringToMessageData(v___x_2300_);
return v___x_2301_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__10(void){
_start:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2302_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__34));
v___x_2303_ = l_Lean_stringToMessageData(v___x_2302_);
return v___x_2303_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__11(void){
_start:
{
lean_object* v_cls_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
v_cls_2304_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__5));
v___x_2305_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5___closed__1));
v___x_2306_ = l_Lean_Name_append(v___x_2305_, v_cls_2304_);
return v___x_2306_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__13(void){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2308_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__12));
v___x_2309_ = l_Lean_stringToMessageData(v___x_2308_);
return v___x_2309_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__15(void){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__14));
v___x_2312_ = l_Lean_stringToMessageData(v___x_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5(lean_object* v_mod_2317_, uint8_t v_isMeta_2318_, lean_object* v_hint_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___x_2359_; lean_object* v_env_2360_; uint8_t v_isExporting_2361_; lean_object* v_entry_2362_; lean_object* v___x_2363_; lean_object* v_env_2364_; lean_object* v___x_2365_; lean_object* v_toEnvExtension_2366_; lean_object* v_addEntryFn_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v_state_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2459_; 
v___x_2359_ = lean_st_ref_get(v___y_2325_);
v_env_2360_ = lean_ctor_get(v___x_2359_, 0);
lean_inc_ref(v_env_2360_);
lean_dec(v___x_2359_);
v_isExporting_2361_ = lean_ctor_get_uint8(v_env_2360_, sizeof(void*)*13);
lean_dec_ref(v_env_2360_);
lean_inc(v_mod_2317_);
v_entry_2362_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_2362_, 0, v_mod_2317_);
lean_ctor_set_uint8(v_entry_2362_, sizeof(void*)*1, v_isExporting_2361_);
lean_ctor_set_uint8(v_entry_2362_, sizeof(void*)*1 + 1, v_isMeta_2318_);
v___x_2363_ = lean_st_ref_get(v___y_2325_);
v_env_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc_ref(v_env_2364_);
lean_dec(v___x_2363_);
v___x_2365_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_2366_ = lean_ctor_get(v___x_2365_, 0);
v_addEntryFn_2367_ = lean_ctor_get(v___x_2365_, 3);
v___x_2368_ = lean_box(1);
v___x_2369_ = lean_box(0);
v___x_2370_ = 0;
v___x_2371_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__3);
v___x_2372_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2371_, v_toEnvExtension_2366_, v_env_2364_, v___x_2368_, v___x_2369_, v___x_2370_);
lean_dec_ref(v_env_2364_);
v_state_2373_ = lean_ctor_get(v___x_2372_, 1);
v_isSharedCheck_2459_ = !lean_is_exclusive(v___x_2372_);
if (v_isSharedCheck_2459_ == 0)
{
lean_object* v_unused_2460_; 
v_unused_2460_ = lean_ctor_get(v___x_2372_, 0);
lean_dec(v_unused_2460_);
v___x_2375_ = v___x_2372_;
v_isShared_2376_ = v_isSharedCheck_2459_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_state_2373_);
lean_dec(v___x_2372_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2459_;
goto v_resetjp_2374_;
}
v___jp_2327_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v_mctx_2343_; lean_object* v_zetaDeltaFVarIds_2344_; lean_object* v_postponed_2345_; lean_object* v_diag_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2357_; 
v___x_2339_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__1);
v___x_2340_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2340_, 0, v___y_2338_);
lean_ctor_set(v___x_2340_, 1, v___y_2329_);
lean_ctor_set(v___x_2340_, 2, v___y_2334_);
lean_ctor_set(v___x_2340_, 3, v___y_2336_);
lean_ctor_set(v___x_2340_, 4, v___y_2331_);
lean_ctor_set(v___x_2340_, 5, v___x_2339_);
lean_ctor_set(v___x_2340_, 6, v___y_2333_);
lean_ctor_set(v___x_2340_, 7, v___y_2332_);
lean_ctor_set(v___x_2340_, 8, v___y_2328_);
lean_ctor_set(v___x_2340_, 9, v___y_2335_);
v___x_2341_ = lean_st_ref_put(v___y_2337_, v___x_2340_);
v___x_2342_ = lean_st_ref_take(v___y_2330_);
v_mctx_2343_ = lean_ctor_get(v___x_2342_, 0);
v_zetaDeltaFVarIds_2344_ = lean_ctor_get(v___x_2342_, 2);
v_postponed_2345_ = lean_ctor_get(v___x_2342_, 3);
v_diag_2346_ = lean_ctor_get(v___x_2342_, 4);
v_isSharedCheck_2357_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2357_ == 0)
{
lean_object* v_unused_2358_; 
v_unused_2358_ = lean_ctor_get(v___x_2342_, 1);
lean_dec(v_unused_2358_);
v___x_2348_ = v___x_2342_;
v_isShared_2349_ = v_isSharedCheck_2357_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_diag_2346_);
lean_inc(v_postponed_2345_);
lean_inc(v_zetaDeltaFVarIds_2344_);
lean_inc(v_mctx_2343_);
lean_dec(v___x_2342_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2357_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2353_; 
v___x_2350_ = lean_box(0);
v___x_2351_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__7);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 1, v___x_2351_);
v___x_2353_ = v___x_2348_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v_mctx_2343_);
lean_ctor_set(v_reuseFailAlloc_2356_, 1, v___x_2351_);
lean_ctor_set(v_reuseFailAlloc_2356_, 2, v_zetaDeltaFVarIds_2344_);
lean_ctor_set(v_reuseFailAlloc_2356_, 3, v_postponed_2345_);
lean_ctor_set(v_reuseFailAlloc_2356_, 4, v_diag_2346_);
v___x_2353_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
lean_object* v___x_2354_; uint8_t v_tag_2355_; 
v___x_2354_ = lean_st_ref_put(v___y_2330_, v___x_2353_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v___x_2350_, v_tag_2355_};
return _res;
}
}
}
v_resetjp_2374_:
{
lean_object* v_snd_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2457_; 
v_snd_2377_ = lean_ctor_get(v_state_2373_, 1);
v_isSharedCheck_2457_ = !lean_is_exclusive(v_state_2373_);
if (v_isSharedCheck_2457_ == 0)
{
lean_object* v_unused_2458_; 
v_unused_2458_ = lean_ctor_get(v_state_2373_, 0);
lean_dec(v_unused_2458_);
v___x_2379_ = v_state_2373_;
v_isShared_2380_ = v_isSharedCheck_2457_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_snd_2377_);
lean_dec(v_state_2373_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2457_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v___x_2381_; uint8_t v___x_2382_; 
v___x_2381_ = lean_thunk_get_own(v_snd_2377_);
lean_dec(v_snd_2377_);
v___x_2382_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg(v___x_2381_, v_entry_2362_);
lean_dec(v___x_2381_);
if (v___x_2382_ == 0)
{
lean_object* v_toCold_2383_; lean_object* v_options_2384_; lean_object* v_inheritedTraceOptions_2385_; uint8_t v_hasTrace_2386_; lean_object* v___f_2387_; uint8_t v___x_2388_; lean_object* v___y_2390_; lean_object* v___y_2391_; 
v_toCold_2383_ = lean_ctor_get(v___y_2324_, 0);
v_options_2384_ = lean_ctor_get(v_toCold_2383_, 2);
v_inheritedTraceOptions_2385_ = lean_ctor_get(v_toCold_2383_, 11);
v_hasTrace_2386_ = lean_ctor_get_uint8(v_options_2384_, sizeof(void*)*1);
lean_inc(v_addEntryFn_2367_);
v___f_2387_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___lam__0), 3, 2);
lean_closure_set(v___f_2387_, 0, v_addEntryFn_2367_);
lean_closure_set(v___f_2387_, 1, v_entry_2362_);
v___x_2388_ = 1;
if (v_hasTrace_2386_ == 0)
{
lean_del_object(v___x_2379_);
lean_del_object(v___x_2375_);
lean_dec(v_hint_2319_);
lean_dec(v_mod_2317_);
v___y_2390_ = v___y_2323_;
v___y_2391_ = v___y_2325_;
goto v___jp_2389_;
}
else
{
lean_object* v_cls_2417_; lean_object* v___y_2419_; lean_object* v___y_2420_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v___x_2442_; uint8_t v___x_2443_; 
v_cls_2417_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__5));
v___x_2442_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__11);
v___x_2443_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2385_, v_options_2384_, v___x_2442_);
if (v___x_2443_ == 0)
{
lean_del_object(v___x_2379_);
lean_del_object(v___x_2375_);
lean_dec(v_hint_2319_);
lean_dec(v_mod_2317_);
v___y_2390_ = v___y_2323_;
v___y_2391_ = v___y_2325_;
goto v___jp_2389_;
}
else
{
lean_object* v___x_2444_; lean_object* v___y_2446_; 
v___x_2444_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__13);
if (v_isExporting_2361_ == 0)
{
lean_object* v___x_2453_; 
v___x_2453_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__18));
v___y_2446_ = v___x_2453_;
goto v___jp_2445_;
}
else
{
lean_object* v___x_2454_; 
v___x_2454_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__19));
v___y_2446_ = v___x_2454_;
goto v___jp_2445_;
}
v___jp_2445_:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
lean_inc_ref(v___y_2446_);
v___x_2447_ = l_Lean_stringToMessageData(v___y_2446_);
v___x_2448_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2448_, 0, v___x_2444_);
lean_ctor_set(v___x_2448_, 1, v___x_2447_);
v___x_2449_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__15);
v___x_2450_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2448_);
lean_ctor_set(v___x_2450_, 1, v___x_2449_);
if (v_isMeta_2318_ == 0)
{
lean_object* v___x_2451_; 
v___x_2451_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__16));
v___y_2427_ = v___x_2450_;
v___y_2428_ = v___x_2451_;
goto v___jp_2426_;
}
else
{
lean_object* v___x_2452_; 
v___x_2452_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__17));
v___y_2427_ = v___x_2450_;
v___y_2428_ = v___x_2452_;
goto v___jp_2426_;
}
}
}
v___jp_2418_:
{
lean_object* v___x_2422_; 
if (v_isShared_2380_ == 0)
{
lean_ctor_set_tag(v___x_2379_, 8);
lean_ctor_set(v___x_2379_, 1, v___y_2420_);
lean_ctor_set(v___x_2379_, 0, v___y_2419_);
v___x_2422_ = v___x_2379_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___y_2419_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v___y_2420_);
v___x_2422_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
lean_object* v___y_2423_; uint8_t v___y_2424_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg(v_cls_2417_, v___x_2422_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
v___y_2423_ = _res.v0;
v___y_2424_ = _res.v1;
}
if (v___y_2424_ == 0)
{
lean_dec(v___y_2423_);
v___y_2390_ = v___y_2323_;
v___y_2391_ = v___y_2325_;
goto v___jp_2389_;
}
else
{
lean_dec_ref(v___f_2387_);
struct lean_results_1 _res = {v___y_2423_, v___y_2424_};
return _res;
}
}
}
v___jp_2426_:
{
lean_object* v___x_2429_; lean_object* v___x_2431_; 
lean_inc_ref(v___y_2428_);
v___x_2429_ = l_Lean_stringToMessageData(v___y_2428_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set_tag(v___x_2375_, 8);
lean_ctor_set(v___x_2375_, 1, v___x_2429_);
lean_ctor_set(v___x_2375_, 0, v___y_2427_);
v___x_2431_ = v___x_2375_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v___y_2427_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; uint8_t v___x_2436_; 
v___x_2432_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__7);
v___x_2433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___x_2431_);
lean_ctor_set(v___x_2433_, 1, v___x_2432_);
v___x_2434_ = l_Lean_MessageData_ofName(v_mod_2317_);
v___x_2435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2433_);
lean_ctor_set(v___x_2435_, 1, v___x_2434_);
v___x_2436_ = l_Lean_Name_isAnonymous(v_hint_2319_);
if (v___x_2436_ == 0)
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2437_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__9);
v___x_2438_ = l_Lean_MessageData_ofName(v_hint_2319_);
v___x_2439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2437_);
lean_ctor_set(v___x_2439_, 1, v___x_2438_);
v___y_2419_ = v___x_2435_;
v___y_2420_ = v___x_2439_;
goto v___jp_2418_;
}
else
{
lean_object* v___x_2440_; 
lean_dec(v_hint_2319_);
v___x_2440_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___closed__10);
v___y_2419_ = v___x_2435_;
v___y_2420_ = v___x_2440_;
goto v___jp_2418_;
}
}
}
}
v___jp_2389_:
{
lean_object* v___x_2392_; uint8_t v_logWrites_2393_; 
v___x_2392_ = lean_st_ref_take(v___y_2391_);
v_logWrites_2393_ = lean_ctor_get_uint8(v_toEnvExtension_2366_, sizeof(void*)*6);
if (v_logWrites_2393_ == 0)
{
lean_object* v_env_2394_; lean_object* v_nextMacroScope_2395_; lean_object* v_ngen_2396_; lean_object* v_auxDeclNGen_2397_; lean_object* v_traceState_2398_; lean_object* v_recordedDeps_2399_; lean_object* v_messages_2400_; lean_object* v_infoState_2401_; lean_object* v_snapshotTasks_2402_; lean_object* v_asyncMode_2403_; lean_object* v___x_2404_; 
v_env_2394_ = lean_ctor_get(v___x_2392_, 0);
lean_inc_ref(v_env_2394_);
v_nextMacroScope_2395_ = lean_ctor_get(v___x_2392_, 1);
lean_inc(v_nextMacroScope_2395_);
v_ngen_2396_ = lean_ctor_get(v___x_2392_, 2);
lean_inc_ref(v_ngen_2396_);
v_auxDeclNGen_2397_ = lean_ctor_get(v___x_2392_, 3);
lean_inc_ref(v_auxDeclNGen_2397_);
v_traceState_2398_ = lean_ctor_get(v___x_2392_, 4);
lean_inc_ref(v_traceState_2398_);
v_recordedDeps_2399_ = lean_ctor_get(v___x_2392_, 6);
lean_inc_ref(v_recordedDeps_2399_);
v_messages_2400_ = lean_ctor_get(v___x_2392_, 7);
lean_inc_ref(v_messages_2400_);
v_infoState_2401_ = lean_ctor_get(v___x_2392_, 8);
lean_inc_ref(v_infoState_2401_);
v_snapshotTasks_2402_ = lean_ctor_get(v___x_2392_, 9);
lean_inc_ref(v_snapshotTasks_2402_);
lean_dec(v___x_2392_);
v_asyncMode_2403_ = lean_ctor_get(v_toEnvExtension_2366_, 2);
lean_inc_ref(v_toEnvExtension_2366_);
v___x_2404_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2366_, v_env_2394_, v___f_2387_, v_asyncMode_2403_, v___x_2369_, v___x_2388_);
v___y_2328_ = v_infoState_2401_;
v___y_2329_ = v_nextMacroScope_2395_;
v___y_2330_ = v___y_2390_;
v___y_2331_ = v_traceState_2398_;
v___y_2332_ = v_messages_2400_;
v___y_2333_ = v_recordedDeps_2399_;
v___y_2334_ = v_ngen_2396_;
v___y_2335_ = v_snapshotTasks_2402_;
v___y_2336_ = v_auxDeclNGen_2397_;
v___y_2337_ = v___y_2391_;
v___y_2338_ = v___x_2404_;
goto v___jp_2327_;
}
else
{
lean_object* v_env_2405_; lean_object* v_nextMacroScope_2406_; lean_object* v_ngen_2407_; lean_object* v_auxDeclNGen_2408_; lean_object* v_traceState_2409_; lean_object* v_recordedDeps_2410_; lean_object* v_messages_2411_; lean_object* v_infoState_2412_; lean_object* v_snapshotTasks_2413_; lean_object* v_asyncMode_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; 
v_env_2405_ = lean_ctor_get(v___x_2392_, 0);
lean_inc_ref(v_env_2405_);
v_nextMacroScope_2406_ = lean_ctor_get(v___x_2392_, 1);
lean_inc(v_nextMacroScope_2406_);
v_ngen_2407_ = lean_ctor_get(v___x_2392_, 2);
lean_inc_ref(v_ngen_2407_);
v_auxDeclNGen_2408_ = lean_ctor_get(v___x_2392_, 3);
lean_inc_ref(v_auxDeclNGen_2408_);
v_traceState_2409_ = lean_ctor_get(v___x_2392_, 4);
lean_inc_ref(v_traceState_2409_);
v_recordedDeps_2410_ = lean_ctor_get(v___x_2392_, 6);
lean_inc_ref(v_recordedDeps_2410_);
v_messages_2411_ = lean_ctor_get(v___x_2392_, 7);
lean_inc_ref(v_messages_2411_);
v_infoState_2412_ = lean_ctor_get(v___x_2392_, 8);
lean_inc_ref(v_infoState_2412_);
v_snapshotTasks_2413_ = lean_ctor_get(v___x_2392_, 9);
lean_inc_ref(v_snapshotTasks_2413_);
lean_dec(v___x_2392_);
v_asyncMode_2414_ = lean_ctor_get(v_toEnvExtension_2366_, 2);
lean_inc_ref_n(v_toEnvExtension_2366_, 2);
v___x_2415_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2366_, v_env_2405_);
lean_dec_ref(v_env_2405_);
v___x_2416_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2366_, v___x_2415_, v___f_2387_, v_asyncMode_2414_, v___x_2369_, v___x_2388_);
v___y_2328_ = v_infoState_2412_;
v___y_2329_ = v_nextMacroScope_2406_;
v___y_2330_ = v___y_2390_;
v___y_2331_ = v_traceState_2409_;
v___y_2332_ = v_messages_2411_;
v___y_2333_ = v_recordedDeps_2410_;
v___y_2334_ = v_ngen_2407_;
v___y_2335_ = v_snapshotTasks_2413_;
v___y_2336_ = v_auxDeclNGen_2408_;
v___y_2337_ = v___y_2391_;
v___y_2338_ = v___x_2416_;
goto v___jp_2327_;
}
}
}
else
{
lean_object* v___x_2455_; uint8_t v_tag_2456_; 
lean_del_object(v___x_2379_);
lean_del_object(v___x_2375_);
lean_dec_ref_known(v_entry_2362_, 1);
lean_dec(v_hint_2319_);
lean_dec(v_mod_2317_);
v___x_2455_ = lean_box(0);
v_tag_2456_ = 0;
struct lean_results_1 _res = {v___x_2455_, v_tag_2456_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5___boxed(lean_object* v_mod_2461_, lean_object* v_isMeta_2462_, lean_object* v_hint_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
uint8_t v_isMeta_boxed_2471_; lean_object* v_res_2472_; 
v_isMeta_boxed_2471_ = lean_unbox(v_isMeta_2462_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5(v_mod_2461_, v_isMeta_boxed_2471_, v_hint_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
v_res_2472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2472_, 0, _res.v0);
}
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
lean_dec(v___y_2465_);
lean_dec_ref(v___y_2464_);
return v_res_2472_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__6(lean_object* v___x_2473_, lean_object* v_declName_2474_, lean_object* v_as_2475_, size_t v_sz_2476_, size_t v_i_2477_, lean_object* v_b_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_){
_start:
{
uint8_t v___x_2486_; 
v___x_2486_ = lean_usize_dec_lt(v_i_2477_, v_sz_2476_);
if (v___x_2486_ == 0)
{
uint8_t v_tag_2487_; 
lean_dec(v_declName_2474_);
v_tag_2487_ = 0;
struct lean_results_1 _res = {v_b_2478_, v_tag_2487_};
return _res;
}
else
{
lean_object* v___x_2488_; lean_object* v_modules_2489_; lean_object* v___x_2490_; lean_object* v_a_2491_; lean_object* v___x_2492_; lean_object* v_toImport_2493_; lean_object* v_module_2494_; lean_object* v___x_2495_; uint8_t v___x_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; 
v___x_2488_ = l_Lean_Environment_header(v___x_2473_);
v_modules_2489_ = lean_ctor_get(v___x_2488_, 3);
lean_inc_ref(v_modules_2489_);
lean_dec_ref(v___x_2488_);
v___x_2490_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_2491_ = lean_array_uget_borrowed(v_as_2475_, v_i_2477_);
v___x_2492_ = lean_array_get(v___x_2490_, v_modules_2489_, v_a_2491_);
lean_dec_ref(v_modules_2489_);
v_toImport_2493_ = lean_ctor_get(v___x_2492_, 0);
lean_inc_ref(v_toImport_2493_);
lean_dec(v___x_2492_);
v_module_2494_ = lean_ctor_get(v_toImport_2493_, 0);
lean_inc(v_module_2494_);
lean_dec_ref(v_toImport_2493_);
v___x_2495_ = lean_box(0);
v___x_2496_ = 0;
lean_inc(v_declName_2474_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5(v_module_2494_, v___x_2496_, v_declName_2474_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
size_t v___x_2499_; size_t v___x_2500_; 
lean_dec(v___y_2497_);
v___x_2499_ = ((size_t)1ULL);
v___x_2500_ = lean_usize_add(v_i_2477_, v___x_2499_);
v_i_2477_ = v___x_2500_;
v_b_2478_ = v___x_2495_;
goto _start;
}
else
{
lean_dec(v_declName_2474_);
struct lean_results_1 _res = {v___y_2497_, v___y_2498_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__6___boxed(lean_object* v___x_2503_, lean_object* v_declName_2504_, lean_object* v_as_2505_, lean_object* v_sz_2506_, lean_object* v_i_2507_, lean_object* v_b_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_){
_start:
{
size_t v_sz_boxed_2516_; size_t v_i_boxed_2517_; lean_object* v_res_2518_; 
v_sz_boxed_2516_ = lean_unbox_usize(v_sz_2506_);
lean_dec(v_sz_2506_);
v_i_boxed_2517_ = lean_unbox_usize(v_i_2507_);
lean_dec(v_i_2507_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__6(v___x_2503_, v_declName_2504_, v_as_2505_, v_sz_boxed_2516_, v_i_boxed_2517_, v_b_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
v_res_2518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2518_, 0, _res.v0);
}
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec(v___y_2512_);
lean_dec_ref(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec_ref(v___y_2509_);
lean_dec_ref(v_as_2505_);
lean_dec_ref(v___x_2503_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg(lean_object* v_a_2519_, lean_object* v_x_2520_){
_start:
{
if (!lean_is_scalar(v_x_2520_))
{
lean_object* v_key_2522_; lean_object* v_value_2523_; lean_object* v_tail_2524_; uint8_t v___x_2525_; 
v_key_2522_ = lean_ctor_get(v_x_2520_, 0);
v_value_2523_ = lean_ctor_get(v_x_2520_, 1);
v_tail_2524_ = lean_ctor_get(v_x_2520_, 2);
v___x_2525_ = lean_name_eq(v_key_2522_, v_a_2519_);
if (v___x_2525_ == 0)
{
v_x_2520_ = v_tail_2524_;
goto _start;
}
else
{
lean_object* v___x_2527_; 
lean_inc(v_value_2523_);
v___x_2527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2527_, 0, v_value_2523_);
return v___x_2527_;
}
}
else
{
lean_object* v___x_2521_; 
v___x_2521_ = lean_box(0);
return v___x_2521_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg___boxed(lean_object* v_a_2528_, lean_object* v_x_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg(v_a_2528_, v_x_2529_);
lean_dec(v_x_2529_);
lean_dec(v_a_2528_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg(lean_object* v_m_2531_, lean_object* v_a_2532_){
_start:
{
lean_object* v_buckets_2533_; lean_object* v___x_2534_; uint64_t v___y_2536_; 
v_buckets_2533_ = lean_ctor_get(v_m_2531_, 1);
v___x_2534_ = lean_array_get_size(v_buckets_2533_);
if (lean_obj_tag(v_a_2532_) == 0)
{
uint64_t v___x_2550_; 
v___x_2550_ = 1723ULL;
v___y_2536_ = v___x_2550_;
goto v___jp_2535_;
}
else
{
uint64_t v_hash_2551_; 
v_hash_2551_ = lean_ctor_get_uint64(v_a_2532_, sizeof(void*)*2);
v___y_2536_ = v_hash_2551_;
goto v___jp_2535_;
}
v___jp_2535_:
{
uint64_t v___x_2537_; uint64_t v___x_2538_; uint64_t v_fold_2539_; uint64_t v___x_2540_; uint64_t v___x_2541_; uint64_t v___x_2542_; size_t v___x_2543_; size_t v___x_2544_; size_t v___x_2545_; size_t v___x_2546_; size_t v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2537_ = 32ULL;
v___x_2538_ = lean_uint64_shift_right(v___y_2536_, v___x_2537_);
v_fold_2539_ = lean_uint64_xor(v___y_2536_, v___x_2538_);
v___x_2540_ = 16ULL;
v___x_2541_ = lean_uint64_shift_right(v_fold_2539_, v___x_2540_);
v___x_2542_ = lean_uint64_xor(v_fold_2539_, v___x_2541_);
v___x_2543_ = lean_uint64_to_usize(v___x_2542_);
v___x_2544_ = lean_usize_of_nat(v___x_2534_);
v___x_2545_ = ((size_t)1ULL);
v___x_2546_ = lean_usize_sub(v___x_2544_, v___x_2545_);
v___x_2547_ = lean_usize_land(v___x_2543_, v___x_2546_);
v___x_2548_ = lean_array_uget_borrowed(v_buckets_2533_, v___x_2547_);
v___x_2549_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg(v_a_2532_, v___x_2548_);
return v___x_2549_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v_m_2552_, lean_object* v_a_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg(v_m_2552_, v_a_2553_);
lean_dec(v_a_2553_);
lean_dec_ref(v_m_2552_);
return v_res_2554_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2555_; 
v___x_2555_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2555_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__1(void){
_start:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2556_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__0);
v___x_2557_ = lean_thunk_pure(v___x_2556_);
return v___x_2557_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__2(void){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2558_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__1);
v___x_2559_ = lean_box(0);
v___x_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
lean_ctor_set(v___x_2560_, 1, v___x_2558_);
return v___x_2560_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__2);
v___x_2562_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2561_);
return v___x_2562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3(lean_object* v_declName_2565_, uint8_t v_isMeta_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_){
_start:
{
lean_object* v___x_2574_; lean_object* v_env_2578_; lean_object* v___y_2580_; lean_object* v___x_2587_; 
v___x_2574_ = lean_st_ref_get(v___y_2572_);
v_env_2578_ = lean_ctor_get(v___x_2574_, 0);
lean_inc_ref(v_env_2578_);
lean_dec(v___x_2574_);
v___x_2587_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2578_, v_declName_2565_);
if (!lean_is_scalar(v___x_2587_))
{
lean_object* v_val_2588_; lean_object* v___x_2589_; lean_object* v_modules_2590_; lean_object* v___x_2591_; uint8_t v___x_2592_; 
v_val_2588_ = lean_ctor_get(v___x_2587_, 0);
lean_inc(v_val_2588_);
lean_dec_ref_known(v___x_2587_, 1);
v___x_2589_ = l_Lean_Environment_header(v_env_2578_);
v_modules_2590_ = lean_ctor_get(v___x_2589_, 3);
lean_inc_ref(v_modules_2590_);
lean_dec_ref(v___x_2589_);
v___x_2591_ = lean_array_get_size(v_modules_2590_);
v___x_2592_ = lean_nat_dec_lt(v_val_2588_, v___x_2591_);
if (v___x_2592_ == 0)
{
lean_dec_ref(v_modules_2590_);
lean_dec(v_val_2588_);
lean_dec_ref(v_env_2578_);
lean_dec(v_declName_2565_);
goto v___jp_2575_;
}
else
{
lean_object* v___x_2593_; lean_object* v___x_2594_; uint8_t v___y_2596_; 
v___x_2593_ = lean_array_fget(v_modules_2590_, v_val_2588_);
lean_dec(v_val_2588_);
lean_dec_ref(v_modules_2590_);
v___x_2594_ = lean_st_ref_get(v___y_2572_);
if (v_isMeta_2566_ == 0)
{
lean_dec(v___x_2594_);
v___y_2596_ = v_isMeta_2566_;
goto v___jp_2595_;
}
else
{
lean_object* v_env_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; 
v_env_2614_ = lean_ctor_get(v___x_2594_, 0);
lean_inc_ref(v_env_2614_);
lean_dec(v___x_2594_);
v___x_2615_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2614_, v_declName_2565_);
lean_inc(v_declName_2565_);
v___x_2616_ = l_Lean_isMarkedMeta(v_env_2614_, v_declName_2565_, v___x_2615_);
lean_dec(v___x_2615_);
lean_dec_ref(v_env_2614_);
if (v___x_2616_ == 0)
{
v___y_2596_ = v_isMeta_2566_;
goto v___jp_2595_;
}
else
{
uint8_t v___x_2617_; 
v___x_2617_ = 0;
v___y_2596_ = v___x_2617_;
goto v___jp_2595_;
}
}
v___jp_2595_:
{
lean_object* v_toImport_2597_; lean_object* v_module_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v_toImport_2597_ = lean_ctor_get(v___x_2593_, 0);
lean_inc_ref(v_toImport_2597_);
lean_dec(v___x_2593_);
v_module_2598_ = lean_ctor_get(v_toImport_2597_, 0);
lean_inc(v_module_2598_);
lean_dec_ref(v_toImport_2597_);
lean_inc(v_declName_2565_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5(v_module_2598_, v___y_2596_, v_declName_2565_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
lean_object* v___x_2601_; lean_object* v_toEnvExtension_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v_state_2608_; lean_object* v_snd_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; 
lean_dec(v___y_2599_);
v___x_2601_ = l_Lean_indirectModUseExt;
v_toEnvExtension_2602_ = lean_ctor_get(v___x_2601_, 0);
v___x_2603_ = lean_box(1);
v___x_2604_ = lean_box(0);
v___x_2605_ = 0;
v___x_2606_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__3);
v___x_2607_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2606_, v_toEnvExtension_2602_, v_env_2578_, v___x_2603_, v___x_2604_, v___x_2605_);
v_state_2608_ = lean_ctor_get(v___x_2607_, 1);
lean_inc(v_state_2608_);
lean_dec(v___x_2607_);
v_snd_2609_ = lean_ctor_get(v_state_2608_, 1);
lean_inc(v_snd_2609_);
lean_dec(v_state_2608_);
v___x_2610_ = lean_thunk_get_own(v_snd_2609_);
lean_dec(v_snd_2609_);
v___x_2611_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg(v___x_2610_, v_declName_2565_);
lean_dec(v___x_2610_);
if (!lean_is_scalar(v___x_2611_))
{
lean_object* v_val_2613_; 
v_val_2613_ = lean_ctor_get(v___x_2611_, 0);
lean_inc(v_val_2613_);
lean_dec_ref_known(v___x_2611_, 1);
v___y_2580_ = v_val_2613_;
goto v___jp_2579_;
}
else
{
lean_object* v___x_2612_; 
v___x_2612_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___closed__4));
v___y_2580_ = v___x_2612_;
goto v___jp_2579_;
}
}
else
{
lean_dec_ref(v_env_2578_);
lean_dec(v_declName_2565_);
struct lean_results_1 _res = {v___y_2599_, v___y_2600_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_2578_);
lean_dec(v_declName_2565_);
goto v___jp_2575_;
}
v___jp_2575_:
{
lean_object* v___x_2576_; uint8_t v_tag_2577_; 
v___x_2576_ = lean_box(0);
v_tag_2577_ = 0;
struct lean_results_1 _res = {v___x_2576_, v_tag_2577_};
return _res;
}
v___jp_2579_:
{
lean_object* v___x_2581_; size_t v_sz_2582_; size_t v___x_2583_; lean_object* v___y_2584_; uint8_t v___y_2585_; 
v___x_2581_ = lean_box(0);
v_sz_2582_ = lean_array_size(v___y_2580_);
v___x_2583_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__6(v_env_2578_, v_declName_2565_, v___y_2580_, v_sz_2582_, v___x_2583_, v___x_2581_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_);
v___y_2584_ = _res.v0;
v___y_2585_ = _res.v1;
}
lean_dec_ref(v___y_2580_);
lean_dec_ref(v_env_2578_);
if (v___y_2585_ == 0)
{
uint8_t v_tag_2586_; 
lean_dec(v___y_2584_);
v_tag_2586_ = 0;
struct lean_results_1 _res = {v___x_2581_, v_tag_2586_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2584_, v___y_2585_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3___boxed(lean_object* v_declName_2618_, lean_object* v_isMeta_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_){
_start:
{
uint8_t v_isMeta_boxed_2627_; lean_object* v_res_2628_; 
v_isMeta_boxed_2627_ = lean_unbox(v_isMeta_2619_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3(v_declName_2618_, v_isMeta_boxed_2627_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_);
v_res_2628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2628_, 0, _res.v0);
}
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec(v___y_2621_);
lean_dec_ref(v___y_2620_);
return v_res_2628_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg(lean_object* v_as_x27_2629_, lean_object* v_b_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_){
_start:
{
if (!lean_is_scalar(v_as_x27_2629_))
{
lean_object* v_head_2639_; lean_object* v_tail_2640_; lean_object* v___x_2641_; uint8_t v___x_2642_; lean_object* v___y_2643_; uint8_t v___y_2644_; 
v_head_2639_ = lean_ctor_get(v_as_x27_2629_, 0);
v_tail_2640_ = lean_ctor_get(v_as_x27_2629_, 1);
v___x_2641_ = lean_box(0);
v___x_2642_ = 1;
lean_inc(v_head_2639_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3(v_head_2639_, v___x_2642_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
v___y_2643_ = _res.v0;
v___y_2644_ = _res.v1;
}
if (v___y_2644_ == 0)
{
lean_dec(v___y_2643_);
v_as_x27_2629_ = v_tail_2640_;
v_b_2630_ = v___x_2641_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2643_, v___y_2644_};
return _res;
}
}
else
{
uint8_t v_tag_2638_; 
v_tag_2638_ = 0;
struct lean_results_1 _res = {v_b_2630_, v_tag_2638_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg___boxed(lean_object* v_as_x27_2647_, lean_object* v_b_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
lean_object* v_res_2656_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg(v_as_x27_2647_, v_b_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
v_res_2656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2656_, 0, _res.v0);
}
lean_dec(v___y_2654_);
lean_dec_ref(v___y_2653_);
lean_dec(v___y_2652_);
lean_dec_ref(v___y_2651_);
lean_dec(v___y_2650_);
lean_dec_ref(v___y_2649_);
lean_dec(v_as_x27_2647_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__3(lean_object* v_currNamespace_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_){
_start:
{
lean_object* v___x_2660_; 
v___x_2660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2660_, 0, v_currNamespace_2657_);
lean_ctor_set(v___x_2660_, 1, v___y_2659_);
return v___x_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__3___boxed(lean_object* v_currNamespace_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
lean_object* v_res_2664_; 
v_res_2664_ = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__3(v_currNamespace_2661_, v___y_2662_, v___y_2663_);
lean_dec_ref(v___y_2662_);
return v_res_2664_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2670_ = l_Lean_maxRecDepthErrorMessage;
v___x_2671_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2671_, 0, v___x_2670_);
return v___x_2671_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__4(void){
_start:
{
lean_object* v___x_2672_; lean_object* v___x_2673_; 
v___x_2672_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__3);
v___x_2673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2672_);
return v___x_2673_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; 
v___x_2674_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__4);
v___x_2675_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__2));
v___x_2676_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2675_);
lean_ctor_set(v___x_2676_, 1, v___x_2674_);
return v___x_2676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg(lean_object* v_ref_2677_){
_start:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; uint8_t v_tag_2681_; 
v___x_2679_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___closed__5);
v___x_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2680_, 0, v_ref_2677_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
v_tag_2681_ = 1;
struct lean_results_1 _res = {v___x_2680_, v_tag_2681_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg___boxed(lean_object* v_ref_2682_, lean_object* v___y_2683_){
_start:
{
lean_object* v_res_2684_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg(v_ref_2682_);
v_res_2684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2684_, 0, _res.v0);
}
return v_res_2684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg(lean_object* v_x_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_){
_start:
{
lean_object* v___x_2694_; lean_object* v_toCold_2695_; lean_object* v_env_2696_; lean_object* v_currRecDepth_2697_; lean_object* v_ref_2698_; lean_object* v_maxRecDepth_2699_; lean_object* v_currNamespace_2700_; lean_object* v_openDecls_2701_; lean_object* v_quotContext_2702_; lean_object* v_currMacroScope_2703_; lean_object* v___f_2704_; lean_object* v___f_2705_; lean_object* v___x_2706_; lean_object* v___f_2707_; lean_object* v___f_2708_; lean_object* v___f_2709_; lean_object* v_methods_2710_; lean_object* v___x_2711_; lean_object* v_nextMacroScope_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2694_ = lean_st_ref_get(v___y_2692_);
v_toCold_2695_ = lean_ctor_get(v___y_2691_, 0);
v_env_2696_ = lean_ctor_get(v___x_2694_, 0);
lean_inc_ref_n(v_env_2696_, 4);
lean_dec(v___x_2694_);
v_currRecDepth_2697_ = lean_ctor_get(v___y_2691_, 1);
v_ref_2698_ = lean_ctor_get(v___y_2691_, 2);
v_maxRecDepth_2699_ = lean_ctor_get(v_toCold_2695_, 3);
v_currNamespace_2700_ = lean_ctor_get(v_toCold_2695_, 4);
v_openDecls_2701_ = lean_ctor_get(v_toCold_2695_, 5);
v_quotContext_2702_ = lean_ctor_get(v_toCold_2695_, 8);
v_currMacroScope_2703_ = lean_ctor_get(v_toCold_2695_, 9);
v___f_2704_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2704_, 0, v_env_2696_);
v___f_2705_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_2705_, 0, v_env_2696_);
v___x_2706_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2691_);
lean_inc_n(v_currNamespace_2700_, 3);
v___f_2707_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2707_, 0, v_currNamespace_2700_);
lean_inc_n(v_openDecls_2701_, 2);
v___f_2708_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_2708_, 0, v_env_2696_);
lean_closure_set(v___f_2708_, 1, v___x_2706_);
lean_closure_set(v___f_2708_, 2, v_currNamespace_2700_);
lean_closure_set(v___f_2708_, 3, v_openDecls_2701_);
v___f_2709_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_2709_, 0, v_env_2696_);
lean_closure_set(v___f_2709_, 1, v_currNamespace_2700_);
lean_closure_set(v___f_2709_, 2, v_openDecls_2701_);
v_methods_2710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_2710_, 0, v___f_2705_);
lean_ctor_set(v_methods_2710_, 1, v___f_2707_);
lean_ctor_set(v_methods_2710_, 2, v___f_2704_);
lean_ctor_set(v_methods_2710_, 3, v___f_2709_);
lean_ctor_set(v_methods_2710_, 4, v___f_2708_);
v___x_2711_ = lean_st_ref_get(v___y_2692_);
v_nextMacroScope_2712_ = lean_ctor_get(v___x_2711_, 1);
lean_inc(v_nextMacroScope_2712_);
lean_dec(v___x_2711_);
lean_inc(v_ref_2698_);
lean_inc(v_maxRecDepth_2699_);
lean_inc(v_currRecDepth_2697_);
lean_inc(v_currMacroScope_2703_);
lean_inc(v_quotContext_2702_);
v___x_2713_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2713_, 0, v_methods_2710_);
lean_ctor_set(v___x_2713_, 1, v_quotContext_2702_);
lean_ctor_set(v___x_2713_, 2, v_currMacroScope_2703_);
lean_ctor_set(v___x_2713_, 3, v_currRecDepth_2697_);
lean_ctor_set(v___x_2713_, 4, v_maxRecDepth_2699_);
lean_ctor_set(v___x_2713_, 5, v_ref_2698_);
v___x_2714_ = lean_box(0);
v___x_2715_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2715_, 0, v_nextMacroScope_2712_);
lean_ctor_set(v___x_2715_, 1, v___x_2714_);
lean_ctor_set(v___x_2715_, 2, v___x_2714_);
v___x_2716_ = lean_apply_2(v_x_2686_, v___x_2713_, v___x_2715_);
if (lean_ptr_tag(v___x_2716_) == 0)
{
lean_object* v_a_2717_; lean_object* v_a_2718_; lean_object* v_macroScope_2719_; lean_object* v_traceMsgs_2720_; lean_object* v_expandedMacroDecls_2721_; lean_object* v___x_2722_; lean_object* v___y_2723_; uint8_t v___y_2724_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 1);
lean_inc(v_a_2717_);
v_a_2718_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2718_);
lean_dec_ref_known(v___x_2716_, 2);
v_macroScope_2719_ = lean_ctor_get(v_a_2717_, 0);
lean_inc(v_macroScope_2719_);
v_traceMsgs_2720_ = lean_ctor_get(v_a_2717_, 1);
lean_inc(v_traceMsgs_2720_);
v_expandedMacroDecls_2721_ = lean_ctor_get(v_a_2717_, 2);
lean_inc(v_expandedMacroDecls_2721_);
lean_dec(v_a_2717_);
v___x_2722_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg(v_expandedMacroDecls_2721_, v___x_2722_, v___y_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2723_ = _res.v0;
v___y_2724_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_2721_);
if (v___y_2724_ == 0)
{
lean_object* v___x_2725_; lean_object* v_env_2726_; lean_object* v_ngen_2727_; lean_object* v_auxDeclNGen_2728_; lean_object* v_traceState_2729_; lean_object* v_cache_2730_; lean_object* v_recordedDeps_2731_; lean_object* v_messages_2732_; lean_object* v_infoState_2733_; lean_object* v_snapshotTasks_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2747_; 
lean_dec(v___y_2723_);
v___x_2725_ = lean_st_ref_take(v___y_2692_);
v_env_2726_ = lean_ctor_get(v___x_2725_, 0);
v_ngen_2727_ = lean_ctor_get(v___x_2725_, 2);
v_auxDeclNGen_2728_ = lean_ctor_get(v___x_2725_, 3);
v_traceState_2729_ = lean_ctor_get(v___x_2725_, 4);
v_cache_2730_ = lean_ctor_get(v___x_2725_, 5);
v_recordedDeps_2731_ = lean_ctor_get(v___x_2725_, 6);
v_messages_2732_ = lean_ctor_get(v___x_2725_, 7);
v_infoState_2733_ = lean_ctor_get(v___x_2725_, 8);
v_snapshotTasks_2734_ = lean_ctor_get(v___x_2725_, 9);
v_isSharedCheck_2747_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2747_ == 0)
{
lean_object* v_unused_2748_; 
v_unused_2748_ = lean_ctor_get(v___x_2725_, 1);
lean_dec(v_unused_2748_);
v___x_2736_ = v___x_2725_;
v_isShared_2737_ = v_isSharedCheck_2747_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_snapshotTasks_2734_);
lean_inc(v_infoState_2733_);
lean_inc(v_messages_2732_);
lean_inc(v_recordedDeps_2731_);
lean_inc(v_cache_2730_);
lean_inc(v_traceState_2729_);
lean_inc(v_auxDeclNGen_2728_);
lean_inc(v_ngen_2727_);
lean_inc(v_env_2726_);
lean_dec(v___x_2725_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2747_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
lean_object* v___x_2739_; 
if (v_isShared_2737_ == 0)
{
lean_ctor_set(v___x_2736_, 1, v_macroScope_2719_);
v___x_2739_ = v___x_2736_;
goto v_reusejp_2738_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v_env_2726_);
lean_ctor_set(v_reuseFailAlloc_2746_, 1, v_macroScope_2719_);
lean_ctor_set(v_reuseFailAlloc_2746_, 2, v_ngen_2727_);
lean_ctor_set(v_reuseFailAlloc_2746_, 3, v_auxDeclNGen_2728_);
lean_ctor_set(v_reuseFailAlloc_2746_, 4, v_traceState_2729_);
lean_ctor_set(v_reuseFailAlloc_2746_, 5, v_cache_2730_);
lean_ctor_set(v_reuseFailAlloc_2746_, 6, v_recordedDeps_2731_);
lean_ctor_set(v_reuseFailAlloc_2746_, 7, v_messages_2732_);
lean_ctor_set(v_reuseFailAlloc_2746_, 8, v_infoState_2733_);
lean_ctor_set(v_reuseFailAlloc_2746_, 9, v_snapshotTasks_2734_);
v___x_2739_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2738_;
}
v_reusejp_2738_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___y_2742_; uint8_t v___y_2743_; 
v___x_2740_ = lean_st_ref_put(v___y_2692_, v___x_2739_);
v___x_2741_ = l_List_reverse___redArg(v_traceMsgs_2720_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__5(v___x_2741_, v___y_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2742_ = _res.v0;
v___y_2743_ = _res.v1;
}
if (v___y_2743_ == 0)
{
uint8_t v_tag_2744_; 
lean_dec(v___y_2742_);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v_a_2718_, v_tag_2744_};
return _res;
}
else
{
uint8_t v_tag_2745_; 
lean_dec(v_a_2718_);
v_tag_2745_ = 1;
struct lean_results_1 _res = {v___y_2742_, v_tag_2745_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2749_; 
lean_dec(v_traceMsgs_2720_);
lean_dec(v_macroScope_2719_);
lean_dec(v_a_2718_);
v_tag_2749_ = 1;
struct lean_results_1 _res = {v___y_2723_, v_tag_2749_};
return _res;
}
}
else
{
lean_object* v_a_2750_; 
v_a_2750_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2750_);
lean_dec_ref_known(v___x_2716_, 2);
if (!lean_is_scalar(v_a_2750_))
{
lean_object* v_a_2751_; lean_object* v_a_2752_; lean_object* v___x_2753_; uint8_t v___x_2754_; 
v_a_2751_ = lean_ctor_get(v_a_2750_, 0);
lean_inc(v_a_2751_);
v_a_2752_ = lean_ctor_get(v_a_2750_, 1);
lean_inc_ref(v_a_2752_);
lean_dec_ref_known(v_a_2750_, 2);
v___x_2753_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___closed__0));
v___x_2754_ = lean_string_dec_eq(v_a_2752_, v___x_2753_);
if (v___x_2754_ == 0)
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___y_2757_; uint8_t v___y_2758_; 
v___x_2755_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2755_, 0, v_a_2752_);
v___x_2756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg(v_a_2751_, v___x_2756_, v___y_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2757_ = _res.v0;
v___y_2758_ = _res.v1;
}
lean_dec(v_a_2751_);
struct lean_results_1 _res = {v___y_2757_, v___y_2758_};
return _res;
}
else
{
lean_dec_ref(v_a_2752_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg(v_a_2751_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg___boxed(lean_object* v_x_2763_, lean_object* v___y_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_){
_start:
{
lean_object* v_res_2771_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg(v_x_2763_, v___y_2764_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_);
v_res_2771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2771_, 0, _res.v0);
}
lean_dec(v___y_2769_);
lean_dec_ref(v___y_2768_);
lean_dec(v___y_2767_);
lean_dec_ref(v___y_2766_);
lean_dec(v___y_2765_);
lean_dec_ref(v___y_2764_);
return v_res_2771_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__2(void){
_start:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; 
v___x_2775_ = lean_box(0);
v___x_2776_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__75));
v___x_2777_ = l_Lean_mkConst(v___x_2776_, v___x_2775_);
return v___x_2777_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__4(void){
_start:
{
lean_object* v___x_2779_; lean_object* v___x_2780_; 
v___x_2779_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__3));
v___x_2780_ = l_Lean_stringToMessageData(v___x_2779_);
return v___x_2780_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__7(void){
_start:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2786_ = lean_box(0);
v___x_2787_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__6));
v___x_2788_ = l_Lean_mkConst(v___x_2787_, v___x_2786_);
return v___x_2788_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__8(void){
_start:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2789_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__7);
v___x_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8(uint8_t v___x_2791_, lean_object* v_as_2792_, size_t v_sz_2793_, size_t v_i_2794_, lean_object* v_b_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_){
_start:
{
lean_object* v_a_2804_; uint8_t v___x_2809_; 
v___x_2809_ = lean_usize_dec_lt(v_i_2794_, v_sz_2793_);
if (v___x_2809_ == 0)
{
uint8_t v_tag_2810_; 
v_tag_2810_ = 0;
struct lean_results_1 _res = {v_b_2795_, v_tag_2810_};
return _res;
}
else
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v_a_2813_; uint8_t v___x_2814_; 
v___x_2811_ = ((lean_object*)(l_Lean_Widget_showWidgetSpec___closed__1));
v___x_2812_ = lean_box(0);
v_a_2813_ = lean_array_uget_borrowed(v_as_2792_, v_i_2794_);
lean_inc(v_a_2813_);
v___x_2814_ = l_Lean_Syntax_isOfKind(v_a_2813_, v___x_2811_);
if (v___x_2814_ == 0)
{
lean_object* v___y_2815_; uint8_t v___y_2816_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
v___y_2815_ = _res.v0;
v___y_2816_ = _res.v1;
}
if (v___y_2816_ == 0)
{
lean_dec(v___y_2815_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2815_, v___y_2816_};
return _res;
}
}
else
{
lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; 
v___x_2817_ = lean_unsigned_to_nat(0u);
v___x_2818_ = lean_unsigned_to_nat(1u);
v___x_2819_ = l_Lean_Syntax_getArg(v_a_2813_, v___x_2817_);
v___x_2820_ = ((lean_object*)(l_Lean_Widget_eraseWidgetSpec___closed__1));
lean_inc(v___x_2819_);
v___x_2821_ = l_Lean_Syntax_isOfKind(v___x_2819_, v___x_2820_);
if (v___x_2821_ == 0)
{
lean_object* v___x_2822_; uint8_t v___x_2823_; 
v___x_2822_ = ((lean_object*)(l_Lean_Widget_addWidgetSpec___closed__1));
lean_inc(v___x_2819_);
v___x_2823_ = l_Lean_Syntax_isOfKind(v___x_2819_, v___x_2822_);
if (v___x_2823_ == 0)
{
lean_object* v___y_2824_; uint8_t v___y_2825_; 
lean_dec(v___x_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
v___y_2824_ = _res.v0;
v___y_2825_ = _res.v1;
}
if (v___y_2825_ == 0)
{
lean_dec(v___y_2824_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2824_, v___y_2825_};
return _res;
}
}
else
{
lean_object* v___x_2826_; lean_object* v___x_2827_; uint8_t v___x_2828_; 
v___x_2826_ = l_Lean_Syntax_getArg(v___x_2819_, v___x_2817_);
v___x_2827_ = ((lean_object*)(l_Lean_Widget_addWidgetSpec___closed__3));
lean_inc(v___x_2826_);
v___x_2828_ = l_Lean_Syntax_isOfKind(v___x_2826_, v___x_2827_);
if (v___x_2828_ == 0)
{
lean_object* v___y_2829_; uint8_t v___y_2830_; 
lean_dec(v___x_2826_);
lean_dec(v___x_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
v___y_2829_ = _res.v0;
v___y_2830_ = _res.v1;
}
if (v___y_2830_ == 0)
{
lean_dec(v___y_2829_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2829_, v___y_2830_};
return _res;
}
}
else
{
lean_object* v___x_2831_; lean_object* v___x_2832_; uint8_t v___x_2833_; 
v___x_2831_ = l_Lean_Syntax_getArg(v___x_2819_, v___x_2818_);
lean_dec(v___x_2819_);
v___x_2832_ = ((lean_object*)(l_Lean_Widget_widgetInstanceSpec___closed__3));
lean_inc(v___x_2831_);
v___x_2833_ = l_Lean_Syntax_isOfKind(v___x_2831_, v___x_2832_);
if (v___x_2833_ == 0)
{
lean_object* v___y_2834_; uint8_t v___y_2835_; 
lean_dec(v___x_2831_);
lean_dec(v___x_2826_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
v___y_2834_ = _res.v0;
v___y_2835_ = _res.v1;
}
if (v___y_2835_ == 0)
{
lean_dec(v___y_2834_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2834_, v___y_2835_};
return _res;
}
}
else
{
lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___y_2838_; uint8_t v___y_2839_; 
v___x_2836_ = lean_box(0);
v___x_2837_ = lean_alloc_closure((void*)(l_Lean_Elab_toAttributeKind___boxed), 3, 1);
lean_closure_set(v___x_2837_, 0, v___x_2826_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg(v___x_2837_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
lean_object* v___y_2840_; uint8_t v___y_2841_; 
{
struct lean_results_1 _res = l_Lean_Widget_elabWidgetInstanceSpec(v___x_2831_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2840_ = _res.v0;
v___y_2841_ = _res.v1;
}
if (v___y_2841_ == 0)
{
lean_object* v___y_2842_; uint8_t v___y_2843_; 
lean_inc(v___y_2840_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(v___y_2840_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
uint8_t v___x_2844_; 
v___x_2844_ = lean_unbox(v___y_2838_);
if (v___x_2844_ == 1)
{
lean_object* v___y_2845_; uint8_t v___y_2846_; 
lean_dec(v___y_2840_);
lean_dec(v___y_2838_);
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg(v___y_2842_, v___y_2799_, v___y_2801_);
v___y_2845_ = _res.v0;
v___y_2846_ = _res.v1;
}
if (v___y_2846_ == 0)
{
lean_dec(v___y_2845_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2845_, v___y_2846_};
return _res;
}
}
else
{
lean_object* v_id_2847_; uint64_t v_javascriptHash_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___y_2851_; uint8_t v___y_2852_; 
v_id_2847_ = lean_ctor_get(v___y_2842_, 0);
lean_inc(v_id_2847_);
v_javascriptHash_2848_ = lean_ctor_get_uint64(v___y_2842_, sizeof(void*)*2);
lean_dec(v___y_2842_);
v___x_2849_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__1));
v___x_2850_ = l_Lean_Name_append(v_id_2847_, v___x_2849_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_2850_, v___y_2800_, v___y_2801_);
v___y_2851_ = _res.v0;
v___y_2852_ = _res.v1;
}
if (v___y_2852_ == 0)
{
lean_object* v___y_2853_; uint8_t v___y_2854_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__3___redArg(v___y_2840_, v___y_2799_);
v___y_2853_ = _res.v0;
v___y_2854_ = _res.v1;
}
if (v___y_2854_ == 0)
{
lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; uint8_t v___x_2876_; 
v___x_2876_ = l_Lean_Expr_hasMVar(v___y_2853_);
if (v___x_2876_ == 0)
{
v___y_2856_ = v___y_2796_;
v___y_2857_ = v___y_2797_;
v___y_2858_ = v___y_2798_;
v___y_2859_ = v___y_2799_;
v___y_2860_ = v___y_2800_;
v___y_2861_ = v___y_2801_;
goto v___jp_2855_;
}
else
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___y_2880_; uint8_t v___y_2881_; 
v___x_2877_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__4);
lean_inc(v___y_2853_);
v___x_2878_ = l_Lean_indentExpr(v___y_2853_);
v___x_2879_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2877_);
lean_ctor_set(v___x_2879_, 1, v___x_2878_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(v___x_2879_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2880_ = _res.v0;
v___y_2881_ = _res.v1;
}
if (v___y_2881_ == 0)
{
lean_dec(v___y_2880_);
v___y_2856_ = v___y_2796_;
v___y_2857_ = v___y_2797_;
v___y_2858_ = v___y_2798_;
v___y_2859_ = v___y_2799_;
v___y_2860_ = v___y_2800_;
v___y_2861_ = v___y_2801_;
goto v___jp_2855_;
}
else
{
lean_dec(v___y_2853_);
lean_dec(v___y_2851_);
lean_dec(v___y_2838_);
struct lean_results_1 _res = {v___y_2880_, v___y_2881_};
return _res;
}
}
v___jp_2855_:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; uint8_t v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; 
v___x_2862_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__2);
lean_inc_n(v___y_2851_, 2);
v___x_2863_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2863_, 0, v___y_2851_);
lean_ctor_set(v___x_2863_, 1, v___x_2836_);
lean_ctor_set(v___x_2863_, 2, v___x_2862_);
v___x_2864_ = lean_box(0);
v___x_2865_ = 1;
v___x_2866_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2866_, 0, v___y_2851_);
lean_ctor_set(v___x_2866_, 1, v___x_2836_);
v___x_2867_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2867_, 0, v___x_2863_);
lean_ctor_set(v___x_2867_, 1, v___y_2853_);
lean_ctor_set(v___x_2867_, 2, v___x_2864_);
lean_ctor_set(v___x_2867_, 3, v___x_2866_);
lean_ctor_set_uint8(v___x_2867_, sizeof(void*)*4, v___x_2865_);
v___x_2868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2868_, 0, v___x_2867_);
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_2868_, v___x_2791_, v___x_2821_, v___y_2860_, v___y_2861_);
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
if (v___y_2870_ == 0)
{
uint8_t v___x_2871_; 
lean_dec(v___y_2869_);
v___x_2871_ = lean_unbox(v___y_2838_);
lean_dec(v___y_2838_);
if (v___x_2871_ == 0)
{
lean_object* v___y_2872_; uint8_t v___y_2873_; 
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4(v_javascriptHash_2848_, v___y_2851_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
lean_dec(v___y_2872_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2872_, v___y_2873_};
return _res;
}
}
else
{
lean_object* v___y_2874_; uint8_t v___y_2875_; 
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetScoped___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__5(v_javascriptHash_2848_, v___y_2851_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
if (v___y_2875_ == 0)
{
lean_dec(v___y_2874_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2874_, v___y_2875_};
return _res;
}
}
}
else
{
lean_dec(v___y_2851_);
lean_dec(v___y_2838_);
struct lean_results_1 _res = {v___y_2869_, v___y_2870_};
return _res;
}
}
}
else
{
uint8_t v_tag_2882_; 
lean_dec(v___y_2851_);
lean_dec(v___y_2838_);
v_tag_2882_ = 1;
struct lean_results_1 _res = {v___y_2853_, v_tag_2882_};
return _res;
}
}
else
{
uint8_t v_tag_2883_; 
lean_dec(v___y_2840_);
lean_dec(v___y_2838_);
v_tag_2883_ = 1;
struct lean_results_1 _res = {v___y_2851_, v_tag_2883_};
return _res;
}
}
}
else
{
uint8_t v_tag_2884_; 
lean_dec(v___y_2840_);
lean_dec(v___y_2838_);
v_tag_2884_ = 1;
struct lean_results_1 _res = {v___y_2842_, v_tag_2884_};
return _res;
}
}
else
{
uint8_t v_tag_2885_; 
lean_dec(v___y_2838_);
v_tag_2885_ = 1;
struct lean_results_1 _res = {v___y_2840_, v_tag_2885_};
return _res;
}
}
else
{
uint8_t v_tag_2886_; 
lean_dec(v___x_2831_);
v_tag_2886_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2886_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2887_ = l_Lean_Syntax_getArg(v___x_2819_, v___x_2818_);
lean_dec(v___x_2819_);
v___x_2888_ = ((lean_object*)(l_Lean_Widget_widgetInstanceSpec___closed__7));
lean_inc(v___x_2887_);
v___x_2889_ = l_Lean_Syntax_isOfKind(v___x_2887_, v___x_2888_);
if (v___x_2889_ == 0)
{
lean_object* v___y_2890_; uint8_t v___y_2891_; 
lean_dec(v___x_2887_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabWidgetInstanceSpec_spec__0___redArg();
v___y_2890_ = _res.v0;
v___y_2891_ = _res.v1;
}
if (v___y_2891_ == 0)
{
lean_dec(v___y_2890_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2890_, v___y_2891_};
return _res;
}
}
else
{
lean_object* v_toCold_2892_; lean_object* v_ref_2893_; lean_object* v_quotContext_2894_; lean_object* v_currMacroScope_2895_; uint8_t v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___y_2908_; uint8_t v___y_2909_; 
v_toCold_2892_ = lean_ctor_get(v___y_2800_, 0);
v_ref_2893_ = lean_ctor_get(v___y_2800_, 2);
v_quotContext_2894_ = lean_ctor_get(v_toCold_2892_, 8);
v_currMacroScope_2895_ = lean_ctor_get(v_toCold_2892_, 9);
v___x_2896_ = 0;
v___x_2897_ = l_Lean_SourceInfo_fromRef(v_ref_2893_, v___x_2896_);
v___x_2898_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__48));
v___x_2899_ = lean_obj_once(&l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50, &l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50_once, _init_l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__50);
v___x_2900_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__53));
lean_inc(v_currMacroScope_2895_);
lean_inc(v_quotContext_2894_);
v___x_2901_ = l_Lean_addMacroScope(v_quotContext_2894_, v___x_2900_, v_currMacroScope_2895_);
v___x_2902_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__56));
lean_inc_n(v___x_2897_, 2);
v___x_2903_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2897_);
lean_ctor_set(v___x_2903_, 1, v___x_2899_);
lean_ctor_set(v___x_2903_, 2, v___x_2901_);
lean_ctor_set(v___x_2903_, 3, v___x_2902_);
v___x_2904_ = ((lean_object*)(l___private_Lean_Widget_Commands_0__Lean_Widget_elabWidgetInstanceSpecAux___closed__6));
v___x_2905_ = l_Lean_Syntax_node1(v___x_2897_, v___x_2904_, v___x_2887_);
v___x_2906_ = l_Lean_Syntax_node2(v___x_2897_, v___x_2898_, v___x_2903_, v___x_2905_);
v___x_2907_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___closed__8);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v___x_2906_, v___x_2907_, v___x_2791_, v___x_2791_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2908_ = _res.v0;
v___y_2909_ = _res.v1;
}
if (v___y_2909_ == 0)
{
lean_object* v___y_2910_; uint8_t v___y_2911_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(v___y_2908_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2910_ = _res.v0;
v___y_2911_ = _res.v1;
}
if (v___y_2911_ == 0)
{
uint64_t v_javascriptHash_2912_; lean_object* v___y_2913_; uint8_t v___y_2914_; 
v_javascriptHash_2912_ = lean_ctor_get_uint64(v___y_2910_, sizeof(void*)*1);
lean_dec(v___y_2910_);
{
struct lean_results_1 _res = l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg(v_javascriptHash_2912_, v___y_2799_, v___y_2801_);
v___y_2913_ = _res.v0;
v___y_2914_ = _res.v1;
}
if (v___y_2914_ == 0)
{
lean_dec(v___y_2913_);
v_a_2804_ = v___x_2812_;
goto v___jp_2803_;
}
else
{
struct lean_results_1 _res = {v___y_2913_, v___y_2914_};
return _res;
}
}
else
{
uint8_t v_tag_2915_; 
v_tag_2915_ = 1;
struct lean_results_1 _res = {v___y_2910_, v_tag_2915_};
return _res;
}
}
else
{
uint8_t v_tag_2916_; 
v_tag_2916_ = 1;
struct lean_results_1 _res = {v___y_2908_, v_tag_2916_};
return _res;
}
}
}
}
}
v___jp_2803_:
{
size_t v___x_2805_; size_t v___x_2806_; 
v___x_2805_ = ((size_t)1ULL);
v___x_2806_ = lean_usize_add(v_i_2794_, v___x_2805_);
v_i_2794_ = v___x_2806_;
v_b_2795_ = v_a_2804_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8___boxed(lean_object* v___x_2917_, lean_object* v_as_2918_, lean_object* v_sz_2919_, lean_object* v_i_2920_, lean_object* v_b_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_){
_start:
{
uint8_t v___x_27543__boxed_2929_; size_t v_sz_boxed_2930_; size_t v_i_boxed_2931_; lean_object* v_res_2932_; 
v___x_27543__boxed_2929_ = lean_unbox(v___x_2917_);
v_sz_boxed_2930_ = lean_unbox_usize(v_sz_2919_);
lean_dec(v_sz_2919_);
v_i_boxed_2931_ = lean_unbox_usize(v_i_2920_);
lean_dec(v_i_2920_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8(v___x_27543__boxed_2929_, v_as_2918_, v_sz_boxed_2930_, v_i_boxed_2931_, v_b_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_);
v_res_2932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2932_, 0, _res.v0);
}
lean_dec(v___y_2927_);
lean_dec_ref(v___y_2926_);
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
lean_dec_ref(v_as_2918_);
return v_res_2932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabShowPanelWidgetsCmd___lam__0(uint8_t v___x_2933_, lean_object* v___x_2934_, size_t v_sz_2935_, size_t v___x_2936_, lean_object* v___x_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_){
_start:
{
lean_object* v___y_2945_; uint8_t v___y_2946_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__8(v___x_2933_, v___x_2934_, v_sz_2935_, v___x_2936_, v___x_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_);
v___y_2945_ = _res.v0;
v___y_2946_ = _res.v1;
}
if (v___y_2946_ == 0)
{
uint8_t v_tag_2947_; 
lean_dec(v___y_2945_);
v_tag_2947_ = 0;
struct lean_results_1 _res = {v___x_2937_, v_tag_2947_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2945_, v___y_2946_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_elabShowPanelWidgetsCmd___lam__0___boxed(lean_object* v___x_2948_, lean_object* v___x_2949_, lean_object* v_sz_2950_, lean_object* v___x_2951_, lean_object* v___x_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_){
_start:
{
uint8_t v___x_27801__boxed_2960_; size_t v_sz_boxed_2961_; size_t v___x_27803__boxed_2962_; lean_object* v_res_2963_; 
v___x_27801__boxed_2960_ = lean_unbox(v___x_2948_);
v_sz_boxed_2961_ = lean_unbox_usize(v_sz_2950_);
lean_dec(v_sz_2950_);
v___x_27803__boxed_2962_ = lean_unbox_usize(v___x_2951_);
lean_dec(v___x_2951_);
{
struct lean_results_1 _res = l_Lean_Widget_elabShowPanelWidgetsCmd___lam__0(v___x_27801__boxed_2960_, v___x_2949_, v_sz_boxed_2961_, v___x_27803__boxed_2962_, v___x_2952_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_);
v_res_2963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2963_, 0, _res.v0);
}
lean_dec(v___y_2958_);
lean_dec_ref(v___y_2957_);
lean_dec(v___y_2956_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2954_);
lean_dec_ref(v___y_2953_);
lean_dec_ref(v___x_2949_);
return v_res_2963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabShowPanelWidgetsCmd(lean_object* v_x_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_){
_start:
{
lean_object* v___x_2970_; uint8_t v___x_2971_; 
v___x_2970_ = ((lean_object*)(l_Lean_Widget_showPanelWidgetsCmd___closed__1));
lean_inc(v_x_2966_);
v___x_2971_ = l_Lean_Syntax_isOfKind(v_x_2966_, v___x_2970_);
if (v___x_2971_ == 0)
{
lean_dec(v_x_2966_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg();
}
else
{
lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v_ws_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; size_t v_sz_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___f_2983_; 
v___x_2974_ = lean_unsigned_to_nat(2u);
v___x_2975_ = l_Lean_Syntax_getArg(v_x_2966_, v___x_2974_);
lean_dec(v_x_2966_);
v_ws_2976_ = l_Lean_Syntax_getArgs(v___x_2975_);
lean_dec(v___x_2975_);
v___x_2977_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_ws_2976_);
lean_dec_ref(v_ws_2976_);
v___x_2978_ = lean_box(0);
v_sz_2979_ = lean_array_size(v___x_2977_);
v___x_2980_ = lean_box(v___x_2971_);
v___x_2981_ = lean_box_usize(v_sz_2979_);
v___x_2982_ = ((lean_object*)(l_Lean_Widget_elabShowPanelWidgetsCmd___boxed__const__1));
v___f_2983_ = lean_alloc_closure((void*)(l_Lean_Widget_elabShowPanelWidgetsCmd___lam__0___boxed), 12, 5);
lean_closure_set(v___f_2983_, 0, v___x_2980_);
lean_closure_set(v___f_2983_, 1, v___x_2977_);
lean_closure_set(v___f_2983_, 2, v___x_2981_);
lean_closure_set(v___f_2983_, 3, v___x_2982_);
lean_closure_set(v___f_2983_, 4, v___x_2978_);
return l_Lean_Elab_Command_liftTermElabM___redArg(v___f_2983_, v_a_2967_, v_a_2968_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_elabShowPanelWidgetsCmd___boxed(lean_object* v_x_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_, lean_object* v_a_2989_){
_start:
{
lean_object* v_res_2990_; 
{
struct lean_results_1 _res = l_Lean_Widget_elabShowPanelWidgetsCmd(v_x_2986_, v_a_2987_, v_a_2988_);
v_res_2990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2990_, 0, _res.v0);
}
lean_dec(v_a_2988_);
lean_dec_ref(v_a_2987_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2(lean_object* v_00_u03b1_2991_, lean_object* v_x_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___redArg(v_x_2992_, v___y_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2996_, lean_object* v_x_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__2(v_00_u03b1_2996_, v_x_2997_, v___y_2998_, v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec_ref(v_x_2997_);
return v_res_3000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7(lean_object* v_00_u03b1_3001_, lean_object* v_ref_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___redArg(v_ref_3002_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7___boxed(lean_object* v_00_u03b1_3012_, lean_object* v_ref_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_){
_start:
{
lean_object* v_res_3021_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__7(v_00_u03b1_3012_, v_ref_3013_, v___y_3014_, v___y_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_);
v_res_3021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3021_, 0, _res.v0);
}
lean_dec(v___y_3019_);
lean_dec_ref(v___y_3018_);
lean_dec(v___y_3017_);
lean_dec_ref(v___y_3016_);
lean_dec(v___y_3015_);
lean_dec_ref(v___y_3014_);
return v_res_3021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1(lean_object* v_00_u03b1_3022_, lean_object* v_x_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___redArg(v_x_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1___boxed(lean_object* v_00_u03b1_3033_, lean_object* v_x_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_){
_start:
{
lean_object* v_res_3042_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1(v_00_u03b1_3033_, v_x_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
v_res_3042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3042_, 0, _res.v0);
}
lean_dec(v___y_3040_);
lean_dec_ref(v___y_3039_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
return v_res_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__12(lean_object* v_00_u03b2_3043_){
_start:
{
lean_object* v___x_3044_; 
v___x_3044_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__5);
return v___x_3044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2(lean_object* v_wi_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_){
_start:
{
return l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___redArg(v_wi_3045_, v___y_3049_, v___y_3051_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2___boxed(lean_object* v_wi_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_){
_start:
{
lean_object* v_res_3063_; 
{
struct lean_results_1 _res = l_Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2(v_wi_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_);
v_res_3063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3063_, 0, _res.v0);
}
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
lean_dec(v___y_3059_);
lean_dec_ref(v___y_3058_);
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
return v_res_3063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6(lean_object* v_00_u03b1_3064_, lean_object* v_msg_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_){
_start:
{
return l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(v_msg_3065_, v___y_3066_, v___y_3067_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___boxed(lean_object* v_00_u03b1_3075_, lean_object* v_msg_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_){
_start:
{
lean_object* v_res_3084_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6(v_00_u03b1_3075_, v_msg_3076_, v___y_3077_, v___y_3078_, v___y_3079_, v___y_3080_, v___y_3081_, v___y_3082_);
v_res_3084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3084_, 0, _res.v0);
}
lean_dec(v___y_3082_);
lean_dec_ref(v___y_3081_);
lean_dec(v___y_3080_);
lean_dec_ref(v___y_3079_);
lean_dec(v___y_3078_);
lean_dec_ref(v___y_3077_);
return v_res_3084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7(uint64_t v_h_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
return l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg(v_h_3085_, v___y_3089_, v___y_3091_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___boxed(lean_object* v_h_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_){
_start:
{
uint64_t v_h_boxed_3103_; lean_object* v_res_3104_; 
v_h_boxed_3103_ = lean_unbox_uint64(v_h_3095_);
lean_dec_ref(v_h_3095_);
{
struct lean_results_1 _res = l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7(v_h_boxed_3103_, v___y_3096_, v___y_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
v_res_3104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3104_, 0, _res.v0);
}
lean_dec(v___y_3101_);
lean_dec_ref(v___y_3100_);
lean_dec(v___y_3099_);
lean_dec_ref(v___y_3098_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
return v_res_3104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1(lean_object* v_cls_3105_, lean_object* v_msg_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___redArg(v_cls_3105_, v_msg_3106_, v___y_3109_, v___y_3110_, v___y_3111_, v___y_3112_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1___boxed(lean_object* v_cls_3116_, lean_object* v_msg_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v_res_3125_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__1(v_cls_3116_, v_msg_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec_ref(v___y_3118_);
return v_res_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4(lean_object* v_as_3126_, lean_object* v_as_x27_3127_, lean_object* v_b_3128_, lean_object* v_a_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___redArg(v_as_x27_3127_, v_b_3128_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4___boxed(lean_object* v_as_3139_, lean_object* v_as_x27_3140_, lean_object* v_b_3141_, lean_object* v_a_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_){
_start:
{
lean_object* v_res_3150_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__4(v_as_3139_, v_as_x27_3140_, v_b_3141_, v_a_3142_, v___y_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_);
v_res_3150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3150_, 0, _res.v0);
}
lean_dec(v___y_3148_);
lean_dec_ref(v___y_3147_);
lean_dec(v___y_3146_);
lean_dec_ref(v___y_3145_);
lean_dec(v___y_3144_);
lean_dec_ref(v___y_3143_);
lean_dec(v_as_x27_3140_);
lean_dec(v_as_3139_);
return v_res_3150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6(lean_object* v_00_u03b1_3151_, lean_object* v_ref_3152_, lean_object* v_msg_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___redArg(v_ref_3152_, v_msg_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6___boxed(lean_object* v_00_u03b1_3163_, lean_object* v_ref_3164_, lean_object* v_msg_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_){
_start:
{
lean_object* v_res_3173_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__6(v_00_u03b1_3163_, v_ref_3164_, v_msg_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_);
v_res_3173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3173_, 0, _res.v0);
}
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec(v___y_3167_);
lean_dec_ref(v___y_3166_);
lean_dec(v_ref_3164_);
return v_res_3173_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9(lean_object* v_00_u03b4_3174_, lean_object* v_t_3175_, uint64_t v_k_3176_, lean_object* v_fallback_3177_){
_start:
{
lean_object* v___x_3178_; 
v___x_3178_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___redArg(v_t_3175_, v_k_3176_, v_fallback_3177_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9___boxed(lean_object* v_00_u03b4_3179_, lean_object* v_t_3180_, lean_object* v_k_3181_, lean_object* v_fallback_3182_){
_start:
{
uint64_t v_k_boxed_3183_; lean_object* v_res_3184_; 
v_k_boxed_3183_ = lean_unbox_uint64(v_k_3181_);
lean_dec_ref(v_k_3181_);
v_res_3184_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__9(v_00_u03b4_3179_, v_t_3180_, v_k_boxed_3183_, v_fallback_3182_);
lean_dec(v_fallback_3182_);
lean_dec(v_t_3180_);
return v_res_3184_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10(lean_object* v_00_u03b2_3185_, uint64_t v_k_3186_, lean_object* v_v_3187_, lean_object* v_t_3188_, lean_object* v_hl_3189_){
_start:
{
lean_object* v___x_3190_; 
v___x_3190_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___redArg(v_k_3186_, v_v_3187_, v_t_3188_);
return v___x_3190_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10___boxed(lean_object* v_00_u03b2_3191_, lean_object* v_k_3192_, lean_object* v_v_3193_, lean_object* v_t_3194_, lean_object* v_hl_3195_){
_start:
{
uint64_t v_k_boxed_3196_; lean_object* v_res_3197_; 
v_k_boxed_3196_ = lean_unbox_uint64(v_k_3192_);
lean_dec_ref(v_k_3192_);
v_res_3197_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__10(v_00_u03b2_3191_, v_k_boxed_3196_, v_v_3193_, v_t_3194_, v_hl_3195_);
return v_res_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11_spec__16(lean_object* v_00_u03b2_3198_){
_start:
{
lean_object* v___x_3199_; 
v___x_3199_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2);
return v___x_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11___redArg(){
_start:
{
lean_object* v___x_3201_; 
v___x_3201_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2);
return v___x_3201_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11___redArg___boxed(lean_object* v___dummy_3202_){
_start:
{
lean_object* v_res_3203_; 
v_res_3203_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11___redArg();
return v_res_3203_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Widget_addPanelWidgetLocal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__2_spec__11(lean_object* v_00_u03b2_3204_){
_start:
{
lean_object* v___x_3205_; 
v___x_3205_ = lean_obj_once(&l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2, &l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2_once, _init_l_Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7___redArg___closed__2);
return v___x_3205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15(lean_object* v_00_u03b1_3206_, lean_object* v_00_u03b2_3207_, lean_object* v_00_u03c3_3208_, lean_object* v_ext_3209_, lean_object* v_b_3210_, uint8_t v_kind_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_){
_start:
{
return l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___redArg(v_ext_3209_, v_b_3210_, v_kind_3211_, v___y_3215_, v___y_3216_, v___y_3217_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15___boxed(lean_object* v_00_u03b1_3221_, lean_object* v_00_u03b2_3222_, lean_object* v_00_u03c3_3223_, lean_object* v_ext_3224_, lean_object* v_b_3225_, lean_object* v_kind_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_){
_start:
{
uint8_t v_kind_boxed_3234_; lean_object* v_res_3235_; 
v_kind_boxed_3234_ = lean_unbox(v_kind_3226_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Widget_addPanelWidgetGlobal___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__4_spec__15(v_00_u03b1_3221_, v_00_u03b2_3222_, v_00_u03c3_3223_, v_ext_3224_, v_b_3225_, v_kind_boxed_3234_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_);
v_res_3235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3235_, 0, _res.v0);
}
lean_dec(v___y_3232_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
lean_dec(v___y_3228_);
lean_dec_ref(v___y_3227_);
return v_res_3235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19(lean_object* v_msgData_3236_, lean_object* v_macroStack_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___redArg(v_msgData_3236_, v_macroStack_3237_, v___y_3242_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19___boxed(lean_object* v_msgData_3247_, lean_object* v_macroStack_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_){
_start:
{
lean_object* v_res_3256_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6_spec__19(v_msgData_3247_, v_macroStack_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
v_res_3256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3256_, 0, _res.v0);
}
lean_dec(v___y_3254_);
lean_dec_ref(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec_ref(v___y_3251_);
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
return v_res_3256_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21(lean_object* v_00_u03b2_3257_, uint64_t v_k_3258_, lean_object* v_t_3259_, lean_object* v_h_3260_){
_start:
{
lean_object* v___x_3261_; 
v___x_3261_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___redArg(v_k_3258_, v_t_3259_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21___boxed(lean_object* v_00_u03b2_3262_, lean_object* v_k_3263_, lean_object* v_t_3264_, lean_object* v_h_3265_){
_start:
{
uint64_t v_k_boxed_3266_; lean_object* v_res_3267_; 
v_k_boxed_3266_ = lean_unbox_uint64(v_k_3263_);
lean_dec_ref(v_k_3263_);
v_res_3267_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Widget_erasePanelWidget___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__7_spec__21(v_00_u03b2_3262_, v_k_boxed_3266_, v_t_3264_, v_h_3265_);
return v_res_3267_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_3268_, lean_object* v_m_3269_, lean_object* v_a_3270_){
_start:
{
lean_object* v___x_3271_; 
v___x_3271_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___redArg(v_m_3269_, v_a_3270_);
return v___x_3271_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7___boxed(lean_object* v_00_u03b2_3272_, lean_object* v_m_3273_, lean_object* v_a_3274_){
_start:
{
lean_object* v_res_3275_; 
v_res_3275_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7(v_00_u03b2_3272_, v_m_3273_, v_a_3274_);
lean_dec(v_a_3274_);
lean_dec_ref(v_m_3273_);
return v_res_3275_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15(lean_object* v_00_u03b2_3276_, lean_object* v_x_3277_, lean_object* v_x_3278_){
_start:
{
uint8_t v___x_3279_; 
v___x_3279_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___redArg(v_x_3277_, v_x_3278_);
return v___x_3279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15___boxed(lean_object* v_00_u03b2_3280_, lean_object* v_x_3281_, lean_object* v_x_3282_){
_start:
{
uint8_t v_res_3283_; lean_object* v_r_3284_; 
v_res_3283_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15(v_00_u03b2_3280_, v_x_3281_, v_x_3282_);
lean_dec_ref(v_x_3282_);
lean_dec_ref(v_x_3281_);
v_r_3284_ = lean_box(v_res_3283_);
return v_r_3284_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18(lean_object* v_00_u03b2_3285_, lean_object* v_a_3286_, lean_object* v_x_3287_){
_start:
{
lean_object* v___x_3288_; 
v___x_3288_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___redArg(v_a_3286_, v_x_3287_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18___boxed(lean_object* v_00_u03b2_3289_, lean_object* v_a_3290_, lean_object* v_x_3291_){
_start:
{
lean_object* v_res_3292_; 
v_res_3292_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__7_spec__18(v_00_u03b2_3289_, v_a_3290_, v_x_3291_);
lean_dec(v_x_3291_);
lean_dec(v_a_3290_);
return v_res_3292_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27(lean_object* v_00_u03b2_3293_, lean_object* v_x_3294_, size_t v_x_3295_, lean_object* v_x_3296_){
_start:
{
uint8_t v___x_3297_; 
v___x_3297_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___redArg(v_x_3294_, v_x_3295_, v_x_3296_);
return v___x_3297_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27___boxed(lean_object* v_00_u03b2_3298_, lean_object* v_x_3299_, lean_object* v_x_3300_, lean_object* v_x_3301_){
_start:
{
size_t v_x_28211__boxed_3302_; uint8_t v_res_3303_; lean_object* v_r_3304_; 
v_x_28211__boxed_3302_ = lean_unbox_usize(v_x_3300_);
lean_dec(v_x_3300_);
v_res_3303_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27(v_00_u03b2_3298_, v_x_3299_, v_x_28211__boxed_3302_, v_x_3301_);
lean_dec_ref(v_x_3301_);
lean_dec_ref(v_x_3299_);
v_r_3304_ = lean_box(v_res_3303_);
return v_r_3304_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31(lean_object* v_00_u03b2_3305_, lean_object* v_keys_3306_, lean_object* v_vals_3307_, lean_object* v_heq_3308_, lean_object* v_k_3309_, uint8_t v_miss_3310_, size_t v_i_3311_){
_start:
{
uint8_t v___x_3312_; 
v___x_3312_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___redArg(v_keys_3306_, v_k_3309_, v_miss_3310_, v_i_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31___boxed(lean_object* v_00_u03b2_3313_, lean_object* v_keys_3314_, lean_object* v_vals_3315_, lean_object* v_heq_3316_, lean_object* v_k_3317_, lean_object* v_miss_3318_, lean_object* v_i_3319_){
_start:
{
uint8_t v_miss_boxed_3320_; size_t v_i_boxed_3321_; uint8_t v_res_3322_; lean_object* v_r_3323_; 
v_miss_boxed_3320_ = lean_unbox(v_miss_3318_);
v_i_boxed_3321_ = lean_unbox_usize(v_i_3319_);
lean_dec(v_i_3319_);
v_res_3322_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__1_spec__3_spec__5_spec__15_spec__27_spec__31(v_00_u03b2_3313_, v_keys_3314_, v_vals_3315_, v_heq_3316_, v_k_3317_, v_miss_boxed_3320_, v_i_boxed_3321_);
lean_dec_ref(v_k_3317_);
lean_dec_ref(v_vals_3315_);
lean_dec_ref(v_keys_3314_);
v_r_3323_ = lean_box(v_res_3322_);
return v_r_3323_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabWidgetCmd___lam__0(lean_object* v_s_3341_, lean_object* v_x_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_){
_start:
{
lean_object* v___y_3350_; uint8_t v___y_3351_; 
{
struct lean_results_1 _res = l_Lean_Widget_elabWidgetInstanceSpec(v_s_3341_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_);
v___y_3350_ = _res.v0;
v___y_3351_ = _res.v1;
}
if (v___y_3351_ == 0)
{
lean_object* v___y_3352_; uint8_t v___y_3353_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(v___y_3350_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_);
v___y_3352_ = _res.v0;
v___y_3353_ = _res.v1;
}
if (v___y_3353_ == 0)
{
uint64_t v_javascriptHash_3354_; lean_object* v_props_3355_; 
v_javascriptHash_3354_ = lean_ctor_get_uint64(v___y_3352_, sizeof(void*)*2);
v_props_3355_ = lean_ctor_get(v___y_3352_, 1);
lean_inc_ref(v_props_3355_);
lean_dec(v___y_3352_);
return l_Lean_Widget_savePanelWidgetInfo(v_javascriptHash_3354_, v_props_3355_, v_x_3342_, v___y_3347_, v___y_3348_);
}
else
{
uint8_t v_tag_3358_; 
lean_dec(v_x_3342_);
v_tag_3358_ = 1;
struct lean_results_1 _res = {v___y_3352_, v_tag_3358_};
return _res;
}
}
else
{
uint8_t v_tag_3359_; 
lean_dec(v_x_3342_);
v_tag_3359_ = 1;
struct lean_results_1 _res = {v___y_3350_, v_tag_3359_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_elabWidgetCmd___lam__0___boxed(lean_object* v_s_3360_, lean_object* v_x_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_){
_start:
{
lean_object* v_res_3369_; 
{
struct lean_results_1 _res = l_Lean_Widget_elabWidgetCmd___lam__0(v_s_3360_, v_x_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_);
v_res_3369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3369_, 0, _res.v0);
}
lean_dec(v___y_3367_);
lean_dec_ref(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
return v_res_3369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_elabWidgetCmd(lean_object* v_x_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_){
_start:
{
lean_object* v___x_3374_; uint8_t v___x_3375_; 
v___x_3374_ = ((lean_object*)(l_Lean_Widget_widgetCmd___closed__1));
lean_inc(v_x_3370_);
v___x_3375_ = l_Lean_Syntax_isOfKind(v_x_3370_, v___x_3374_);
if (v___x_3375_ == 0)
{
lean_dec(v_x_3370_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__0___redArg();
}
else
{
lean_object* v___x_3378_; lean_object* v_s_3379_; lean_object* v___f_3380_; 
v___x_3378_ = lean_unsigned_to_nat(1u);
v_s_3379_ = l_Lean_Syntax_getArg(v_x_3370_, v___x_3378_);
v___f_3380_ = lean_alloc_closure((void*)(l_Lean_Widget_elabWidgetCmd___lam__0___boxed), 9, 2);
lean_closure_set(v___f_3380_, 0, v_s_3379_);
lean_closure_set(v___f_3380_, 1, v_x_3370_);
return l_Lean_Elab_Command_liftTermElabM___redArg(v___f_3380_, v_a_3371_, v_a_3372_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_elabWidgetCmd___boxed(lean_object* v_x_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_){
_start:
{
lean_object* v_res_3387_; 
{
struct lean_results_1 _res = l_Lean_Widget_elabWidgetCmd(v_x_3383_, v_a_3384_, v_a_3385_);
v_res_3387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3387_, 0, _res.v0);
}
lean_dec(v_a_3385_);
lean_dec_ref(v_a_3384_);
return v_res_3387_;
}
}
lean_object* runtime_initialize_Init_Notation(uint8_t builtin);
lean_object* runtime_initialize_Lean_Attributes(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Widget_Commands(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Widget_UserWidget(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Widget_Commands(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Widget_UserWidget(uint8_t builtin);
lean_object* initialize_Init_Notation(uint8_t builtin);
lean_object* initialize_Lean_Attributes(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Widget_Commands(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_Commands(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Widget_Commands(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Widget_Commands(builtin);
}
#ifdef __cplusplus
}
#endif
