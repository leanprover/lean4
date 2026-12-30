// Lean compiler output
// Module: Lean.Elab.MacroRules
// Imports: public import Lean.Elab.Syntax public import Lean.Elab.AuxDef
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_checkRuleAltKind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Parser_Command_visibility_ofAttrKind(lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_TSyntax_getId(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_resolveSyntaxKind(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_expandNoKindMacroRulesAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_adaptRulesExpander(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_mkMacroRulesFun_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_mkMacroRulesFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__0 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__1 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__2 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__3 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__3_value),LEAN_SCALAR_PTR_LITERAL(249, 155, 133, 242, 71, 132, 191, 97)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__4 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__4_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__5 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__5_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__6 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__6_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__7 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__7_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__8 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Command_mkMacroRulesFun___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__9;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchAlt"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__10 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__10_value),LEAN_SCALAR_PTR_LITERAL(178, 0, 203, 112, 215, 49, 100, 229)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__11 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__11_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "|"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__12 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__12_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__13 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__13_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__14 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__14_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__15 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__15_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__16 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__16_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "noErrorIfUnused"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__17 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__17_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__17_value),LEAN_SCALAR_PTR_LITERAL(161, 26, 252, 46, 47, 233, 154, 57)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__18 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__18_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "no_error_if_unused%"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__19 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__19_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__20 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__20_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__21 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__21_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "throw"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__22 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__22_value;
static lean_once_cell_t l_Lean_Elab_Command_mkMacroRulesFun___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__23;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__22_value),LEAN_SCALAR_PTR_LITERAL(60, 81, 80, 209, 187, 239, 255, 113)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__24 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__24_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MonadExcept"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__25 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__25_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__25_value),LEAN_SCALAR_PTR_LITERAL(162, 154, 253, 120, 110, 153, 103, 113)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__26_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__22_value),LEAN_SCALAR_PTR_LITERAL(121, 11, 61, 69, 62, 207, 229, 53)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__26 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__26_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__26_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__27 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__27_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__27_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__28 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__28_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Macro.Exception.unsupportedSyntax"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__29 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__29_value;
static lean_once_cell_t l_Lean_Elab_Command_mkMacroRulesFun___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__30;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Macro"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__31 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__31_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Exception"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__32 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__32_value;
static const lean_string_object l_Lean_Elab_Command_mkMacroRulesFun___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "unsupportedSyntax"};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__33 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__33_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__31_value),LEAN_SCALAR_PTR_LITERAL(168, 205, 218, 0, 241, 122, 66, 251)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__32_value),LEAN_SCALAR_PTR_LITERAL(215, 141, 7, 16, 63, 180, 3, 59)}};
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value_aux_2),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__33_value),LEAN_SCALAR_PTR_LITERAL(110, 23, 159, 194, 88, 95, 49, 128)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__34 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__35 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__35_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__34_value)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__36 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__36_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__36_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__37 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__37_value;
static const lean_ctor_object l_Lean_Elab_Command_mkMacroRulesFun___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__35_value),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__37_value)}};
static const lean_object* l_Lean_Elab_Command_mkMacroRulesFun___closed__38 = (const lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__38_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_mkMacroRulesFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_mkMacroRulesFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "macro_rules"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__2_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__3_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "macroRules"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__4 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Command_elabMacroRulesAux___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__5;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__4_value),LEAN_SCALAR_PTR_LITERAL(6, 217, 176, 227, 245, 86, 100, 50)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__6 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__6_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__7 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Command_elabMacroRulesAux___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__8;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__31_value),LEAN_SCALAR_PTR_LITERAL(153, 13, 84, 30, 172, 208, 133, 203)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__9 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__9_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__10 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__10_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__11 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__11_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__12 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__12_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "aux_def"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__13 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__11_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__12_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__13_value),LEAN_SCALAR_PTR_LITERAL(83, 33, 36, 212, 17, 187, 86, 94)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__14 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__14_value;
static const lean_array_object l_Lean_Elab_Command_elabMacroRulesAux___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__15 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__15_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "attrInstance"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__16 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__16_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__16_value),LEAN_SCALAR_PTR_LITERAL(241, 75, 242, 110, 47, 5, 20, 104)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__17 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__17_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__18 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__18_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "macro"};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__19 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__19_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__18_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__19_value),LEAN_SCALAR_PTR_LITERAL(17, 202, 70, 6, 8, 133, 137, 74)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__20 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__20_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRulesAux___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Elab_Command_elabMacroRulesAux___closed__21 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__21_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRulesAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRulesAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__5___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__5___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "kind"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__5___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__5___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__5___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__5___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__12_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 80, 75, 5, 165, 87, 197, 1)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__31_value),LEAN_SCALAR_PTR_LITERAL(168, 205, 218, 0, 241, 122, 66, 251)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__2_value),((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__4_value)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__5_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__6_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "local"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(136, 104, 45, 91, 146, 14, 86, 4)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__11 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__12 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(66, 184, 196, 169, 25, 125, 40, 35)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13_value;
static const lean_string_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__14 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__12_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value_aux_2),((lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Command_elabMacroRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_elabMacroRules___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Command_elabMacroRules___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabMacroRules___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabMacroRules"};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_mkMacroRulesFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__11_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Command_elabMacroRulesAux___closed__12_value),LEAN_SCALAR_PTR_LITERAL(177, 181, 244, 12, 1, 14, 170, 235)}};
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 95, 207, 180, 64, 53, 80, 160)}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(38) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(68) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__0_value),((lean_object*)(((size_t)(38) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__1_value),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(42) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__3_value),((lean_object*)(((size_t)(42) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__4_value),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(lean_object* v___y_1_){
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
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg___boxed(lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v_res_10_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v___y_8_);
v_res_10_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_10_, 0, _res.v0);
}
lean_dec(v___y_8_);
return v_res_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1(lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
return l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v___y_12_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___boxed(lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1(v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_mkMacroRulesFun_spec__0(lean_object* v_cmdName_20_, lean_object* v_k_21_, size_t v_sz_22_, size_t v_i_23_, lean_object* v_bs_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
uint8_t v___x_28_; 
v___x_28_ = lean_usize_dec_lt(v_i_23_, v_sz_22_);
if (v___x_28_ == 0)
{
uint8_t v_tag_29_; 
lean_dec(v_k_21_);
lean_dec_ref(v_cmdName_20_);
v_tag_29_ = 0;
struct lean_results_1 _res = {v_bs_24_, v_tag_29_};
return _res;
}
else
{
lean_object* v_v_30_; lean_object* v___x_31_; lean_object* v_bs_x27_32_; lean_object* v___y_33_; uint8_t v___y_34_; 
v_v_30_ = lean_array_uget(v_bs_24_, v_i_23_);
v___x_31_ = lean_unsigned_to_nat(0u);
v_bs_x27_32_ = lean_array_uset(v_bs_24_, v_i_23_, v___x_31_);
lean_inc(v_k_21_);
lean_inc_ref(v_cmdName_20_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_checkRuleAltKind(v_cmdName_20_, v_k_21_, v_v_30_, v___y_25_, v___y_26_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
if (v___y_34_ == 0)
{
size_t v___x_35_; size_t v___x_36_; lean_object* v___x_37_; 
v___x_35_ = ((size_t)1ULL);
v___x_36_ = lean_usize_add(v_i_23_, v___x_35_);
v___x_37_ = lean_array_uset(v_bs_x27_32_, v_i_23_, v___y_33_);
v_i_23_ = v___x_36_;
v_bs_24_ = v___x_37_;
goto _start;
}
else
{
uint8_t v_tag_40_; 
lean_dec_ref(v_bs_x27_32_);
lean_dec(v_k_21_);
lean_dec_ref(v_cmdName_20_);
v_tag_40_ = 1;
struct lean_results_1 _res = {v___y_33_, v_tag_40_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_mkMacroRulesFun_spec__0___boxed(lean_object* v_cmdName_41_, lean_object* v_k_42_, lean_object* v_sz_43_, lean_object* v_i_44_, lean_object* v_bs_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
size_t v_sz_boxed_49_; size_t v_i_boxed_50_; lean_object* v_res_51_; 
v_sz_boxed_49_ = lean_unbox_usize(v_sz_43_);
lean_dec(v_sz_43_);
v_i_boxed_50_ = lean_unbox_usize(v_i_44_);
lean_dec(v_i_44_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_mkMacroRulesFun_spec__0(v_cmdName_41_, v_k_42_, v_sz_boxed_49_, v_i_boxed_50_, v_bs_45_, v___y_46_, v___y_47_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
return v_res_51_;
}
}
static lean_object* _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__9(void){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = l_Array_mkArray0___redArg();
return v___x_70_;
}
}
static lean_object* _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__23(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_100_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__22));
v___x_101_ = l_String_toRawSubstring_x27(v___x_100_);
return v___x_101_;
}
}
static lean_object* _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__30(void){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__29));
v___x_116_ = l_String_toRawSubstring_x27(v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_mkMacroRulesFun(lean_object* v_cmdName_136_, lean_object* v_k_137_, lean_object* v_alts_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
size_t v_sz_142_; size_t v___x_143_; lean_object* v___y_144_; uint8_t v___y_145_; 
v_sz_142_ = lean_array_size(v_alts_138_);
v___x_143_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_mkMacroRulesFun_spec__0(v_cmdName_136_, v_k_137_, v_sz_142_, v___x_143_, v_alts_138_, v_a_139_, v_a_140_);
v___y_144_ = _res.v0;
v___y_145_ = _res.v1;
}
if (v___y_145_ == 0)
{
lean_object* v___y_146_; uint8_t v___y_147_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_139_);
v___y_146_ = _res.v0;
v___y_147_ = _res.v1;
}
if (v___y_147_ == 0)
{
uint8_t v___x_148_; lean_object* v___x_149_; lean_object* v___y_150_; uint8_t v___y_151_; 
v___x_148_ = 0;
v___x_149_ = l_Lean_SourceInfo_fromRef(v___y_146_, v___x_148_);
lean_dec(v___y_146_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_139_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
lean_object* v_a_153_; lean_object* v_quotContext_x3f_195_; 
v_quotContext_x3f_195_ = lean_ctor_get(v_a_139_, 5);
if (!lean_is_scalar(v_quotContext_x3f_195_))
{
lean_object* v_val_198_; 
v_val_198_ = lean_ctor_get(v_quotContext_x3f_195_, 0);
lean_inc(v_val_198_);
v_a_153_ = v_val_198_;
goto v___jp_152_;
}
else
{
lean_object* v___y_196_; uint8_t v___y_197_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v_a_140_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
v_a_153_ = v___y_196_;
goto v___jp_152_;
}
v___jp_152_:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v_tag_194_; 
v___x_154_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__3));
v___x_155_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__4));
lean_inc_n(v___x_149_, 16);
v___x_156_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_149_);
lean_ctor_set(v___x_156_, 1, v___x_154_);
v___x_157_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__6));
v___x_158_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_159_ = lean_obj_once(&l_Lean_Elab_Command_mkMacroRulesFun___closed__9, &l_Lean_Elab_Command_mkMacroRulesFun___closed__9_once, _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__9);
v___x_160_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__11));
v___x_161_ = l_Array_append___redArg(v___x_159_, v___y_144_);
lean_dec(v___y_144_);
v___x_162_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__12));
v___x_163_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_149_);
lean_ctor_set(v___x_163_, 1, v___x_162_);
v___x_164_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__14));
v___x_165_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__15));
v___x_166_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_149_);
lean_ctor_set(v___x_166_, 1, v___x_165_);
v___x_167_ = l_Lean_Syntax_node1(v___x_149_, v___x_164_, v___x_166_);
v___x_168_ = l_Lean_Syntax_node1(v___x_149_, v___x_158_, v___x_167_);
v___x_169_ = l_Lean_Syntax_node1(v___x_149_, v___x_158_, v___x_168_);
v___x_170_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__16));
v___x_171_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_149_);
lean_ctor_set(v___x_171_, 1, v___x_170_);
v___x_172_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__18));
v___x_173_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__19));
v___x_174_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_149_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
v___x_175_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__21));
v___x_176_ = lean_obj_once(&l_Lean_Elab_Command_mkMacroRulesFun___closed__23, &l_Lean_Elab_Command_mkMacroRulesFun___closed__23_once, _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__23);
v___x_177_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__24));
lean_inc(v___y_150_);
lean_inc(v_a_153_);
v___x_178_ = l_Lean_addMacroScope(v_a_153_, v___x_177_, v___y_150_);
v___x_179_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__28));
v___x_180_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_180_, 0, v___x_149_);
lean_ctor_set(v___x_180_, 1, v___x_176_);
lean_ctor_set(v___x_180_, 2, v___x_178_);
lean_ctor_set(v___x_180_, 3, v___x_179_);
v___x_181_ = lean_obj_once(&l_Lean_Elab_Command_mkMacroRulesFun___closed__30, &l_Lean_Elab_Command_mkMacroRulesFun___closed__30_once, _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__30);
v___x_182_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__34));
v___x_183_ = l_Lean_addMacroScope(v_a_153_, v___x_182_, v___y_150_);
v___x_184_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__38));
v___x_185_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_185_, 0, v___x_149_);
lean_ctor_set(v___x_185_, 1, v___x_181_);
lean_ctor_set(v___x_185_, 2, v___x_183_);
lean_ctor_set(v___x_185_, 3, v___x_184_);
v___x_186_ = l_Lean_Syntax_node1(v___x_149_, v___x_158_, v___x_185_);
v___x_187_ = l_Lean_Syntax_node2(v___x_149_, v___x_175_, v___x_180_, v___x_186_);
v___x_188_ = l_Lean_Syntax_node2(v___x_149_, v___x_172_, v___x_174_, v___x_187_);
v___x_189_ = l_Lean_Syntax_node4(v___x_149_, v___x_160_, v___x_163_, v___x_169_, v___x_171_, v___x_188_);
v___x_190_ = lean_array_push(v___x_161_, v___x_189_);
v___x_191_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_191_, 0, v___x_149_);
lean_ctor_set(v___x_191_, 1, v___x_158_);
lean_ctor_set(v___x_191_, 2, v___x_190_);
v___x_192_ = l_Lean_Syntax_node1(v___x_149_, v___x_157_, v___x_191_);
v___x_193_ = l_Lean_Syntax_node2(v___x_149_, v___x_155_, v___x_156_, v___x_192_);
v_tag_194_ = 0;
struct lean_results_1 _res = {v___x_193_, v_tag_194_};
return _res;
}
}
else
{
uint8_t v_tag_199_; 
lean_dec(v___x_149_);
lean_dec(v___y_144_);
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_150_, v_tag_199_};
return _res;
}
}
else
{
uint8_t v_tag_200_; 
lean_dec(v___y_144_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_146_, v_tag_200_};
return _res;
}
}
else
{
uint8_t v_tag_201_; 
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_144_, v_tag_201_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_mkMacroRulesFun___boxed(lean_object* v_cmdName_202_, lean_object* v_k_203_, lean_object* v_alts_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_mkMacroRulesFun(v_cmdName_202_, v_k_203_, v_alts_204_, v_a_205_, v_a_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
return v_res_208_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabMacroRulesAux___closed__5(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__4));
v___x_215_ = l_String_toRawSubstring_x27(v___x_214_);
return v___x_215_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabMacroRulesAux___closed__8(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_219_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__31));
v___x_220_ = l_String_toRawSubstring_x27(v___x_219_);
return v___x_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRulesAux(lean_object* v_doc_x3f_248_, lean_object* v_attrs_x3f_249_, lean_object* v_attrKind_250_, lean_object* v_tk_251_, lean_object* v_k_252_, lean_object* v_alts_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___x_257_; lean_object* v___y_258_; uint8_t v___y_259_; 
v___x_257_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__0));
lean_inc(v_k_252_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_mkMacroRulesFun(v___x_257_, v_k_252_, v_alts_253_, v_a_254_, v_a_255_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
if (v___y_259_ == 0)
{
lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v___y_264_; lean_object* v___y_265_; lean_object* v___y_266_; lean_object* v___y_267_; lean_object* v___y_268_; lean_object* v___y_269_; lean_object* v___y_270_; lean_object* v___y_271_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___y_326_; lean_object* v_a_327_; lean_object* v___y_336_; uint8_t v___y_337_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_254_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
if (v___y_337_ == 0)
{
uint8_t v___x_338_; lean_object* v___y_340_; lean_object* v___x_352_; lean_object* v___y_371_; uint8_t v___y_372_; 
v___x_338_ = 0;
v___x_352_ = l_Lean_SourceInfo_fromRef(v___y_336_, v___x_338_);
lean_dec(v___y_336_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_254_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
if (v___y_372_ == 0)
{
lean_object* v_quotContext_x3f_373_; 
lean_dec(v___y_371_);
v_quotContext_x3f_373_ = lean_ctor_get(v_a_254_, 5);
if (!lean_is_scalar(v_quotContext_x3f_373_))
{
goto v___jp_353_;
}
else
{
lean_object* v___y_374_; uint8_t v___y_375_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v_a_255_);
v___y_374_ = _res.v0;
v___y_375_ = _res.v1;
}
lean_dec(v___y_374_);
goto v___jp_353_;
}
}
else
{
uint8_t v_tag_376_; 
lean_dec(v___x_352_);
lean_dec(v___y_258_);
lean_dec(v_k_252_);
lean_dec(v_attrKind_250_);
lean_dec(v_doc_x3f_248_);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___y_371_, v_tag_376_};
return _res;
}
v___jp_339_:
{
lean_object* v___x_341_; lean_object* v___y_342_; uint8_t v___y_343_; 
v___x_341_ = l_Lean_Parser_Command_visibility_ofAttrKind(v_attrKind_250_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v_a_254_);
v___y_342_ = _res.v0;
v___y_343_ = _res.v1;
}
if (v___y_343_ == 0)
{
lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_344_ = l_Lean_SourceInfo_fromRef(v___y_342_, v___x_338_);
lean_dec(v___y_342_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_254_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v_quotContext_x3f_347_; 
v_quotContext_x3f_347_ = lean_ctor_get(v_a_254_, 5);
if (!lean_is_scalar(v_quotContext_x3f_347_))
{
lean_object* v_val_350_; 
v_val_350_ = lean_ctor_get(v_quotContext_x3f_347_, 0);
lean_inc(v_val_350_);
v___y_323_ = v___y_340_;
v___y_324_ = v___x_341_;
v___y_325_ = v___x_344_;
v___y_326_ = v___y_345_;
v_a_327_ = v_val_350_;
goto v___jp_322_;
}
else
{
lean_object* v___y_348_; uint8_t v___y_349_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v_a_255_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
v___y_323_ = v___y_340_;
v___y_324_ = v___x_341_;
v___y_325_ = v___x_344_;
v___y_326_ = v___y_345_;
v_a_327_ = v___y_348_;
goto v___jp_322_;
}
}
else
{
uint8_t v_tag_351_; 
lean_dec(v___x_344_);
lean_dec(v___x_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_258_);
lean_dec(v_k_252_);
lean_dec(v_doc_x3f_248_);
v_tag_351_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_351_};
return _res;
}
}
else
{
lean_dec(v___x_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_258_);
lean_dec(v_k_252_);
lean_dec(v_doc_x3f_248_);
struct lean_results_1 _res = {v___y_342_, v___y_343_};
return _res;
}
}
v___jp_353_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_354_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__17));
v___x_355_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__19));
v___x_356_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__20));
lean_inc_n(v___x_352_, 2);
v___x_357_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_352_);
lean_ctor_set(v___x_357_, 1, v___x_355_);
lean_inc(v_k_252_);
v___x_358_ = l_Lean_mkIdent(v_k_252_);
v___x_359_ = l_Lean_Syntax_node2(v___x_352_, v___x_356_, v___x_357_, v___x_358_);
lean_inc(v_attrKind_250_);
v___x_360_ = l_Lean_Syntax_node2(v___x_352_, v___x_354_, v_attrKind_250_, v___x_359_);
if (!lean_is_scalar(v_attrs_x3f_249_))
{
lean_object* v_val_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_val_366_ = lean_ctor_get(v_attrs_x3f_249_, 0);
v___x_367_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__21));
v___x_368_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_val_366_);
v___x_369_ = lean_array_push(v___x_368_, v___x_360_);
v___x_370_ = l_Lean_Syntax_SepArray_ofElems(v___x_367_, v___x_369_);
lean_dec_ref(v___x_369_);
v___y_340_ = v___x_370_;
goto v___jp_339_;
}
else
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_361_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__21));
v___x_362_ = lean_unsigned_to_nat(1u);
v___x_363_ = lean_mk_empty_array_with_capacity(v___x_362_);
v___x_364_ = lean_array_push(v___x_363_, v___x_360_);
v___x_365_ = l_Lean_Syntax_SepArray_ofElems(v___x_361_, v___x_364_);
lean_dec_ref(v___x_364_);
v___y_340_ = v___x_365_;
goto v___jp_339_;
}
}
}
else
{
lean_dec(v___y_258_);
lean_dec(v_k_252_);
lean_dec(v_attrKind_250_);
lean_dec(v_doc_x3f_248_);
struct lean_results_1 _res = {v___y_336_, v___y_337_};
return _res;
}
v___jp_260_:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v_tag_321_; 
lean_inc_ref_n(v___y_266_, 2);
v___x_272_ = l_Array_append___redArg(v___y_266_, v___y_271_);
lean_dec_ref(v___y_271_);
lean_inc_n(v___y_262_, 4);
lean_inc_n(v___y_264_, 12);
v___x_273_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_273_, 0, v___y_264_);
lean_ctor_set(v___x_273_, 1, v___y_262_);
lean_ctor_set(v___x_273_, 2, v___x_272_);
v___x_274_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__1));
v___x_275_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__2));
v___x_276_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__1));
lean_inc_ref_n(v___y_269_, 2);
v___x_277_ = l_Lean_Name_mkStr4(v___y_269_, v___x_274_, v___x_275_, v___x_276_);
v___x_278_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__2));
v___x_279_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_279_, 0, v___y_264_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = l_Array_append___redArg(v___y_266_, v___y_261_);
lean_dec_ref(v___y_261_);
v___x_281_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_281_, 0, v___y_264_);
lean_ctor_set(v___x_281_, 1, v___y_262_);
lean_ctor_set(v___x_281_, 2, v___x_280_);
v___x_282_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__3));
v___x_283_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_283_, 0, v___y_264_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
v___x_284_ = l_Lean_Syntax_node3(v___y_264_, v___x_277_, v___x_279_, v___x_281_, v___x_283_);
v___x_285_ = l_Lean_Syntax_node1(v___y_264_, v___y_262_, v___x_284_);
lean_inc_ref(v___y_267_);
v___x_286_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_286_, 0, v___y_264_);
lean_ctor_set(v___x_286_, 1, v___y_267_);
v___x_287_ = lean_obj_once(&l_Lean_Elab_Command_elabMacroRulesAux___closed__5, &l_Lean_Elab_Command_elabMacroRulesAux___closed__5_once, _init_l_Lean_Elab_Command_elabMacroRulesAux___closed__5);
v___x_288_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__6));
lean_inc(v___y_270_);
lean_inc(v___y_268_);
v___x_289_ = l_Lean_addMacroScope(v___y_268_, v___x_288_, v___y_270_);
v___x_290_ = lean_box(0);
v___x_291_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_291_, 0, v___y_264_);
lean_ctor_set(v___x_291_, 1, v___x_287_);
lean_ctor_set(v___x_291_, 2, v___x_289_);
lean_ctor_set(v___x_291_, 3, v___x_290_);
v___x_292_ = 1;
v___x_293_ = l_Lean_mkIdentFrom(v_tk_251_, v_k_252_, v___x_292_);
v___x_294_ = l_Lean_Syntax_node2(v___y_264_, v___y_262_, v___x_291_, v___x_293_);
v___x_295_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__7));
v___x_296_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_296_, 0, v___y_264_);
lean_ctor_set(v___x_296_, 1, v___x_295_);
v___x_297_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__31));
v___x_298_ = lean_obj_once(&l_Lean_Elab_Command_elabMacroRulesAux___closed__8, &l_Lean_Elab_Command_elabMacroRulesAux___closed__8_once, _init_l_Lean_Elab_Command_elabMacroRulesAux___closed__8);
v___x_299_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__9));
v___x_300_ = l_Lean_addMacroScope(v___y_268_, v___x_299_, v___y_270_);
v___x_301_ = l_Lean_Name_mkStr2(v___y_269_, v___x_297_);
lean_inc(v___x_301_);
v___x_302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v___x_290_);
v___x_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_303_, 0, v___x_301_);
v___x_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
lean_ctor_set(v___x_304_, 1, v___x_290_);
v___x_305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_302_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_306_, 0, v___y_264_);
lean_ctor_set(v___x_306_, 1, v___x_298_);
lean_ctor_set(v___x_306_, 2, v___x_300_);
lean_ctor_set(v___x_306_, 3, v___x_305_);
v___x_307_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__10));
v___x_308_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_308_, 0, v___y_264_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
v___x_309_ = lean_unsigned_to_nat(9u);
v___x_310_ = lean_mk_empty_array_with_capacity(v___x_309_);
v___x_311_ = lean_array_push(v___x_310_, v___x_273_);
v___x_312_ = lean_array_push(v___x_311_, v___x_285_);
v___x_313_ = lean_array_push(v___x_312_, v___y_263_);
v___x_314_ = lean_array_push(v___x_313_, v___x_286_);
v___x_315_ = lean_array_push(v___x_314_, v___x_294_);
v___x_316_ = lean_array_push(v___x_315_, v___x_296_);
v___x_317_ = lean_array_push(v___x_316_, v___x_306_);
v___x_318_ = lean_array_push(v___x_317_, v___x_308_);
v___x_319_ = lean_array_push(v___x_318_, v___y_258_);
lean_inc(v___y_265_);
v___x_320_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_320_, 0, v___y_264_);
lean_ctor_set(v___x_320_, 1, v___y_265_);
lean_ctor_set(v___x_320_, 2, v___x_319_);
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
v___jp_322_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_328_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__0));
v___x_329_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__13));
v___x_330_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__14));
v___x_331_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_332_ = lean_obj_once(&l_Lean_Elab_Command_mkMacroRulesFun___closed__9, &l_Lean_Elab_Command_mkMacroRulesFun___closed__9_once, _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__9);
if (lean_obj_tag(v_doc_x3f_248_) == 1)
{
lean_object* v_val_333_; lean_object* v___x_334_; 
v_val_333_ = lean_ctor_get(v_doc_x3f_248_, 0);
lean_inc(v_val_333_);
lean_dec_ref_known(v_doc_x3f_248_, 1);
v___x_334_ = l_Array_mkArray1___redArg(v_val_333_);
v___y_261_ = v___y_323_;
v___y_262_ = v___x_331_;
v___y_263_ = v___y_324_;
v___y_264_ = v___y_325_;
v___y_265_ = v___x_330_;
v___y_266_ = v___x_332_;
v___y_267_ = v___x_329_;
v___y_268_ = v_a_327_;
v___y_269_ = v___x_328_;
v___y_270_ = v___y_326_;
v___y_271_ = v___x_334_;
goto v___jp_260_;
}
else
{
lean_object* v___x_335_; 
lean_dec(v_doc_x3f_248_);
v___x_335_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__15));
v___y_261_ = v___y_323_;
v___y_262_ = v___x_331_;
v___y_263_ = v___y_324_;
v___y_264_ = v___y_325_;
v___y_265_ = v___x_330_;
v___y_266_ = v___x_332_;
v___y_267_ = v___x_329_;
v___y_268_ = v_a_327_;
v___y_269_ = v___x_328_;
v___y_270_ = v___y_326_;
v___y_271_ = v___x_335_;
goto v___jp_260_;
}
}
}
else
{
uint8_t v_tag_377_; 
lean_dec(v_k_252_);
lean_dec(v_attrKind_250_);
lean_dec(v_doc_x3f_248_);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_258_, v_tag_377_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRulesAux___boxed(lean_object* v_doc_x3f_378_, lean_object* v_attrs_x3f_379_, lean_object* v_attrKind_380_, lean_object* v_tk_381_, lean_object* v_k_382_, lean_object* v_alts_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabMacroRulesAux(v_doc_x3f_378_, v_attrs_x3f_379_, v_attrKind_380_, v_tk_381_, v_k_382_, v_alts_383_, v_a_384_, v_a_385_);
v_res_387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_387_, 0, _res.v0);
}
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
lean_dec(v_tk_381_);
lean_dec(v_attrs_x3f_379_);
return v_res_387_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_388_ = lean_box(0);
v___x_389_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set(v___x_390_, 1, v___x_388_);
return v___x_390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg(){
_start:
{
lean_object* v___x_392_; uint8_t v_tag_393_; 
v___x_392_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___closed__0);
v_tag_393_ = 1;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg___boxed(lean_object* v___y_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
return v_res_395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0(lean_object* v_00_u03b1_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___boxed(lean_object* v_00_u03b1_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0(v_00_u03b1_402_, v___y_403_, v___y_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0(lean_object* v___y_407_, uint8_t v_isExporting_408_, lean_object* v_a_x3f_409_){
_start:
{
lean_object* v___x_411_; lean_object* v_env_412_; lean_object* v_messages_413_; lean_object* v_scopes_414_; lean_object* v_usedQuotCtxts_415_; lean_object* v_nextMacroScope_416_; lean_object* v_maxRecDepth_417_; lean_object* v_ngen_418_; lean_object* v_auxDeclNGen_419_; lean_object* v_infoState_420_; lean_object* v_traceState_421_; lean_object* v_snapshotTasks_422_; lean_object* v_prevLinterStates_423_; lean_object* v_codeQualityEntryTasks_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_435_; 
v___x_411_ = lean_st_ref_take(v___y_407_);
v_env_412_ = lean_ctor_get(v___x_411_, 0);
v_messages_413_ = lean_ctor_get(v___x_411_, 1);
v_scopes_414_ = lean_ctor_get(v___x_411_, 2);
v_usedQuotCtxts_415_ = lean_ctor_get(v___x_411_, 3);
v_nextMacroScope_416_ = lean_ctor_get(v___x_411_, 4);
v_maxRecDepth_417_ = lean_ctor_get(v___x_411_, 5);
v_ngen_418_ = lean_ctor_get(v___x_411_, 6);
v_auxDeclNGen_419_ = lean_ctor_get(v___x_411_, 7);
v_infoState_420_ = lean_ctor_get(v___x_411_, 8);
v_traceState_421_ = lean_ctor_get(v___x_411_, 9);
v_snapshotTasks_422_ = lean_ctor_get(v___x_411_, 10);
v_prevLinterStates_423_ = lean_ctor_get(v___x_411_, 11);
v_codeQualityEntryTasks_424_ = lean_ctor_get(v___x_411_, 12);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_435_ == 0)
{
v___x_426_ = v___x_411_;
v_isShared_427_ = v_isSharedCheck_435_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_codeQualityEntryTasks_424_);
lean_inc(v_prevLinterStates_423_);
lean_inc(v_snapshotTasks_422_);
lean_inc(v_traceState_421_);
lean_inc(v_infoState_420_);
lean_inc(v_auxDeclNGen_419_);
lean_inc(v_ngen_418_);
lean_inc(v_maxRecDepth_417_);
lean_inc(v_nextMacroScope_416_);
lean_inc(v_usedQuotCtxts_415_);
lean_inc(v_scopes_414_);
lean_inc(v_messages_413_);
lean_inc(v_env_412_);
lean_dec(v___x_411_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_435_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_431_; 
v___x_428_ = lean_box(0);
v___x_429_ = l_Lean_Environment_setExporting(v_env_412_, v_isExporting_408_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v___x_429_);
v___x_431_ = v___x_426_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_messages_413_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v_scopes_414_);
lean_ctor_set(v_reuseFailAlloc_434_, 3, v_usedQuotCtxts_415_);
lean_ctor_set(v_reuseFailAlloc_434_, 4, v_nextMacroScope_416_);
lean_ctor_set(v_reuseFailAlloc_434_, 5, v_maxRecDepth_417_);
lean_ctor_set(v_reuseFailAlloc_434_, 6, v_ngen_418_);
lean_ctor_set(v_reuseFailAlloc_434_, 7, v_auxDeclNGen_419_);
lean_ctor_set(v_reuseFailAlloc_434_, 8, v_infoState_420_);
lean_ctor_set(v_reuseFailAlloc_434_, 9, v_traceState_421_);
lean_ctor_set(v_reuseFailAlloc_434_, 10, v_snapshotTasks_422_);
lean_ctor_set(v_reuseFailAlloc_434_, 11, v_prevLinterStates_423_);
lean_ctor_set(v_reuseFailAlloc_434_, 12, v_codeQualityEntryTasks_424_);
v___x_431_ = v_reuseFailAlloc_434_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_432_; uint8_t v_tag_433_; 
v___x_432_ = lean_st_ref_put(v___y_407_, v___x_431_);
v_tag_433_ = 0;
struct lean_results_1 _res = {v___x_428_, v_tag_433_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0___boxed(lean_object* v___y_436_, lean_object* v_isExporting_437_, lean_object* v_a_x3f_438_, lean_object* v___y_439_){
_start:
{
uint8_t v_isExporting_boxed_440_; lean_object* v_res_441_; 
v_isExporting_boxed_440_ = lean_unbox(v_isExporting_437_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0(v___y_436_, v_isExporting_boxed_440_, v_a_x3f_438_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v_a_x3f_438_);
lean_dec(v___y_436_);
return v_res_441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(lean_object* v_x_442_, uint8_t v_isExporting_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v___x_447_; lean_object* v_env_448_; lean_object* v___x_449_; uint8_t v_isModule_450_; 
v___x_447_ = lean_st_ref_get(v___y_445_);
v_env_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc_ref(v_env_448_);
lean_dec(v___x_447_);
v___x_449_ = l_Lean_Environment_header(v_env_448_);
v_isModule_450_ = lean_ctor_get_uint8(v___x_449_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_449_);
if (v_isModule_450_ == 0)
{
lean_object* v___x_451_; 
lean_dec_ref(v_env_448_);
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
v___x_451_ = lean_apply_3(v_x_442_, v___y_444_, v___y_445_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_451_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_451_);
lean_dec_ref(v___x_451_);
return _res;
}
else
{
uint8_t v_isExporting_452_; 
v_isExporting_452_ = lean_ctor_get_uint8(v_env_448_, sizeof(void*)*13);
lean_dec_ref(v_env_448_);
if (v_isExporting_443_ == 0)
{
if (v_isExporting_452_ == 0)
{
lean_object* v___x_494_; 
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
v___x_494_ = lean_apply_3(v_x_442_, v___y_444_, v___y_445_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_494_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_494_);
lean_dec_ref(v___x_494_);
return _res;
}
else
{
goto v___jp_453_;
}
}
else
{
if (v_isExporting_452_ == 0)
{
goto v___jp_453_;
}
else
{
lean_object* v___x_495_; 
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
v___x_495_ = lean_apply_3(v_x_442_, v___y_444_, v___y_445_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_495_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_495_);
lean_dec_ref(v___x_495_);
return _res;
}
}
v___jp_453_:
{
lean_object* v___x_454_; lean_object* v_env_455_; lean_object* v_messages_456_; lean_object* v_scopes_457_; lean_object* v_usedQuotCtxts_458_; lean_object* v_nextMacroScope_459_; lean_object* v_maxRecDepth_460_; lean_object* v_ngen_461_; lean_object* v_auxDeclNGen_462_; lean_object* v_infoState_463_; lean_object* v_traceState_464_; lean_object* v_snapshotTasks_465_; lean_object* v_prevLinterStates_466_; lean_object* v_codeQualityEntryTasks_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_493_; 
v___x_454_ = lean_st_ref_take(v___y_445_);
v_env_455_ = lean_ctor_get(v___x_454_, 0);
v_messages_456_ = lean_ctor_get(v___x_454_, 1);
v_scopes_457_ = lean_ctor_get(v___x_454_, 2);
v_usedQuotCtxts_458_ = lean_ctor_get(v___x_454_, 3);
v_nextMacroScope_459_ = lean_ctor_get(v___x_454_, 4);
v_maxRecDepth_460_ = lean_ctor_get(v___x_454_, 5);
v_ngen_461_ = lean_ctor_get(v___x_454_, 6);
v_auxDeclNGen_462_ = lean_ctor_get(v___x_454_, 7);
v_infoState_463_ = lean_ctor_get(v___x_454_, 8);
v_traceState_464_ = lean_ctor_get(v___x_454_, 9);
v_snapshotTasks_465_ = lean_ctor_get(v___x_454_, 10);
v_prevLinterStates_466_ = lean_ctor_get(v___x_454_, 11);
v_codeQualityEntryTasks_467_ = lean_ctor_get(v___x_454_, 12);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_493_ == 0)
{
v___x_469_ = v___x_454_;
v_isShared_470_ = v_isSharedCheck_493_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_codeQualityEntryTasks_467_);
lean_inc(v_prevLinterStates_466_);
lean_inc(v_snapshotTasks_465_);
lean_inc(v_traceState_464_);
lean_inc(v_infoState_463_);
lean_inc(v_auxDeclNGen_462_);
lean_inc(v_ngen_461_);
lean_inc(v_maxRecDepth_460_);
lean_inc(v_nextMacroScope_459_);
lean_inc(v_usedQuotCtxts_458_);
lean_inc(v_scopes_457_);
lean_inc(v_messages_456_);
lean_inc(v_env_455_);
lean_dec(v___x_454_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_493_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_471_ = l_Lean_Environment_setExporting(v_env_455_, v_isExporting_443_);
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 0, v___x_471_);
v___x_473_ = v___x_469_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_471_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_messages_456_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_scopes_457_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v_usedQuotCtxts_458_);
lean_ctor_set(v_reuseFailAlloc_492_, 4, v_nextMacroScope_459_);
lean_ctor_set(v_reuseFailAlloc_492_, 5, v_maxRecDepth_460_);
lean_ctor_set(v_reuseFailAlloc_492_, 6, v_ngen_461_);
lean_ctor_set(v_reuseFailAlloc_492_, 7, v_auxDeclNGen_462_);
lean_ctor_set(v_reuseFailAlloc_492_, 8, v_infoState_463_);
lean_ctor_set(v_reuseFailAlloc_492_, 9, v_traceState_464_);
lean_ctor_set(v_reuseFailAlloc_492_, 10, v_snapshotTasks_465_);
lean_ctor_set(v_reuseFailAlloc_492_, 11, v_prevLinterStates_466_);
lean_ctor_set(v_reuseFailAlloc_492_, 12, v_codeQualityEntryTasks_467_);
v___x_473_ = v_reuseFailAlloc_492_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
lean_object* v___x_474_; lean_object* v_r_475_; 
v___x_474_ = lean_st_ref_put(v___y_445_, v___x_473_);
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
v_r_475_ = lean_apply_3(v_x_442_, v___y_444_, v___y_445_, lean_box(0));
if (lean_ptr_tag(v_r_475_) == 0)
{
lean_object* v_a_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_486_; 
v_a_476_ = lean_ctor_get(v_r_475_, 0);
v_isSharedCheck_486_ = !lean_is_exclusive(v_r_475_);
if (v_isSharedCheck_486_ == 0)
{
v___x_478_ = v_r_475_;
v_isShared_479_ = v_isSharedCheck_486_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_a_476_);
lean_dec(v_r_475_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_486_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
lean_inc(v_a_476_);
if (v_isShared_479_ == 0)
{
lean_ctor_set_tag(v___x_478_, 1);
v___x_481_ = v___x_478_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_a_476_);
v___x_481_ = v_reuseFailAlloc_485_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
lean_object* v___y_482_; uint8_t v___y_483_; uint8_t v_tag_484_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0(v___y_445_, v_isExporting_452_, v___x_481_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
lean_dec_ref(v___x_481_);
lean_dec(v___y_482_);
v_tag_484_ = 0;
struct lean_results_1 _res = {v_a_476_, v_tag_484_};
return _res;
}
}
}
else
{
lean_object* v_a_487_; lean_object* v___x_488_; lean_object* v___y_489_; uint8_t v___y_490_; uint8_t v_tag_491_; 
v_a_487_ = lean_ctor_get(v_r_475_, 0);
lean_inc(v_a_487_);
lean_dec_ref_known(v_r_475_, 1);
v___x_488_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___lam__0(v___y_445_, v_isExporting_452_, v___x_488_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
lean_dec(v___y_489_);
v_tag_491_ = 1;
struct lean_results_1 _res = {v_a_487_, v_tag_491_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg___boxed(lean_object* v_x_496_, lean_object* v_isExporting_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
uint8_t v_isExporting_boxed_501_; lean_object* v_res_502_; 
v_isExporting_boxed_501_ = lean_unbox(v_isExporting_497_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v_x_496_, v_isExporting_boxed_501_, v___y_498_, v___y_499_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1(lean_object* v_00_u03b1_503_, lean_object* v_x_504_, uint8_t v_isExporting_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v_x_504_, v_isExporting_505_, v___y_506_, v___y_507_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___boxed(lean_object* v_00_u03b1_511_, lean_object* v_x_512_, lean_object* v_isExporting_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
uint8_t v_isExporting_boxed_517_; lean_object* v_res_518_; 
v_isExporting_boxed_517_ = lean_unbox(v_isExporting_513_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1(v_00_u03b1_511_, v_x_512_, v_isExporting_boxed_517_, v___y_514_, v___y_515_);
v_res_518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_518_, 0, _res.v0);
}
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules___lam__0(lean_object* v___x_519_, lean_object* v___x_520_, lean_object* v_doc_x3f_521_, lean_object* v_attrs_x3f_522_, lean_object* v_attrKind_523_, lean_object* v_tk_524_, lean_object* v_alts_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
lean_object* v___y_529_; uint8_t v___y_530_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_526_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v_fileName_531_; lean_object* v_fileMap_532_; lean_object* v_currRecDepth_533_; lean_object* v_cmdPos_534_; lean_object* v_macroStack_535_; lean_object* v_quotContext_x3f_536_; lean_object* v_currMacroScope_537_; lean_object* v_snap_x3f_538_; lean_object* v_cancelTk_x3f_539_; uint8_t v_suppressElabErrors_540_; uint8_t v_checkDeprecated_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_558_; 
v_fileName_531_ = lean_ctor_get(v___y_526_, 0);
v_fileMap_532_ = lean_ctor_get(v___y_526_, 1);
v_currRecDepth_533_ = lean_ctor_get(v___y_526_, 2);
v_cmdPos_534_ = lean_ctor_get(v___y_526_, 3);
v_macroStack_535_ = lean_ctor_get(v___y_526_, 4);
v_quotContext_x3f_536_ = lean_ctor_get(v___y_526_, 5);
v_currMacroScope_537_ = lean_ctor_get(v___y_526_, 6);
v_snap_x3f_538_ = lean_ctor_get(v___y_526_, 8);
v_cancelTk_x3f_539_ = lean_ctor_get(v___y_526_, 9);
v_suppressElabErrors_540_ = lean_ctor_get_uint8(v___y_526_, sizeof(void*)*10);
v_checkDeprecated_541_ = lean_ctor_get_uint8(v___y_526_, sizeof(void*)*10 + 1);
v_isSharedCheck_558_ = !lean_is_exclusive(v___y_526_);
if (v_isSharedCheck_558_ == 0)
{
lean_object* v_unused_559_; 
v_unused_559_ = lean_ctor_get(v___y_526_, 7);
lean_dec(v_unused_559_);
v___x_543_ = v___y_526_;
v_isShared_544_ = v_isSharedCheck_558_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_cancelTk_x3f_539_);
lean_inc(v_snap_x3f_538_);
lean_inc(v_currMacroScope_537_);
lean_inc(v_quotContext_x3f_536_);
lean_inc(v_macroStack_535_);
lean_inc(v_cmdPos_534_);
lean_inc(v_currRecDepth_533_);
lean_inc(v_fileMap_532_);
lean_inc(v_fileName_531_);
lean_dec(v___y_526_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_558_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v_ref_545_; lean_object* v___x_547_; 
v_ref_545_ = l_Lean_replaceRef(v___x_519_, v___y_529_);
lean_dec(v___y_529_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 7, v_ref_545_);
v___x_547_ = v___x_543_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_fileName_531_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v_fileMap_532_);
lean_ctor_set(v_reuseFailAlloc_557_, 2, v_currRecDepth_533_);
lean_ctor_set(v_reuseFailAlloc_557_, 3, v_cmdPos_534_);
lean_ctor_set(v_reuseFailAlloc_557_, 4, v_macroStack_535_);
lean_ctor_set(v_reuseFailAlloc_557_, 5, v_quotContext_x3f_536_);
lean_ctor_set(v_reuseFailAlloc_557_, 6, v_currMacroScope_537_);
lean_ctor_set(v_reuseFailAlloc_557_, 7, v_ref_545_);
lean_ctor_set(v_reuseFailAlloc_557_, 8, v_snap_x3f_538_);
lean_ctor_set(v_reuseFailAlloc_557_, 9, v_cancelTk_x3f_539_);
lean_ctor_set_uint8(v_reuseFailAlloc_557_, sizeof(void*)*10, v_suppressElabErrors_540_);
lean_ctor_set_uint8(v_reuseFailAlloc_557_, sizeof(void*)*10 + 1, v_checkDeprecated_541_);
v___x_547_ = v_reuseFailAlloc_557_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___y_548_; uint8_t v___y_549_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_resolveSyntaxKind(v___x_520_, v___x_547_, v___y_527_);
v___y_548_ = _res.v0;
v___y_549_ = _res.v1;
}
if (v___y_549_ == 0)
{
lean_object* v___y_550_; uint8_t v___y_551_; 
lean_inc(v___y_548_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabMacroRulesAux(v_doc_x3f_521_, v_attrs_x3f_522_, v_attrKind_523_, v_tk_524_, v___y_548_, v_alts_525_, v___x_547_, v___y_527_);
v___y_550_ = _res.v0;
v___y_551_ = _res.v1;
}
lean_dec_ref(v___x_547_);
if (v___y_551_ == 0)
{
lean_object* v___x_552_; lean_object* v___x_553_; uint8_t v_tag_554_; 
v___x_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_552_, 0, v___y_548_);
v___x_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
lean_ctor_set(v___x_553_, 1, v___y_550_);
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
else
{
uint8_t v_tag_555_; 
lean_dec(v___y_548_);
v_tag_555_ = 1;
struct lean_results_1 _res = {v___y_550_, v_tag_555_};
return _res;
}
}
else
{
uint8_t v_tag_556_; 
lean_dec_ref(v___x_547_);
lean_dec_ref(v_alts_525_);
lean_dec(v_attrKind_523_);
lean_dec(v_doc_x3f_521_);
v_tag_556_ = 1;
struct lean_results_1 _res = {v___y_548_, v_tag_556_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_560_; 
lean_dec_ref(v___y_526_);
lean_dec_ref(v_alts_525_);
lean_dec(v_attrKind_523_);
lean_dec(v_doc_x3f_521_);
lean_dec(v___x_520_);
v_tag_560_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_560_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___lam__0___boxed(lean_object* v___x_561_, lean_object* v___x_562_, lean_object* v_doc_x3f_563_, lean_object* v_attrs_x3f_564_, lean_object* v_attrKind_565_, lean_object* v_tk_566_, lean_object* v_alts_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabMacroRules___lam__0(v___x_561_, v___x_562_, v_doc_x3f_563_, v_attrs_x3f_564_, v_attrKind_565_, v_tk_566_, v_alts_567_, v___y_568_, v___y_569_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec(v___y_569_);
lean_dec(v_tk_566_);
lean_dec(v_attrs_x3f_564_);
lean_dec(v___x_561_);
return v_res_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules___lam__5(lean_object* v___x_575_, lean_object* v___x_576_, lean_object* v_attrKind_577_, lean_object* v___x_578_, lean_object* v___x_579_, lean_object* v_attrs_x3f_580_, lean_object* v___x_581_, lean_object* v___x_582_, lean_object* v___x_583_, lean_object* v_doc_x3f_584_, lean_object* v_kind_x3f_585_, lean_object* v_alts_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v___y_590_; uint8_t v___y_591_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_587_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
uint8_t v___x_592_; lean_object* v___x_593_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_609_; lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_652_; uint8_t v___y_653_; 
v___x_592_ = 0;
v___x_593_ = l_Lean_SourceInfo_fromRef(v___y_590_, v___x_592_);
lean_dec(v___y_590_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_587_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
lean_object* v_quotContext_x3f_654_; 
lean_dec(v___y_652_);
v_quotContext_x3f_654_ = lean_ctor_get(v___y_587_, 5);
if (!lean_is_scalar(v_quotContext_x3f_654_))
{
goto v___jp_646_;
}
else
{
lean_object* v___y_655_; uint8_t v___y_656_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v___y_588_);
v___y_655_ = _res.v0;
v___y_656_ = _res.v1;
}
lean_dec(v___y_655_);
goto v___jp_646_;
}
}
else
{
uint8_t v_tag_657_; 
lean_dec(v___x_593_);
lean_dec(v_kind_x3f_585_);
lean_dec(v_doc_x3f_584_);
lean_dec_ref(v___x_583_);
lean_dec_ref(v___x_582_);
lean_dec_ref(v___x_581_);
lean_dec_ref(v___x_578_);
lean_dec(v_attrKind_577_);
lean_dec(v___x_576_);
lean_dec(v___x_575_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_657_};
return _res;
}
v___jp_594_:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v_tag_607_; 
lean_inc_ref_n(v___y_597_, 2);
v___x_601_ = l_Array_append___redArg(v___y_597_, v___y_600_);
lean_dec_ref(v___y_600_);
lean_inc_n(v___y_599_, 2);
lean_inc_n(v___x_593_, 3);
v___x_602_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_602_, 0, v___x_593_);
lean_ctor_set(v___x_602_, 1, v___y_599_);
lean_ctor_set(v___x_602_, 2, v___x_601_);
v___x_603_ = l_Array_append___redArg(v___y_597_, v_alts_586_);
v___x_604_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_604_, 0, v___x_593_);
lean_ctor_set(v___x_604_, 1, v___y_599_);
lean_ctor_set(v___x_604_, 2, v___x_603_);
v___x_605_ = l_Lean_Syntax_node1(v___x_593_, v___x_575_, v___x_604_);
v___x_606_ = l_Lean_Syntax_node6(v___x_593_, v___x_576_, v___y_596_, v___y_595_, v_attrKind_577_, v___y_598_, v___x_602_, v___x_605_);
v_tag_607_ = 0;
struct lean_results_1 _res = {v___x_606_, v_tag_607_};
return _res;
}
v___jp_608_:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
lean_inc_ref(v___y_610_);
v___x_613_ = l_Array_append___redArg(v___y_610_, v___y_612_);
lean_dec_ref(v___y_612_);
lean_inc(v___y_611_);
lean_inc_n(v___x_593_, 2);
v___x_614_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_614_, 0, v___x_593_);
lean_ctor_set(v___x_614_, 1, v___y_611_);
lean_ctor_set(v___x_614_, 2, v___x_613_);
v___x_615_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_593_);
lean_ctor_set(v___x_615_, 1, v___x_578_);
if (!lean_is_scalar(v_kind_x3f_585_))
{
lean_object* v_val_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v_val_617_ = lean_ctor_get(v_kind_x3f_585_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v_kind_x3f_585_, 1);
v___x_618_ = l_Lean_mkIdent(v_val_617_);
v___x_619_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__5___closed__0));
lean_inc_n(v___x_593_, 4);
v___x_620_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_593_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v___x_621_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__5___closed__1));
v___x_622_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_593_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
v___x_623_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__10));
v___x_624_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_593_);
lean_ctor_set(v___x_624_, 1, v___x_623_);
v___x_625_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__5___closed__2));
v___x_626_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_593_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
v___x_627_ = l_Array_mkArray5___redArg(v___x_620_, v___x_622_, v___x_624_, v___x_618_, v___x_626_);
v___y_595_ = v___x_614_;
v___y_596_ = v___y_609_;
v___y_597_ = v___y_610_;
v___y_598_ = v___x_615_;
v___y_599_ = v___y_611_;
v___y_600_ = v___x_627_;
goto v___jp_594_;
}
else
{
lean_object* v___x_616_; 
v___x_616_ = lean_mk_empty_array_with_capacity(v___x_579_);
v___y_595_ = v___x_614_;
v___y_596_ = v___y_609_;
v___y_597_ = v___y_610_;
v___y_598_ = v___x_615_;
v___y_599_ = v___y_611_;
v___y_600_ = v___x_616_;
goto v___jp_594_;
}
}
v___jp_628_:
{
lean_object* v___x_632_; lean_object* v___x_633_; 
lean_inc_ref(v___y_629_);
v___x_632_ = l_Array_append___redArg(v___y_629_, v___y_631_);
lean_dec_ref(v___y_631_);
lean_inc(v___y_630_);
lean_inc(v___x_593_);
v___x_633_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_633_, 0, v___x_593_);
lean_ctor_set(v___x_633_, 1, v___y_630_);
lean_ctor_set(v___x_633_, 2, v___x_632_);
if (lean_obj_tag(v_attrs_x3f_580_) == 1)
{
lean_object* v_val_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
v_val_634_ = lean_ctor_get(v_attrs_x3f_580_, 0);
v___x_635_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__1));
v___x_636_ = l_Lean_Name_mkStr4(v___x_581_, v___x_582_, v___x_583_, v___x_635_);
v___x_637_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__2));
lean_inc_n(v___x_593_, 4);
v___x_638_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_593_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
lean_inc_ref(v___y_629_);
v___x_639_ = l_Array_append___redArg(v___y_629_, v_val_634_);
lean_inc(v___y_630_);
v___x_640_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_640_, 0, v___x_593_);
lean_ctor_set(v___x_640_, 1, v___y_630_);
lean_ctor_set(v___x_640_, 2, v___x_639_);
v___x_641_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__3));
v___x_642_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_642_, 0, v___x_593_);
lean_ctor_set(v___x_642_, 1, v___x_641_);
v___x_643_ = l_Lean_Syntax_node3(v___x_593_, v___x_636_, v___x_638_, v___x_640_, v___x_642_);
v___x_644_ = l_Array_mkArray1___redArg(v___x_643_);
v___y_609_ = v___x_633_;
v___y_610_ = v___y_629_;
v___y_611_ = v___y_630_;
v___y_612_ = v___x_644_;
goto v___jp_608_;
}
else
{
lean_object* v___x_645_; 
lean_dec_ref(v___x_583_);
lean_dec_ref(v___x_582_);
lean_dec_ref(v___x_581_);
v___x_645_ = lean_mk_empty_array_with_capacity(v___x_579_);
v___y_609_ = v___x_633_;
v___y_610_ = v___y_629_;
v___y_611_ = v___y_630_;
v___y_612_ = v___x_645_;
goto v___jp_608_;
}
}
v___jp_646_:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_648_ = lean_obj_once(&l_Lean_Elab_Command_mkMacroRulesFun___closed__9, &l_Lean_Elab_Command_mkMacroRulesFun___closed__9_once, _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__9);
if (lean_obj_tag(v_doc_x3f_584_) == 1)
{
lean_object* v_val_649_; lean_object* v___x_650_; 
v_val_649_ = lean_ctor_get(v_doc_x3f_584_, 0);
lean_inc(v_val_649_);
lean_dec_ref_known(v_doc_x3f_584_, 1);
v___x_650_ = l_Array_mkArray1___redArg(v_val_649_);
v___y_629_ = v___x_648_;
v___y_630_ = v___x_647_;
v___y_631_ = v___x_650_;
goto v___jp_628_;
}
else
{
lean_object* v___x_651_; 
lean_dec(v_doc_x3f_584_);
v___x_651_ = lean_mk_empty_array_with_capacity(v___x_579_);
v___y_629_ = v___x_648_;
v___y_630_ = v___x_647_;
v___y_631_ = v___x_651_;
goto v___jp_628_;
}
}
}
else
{
uint8_t v_tag_658_; 
lean_dec(v_kind_x3f_585_);
lean_dec(v_doc_x3f_584_);
lean_dec_ref(v___x_583_);
lean_dec_ref(v___x_582_);
lean_dec_ref(v___x_581_);
lean_dec_ref(v___x_578_);
lean_dec(v_attrKind_577_);
lean_dec(v___x_576_);
lean_dec(v___x_575_);
v_tag_658_ = 1;
struct lean_results_1 _res = {v___y_590_, v_tag_658_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___lam__5___boxed(lean_object* v___x_659_, lean_object* v___x_660_, lean_object* v_attrKind_661_, lean_object* v___x_662_, lean_object* v___x_663_, lean_object* v_attrs_x3f_664_, lean_object* v___x_665_, lean_object* v___x_666_, lean_object* v___x_667_, lean_object* v_doc_x3f_668_, lean_object* v_kind_x3f_669_, lean_object* v_alts_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabMacroRules___lam__5(v___x_659_, v___x_660_, v_attrKind_661_, v___x_662_, v___x_663_, v_attrs_x3f_664_, v___x_665_, v___x_666_, v___x_667_, v_doc_x3f_668_, v_kind_x3f_669_, v_alts_670_, v___y_671_, v___y_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec_ref(v_alts_670_);
lean_dec(v_attrs_x3f_664_);
lean_dec(v___x_663_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules___lam__1(lean_object* v_stx_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v___x_729_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; lean_object* v___y_736_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; 
v___x_725_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__0));
v___x_726_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__1));
v___x_727_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__0));
v___x_728_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0));
lean_inc(v_stx_721_);
v___x_729_ = l_Lean_Syntax_isOfKind(v_stx_721_, v___x_728_);
if (v___x_729_ == 0)
{
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___x_799_; lean_object* v___y_801_; lean_object* v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v_a_814_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; uint8_t v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v_a_836_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; uint8_t v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; uint8_t v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v_attrs_x3f_906_; lean_object* v_doc_x3f_1117_; lean_object* v___y_1118_; lean_object* v___y_1119_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v___x_799_ = lean_unsigned_to_nat(0u);
v___x_1135_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_799_);
v___x_1136_ = l_Lean_Syntax_isNone(v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; uint8_t v___x_1138_; 
v___x_1137_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1135_);
v___x_1138_ = l_Lean_Syntax_matchesNull(v___x_1135_, v___x_1137_);
if (v___x_1138_ == 0)
{
lean_dec(v___x_1135_);
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v_doc_x3f_1141_; lean_object* v___x_1142_; uint8_t v___x_1143_; 
v_doc_x3f_1141_ = l_Lean_Syntax_getArg(v___x_1135_, v___x_799_);
lean_dec(v___x_1135_);
v___x_1142_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__15));
lean_inc(v_doc_x3f_1141_);
v___x_1143_ = l_Lean_Syntax_isOfKind(v_doc_x3f_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
lean_dec(v_doc_x3f_1141_);
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1146_, 0, v_doc_x3f_1141_);
v_doc_x3f_1117_ = v___x_1146_;
v___y_1118_ = v___y_722_;
v___y_1119_ = v___y_723_;
goto v___jp_1116_;
}
}
}
else
{
lean_object* v___x_1147_; 
lean_dec(v___x_1135_);
v___x_1147_ = lean_box(0);
v_doc_x3f_1117_ = v___x_1147_;
v___y_1118_ = v___y_722_;
v___y_1119_ = v___y_723_;
goto v___jp_1116_;
}
v___jp_800_:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_815_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__13));
v___x_816_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__14));
v___x_817_ = lean_obj_once(&l_Lean_Elab_Command_mkMacroRulesFun___closed__9, &l_Lean_Elab_Command_mkMacroRulesFun___closed__9_once, _init_l_Lean_Elab_Command_mkMacroRulesFun___closed__9);
if (lean_obj_tag(v___y_804_) == 1)
{
lean_object* v_val_818_; lean_object* v___x_819_; 
v_val_818_ = lean_ctor_get(v___y_804_, 0);
lean_inc(v_val_818_);
lean_dec_ref_known(v___y_804_, 1);
v___x_819_ = l_Array_mkArray1___redArg(v_val_818_);
v___y_731_ = v___x_815_;
v___y_732_ = v___y_801_;
v___y_733_ = v___y_802_;
v___y_734_ = v___y_803_;
v___y_735_ = v_a_814_;
v___y_736_ = v___y_805_;
v___y_737_ = v___x_816_;
v___y_738_ = v___x_817_;
v___y_739_ = v___y_806_;
v___y_740_ = v___y_807_;
v___y_741_ = v___y_808_;
v___y_742_ = v___y_809_;
v___y_743_ = v___y_810_;
v___y_744_ = v___y_811_;
v___y_745_ = v___y_812_;
v___y_746_ = v___y_813_;
v___y_747_ = v___x_819_;
goto v___jp_730_;
}
else
{
lean_object* v___x_820_; 
lean_dec(v___y_804_);
v___x_820_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__15));
v___y_731_ = v___x_815_;
v___y_732_ = v___y_801_;
v___y_733_ = v___y_802_;
v___y_734_ = v___y_803_;
v___y_735_ = v_a_814_;
v___y_736_ = v___y_805_;
v___y_737_ = v___x_816_;
v___y_738_ = v___x_817_;
v___y_739_ = v___y_806_;
v___y_740_ = v___y_807_;
v___y_741_ = v___y_808_;
v___y_742_ = v___y_809_;
v___y_743_ = v___y_810_;
v___y_744_ = v___y_811_;
v___y_745_ = v___y_812_;
v___y_746_ = v___y_813_;
v___y_747_ = v___x_820_;
goto v___jp_730_;
}
}
v___jp_821_:
{
lean_object* v___y_837_; uint8_t v___y_838_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_831_);
v___y_837_ = _res.v0;
v___y_838_ = _res.v1;
}
if (v___y_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
v___x_839_ = l_Lean_SourceInfo_fromRef(v___y_837_, v___y_827_);
lean_dec(v___y_837_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___y_831_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
lean_dec_ref(v___y_831_);
if (v___y_841_ == 0)
{
if (!lean_is_scalar(v___y_830_))
{
lean_object* v_val_844_; 
v_val_844_ = lean_ctor_get(v___y_830_, 0);
lean_inc(v_val_844_);
v___y_801_ = v___y_822_;
v___y_802_ = v___y_823_;
v___y_803_ = v___y_840_;
v___y_804_ = v___y_824_;
v___y_805_ = v___y_825_;
v___y_806_ = v___y_828_;
v___y_807_ = v___x_839_;
v___y_808_ = v___y_829_;
v___y_809_ = v_a_836_;
v___y_810_ = v___y_832_;
v___y_811_ = v___y_833_;
v___y_812_ = v___y_834_;
v___y_813_ = v___y_835_;
v_a_814_ = v_val_844_;
goto v___jp_800_;
}
else
{
lean_object* v___y_842_; uint8_t v___y_843_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v___y_826_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
v___y_801_ = v___y_822_;
v___y_802_ = v___y_823_;
v___y_803_ = v___y_840_;
v___y_804_ = v___y_824_;
v___y_805_ = v___y_825_;
v___y_806_ = v___y_828_;
v___y_807_ = v___x_839_;
v___y_808_ = v___y_829_;
v___y_809_ = v_a_836_;
v___y_810_ = v___y_832_;
v___y_811_ = v___y_833_;
v___y_812_ = v___y_834_;
v___y_813_ = v___y_835_;
v_a_814_ = v___y_842_;
goto v___jp_800_;
}
}
else
{
uint8_t v_tag_845_; 
lean_dec(v___x_839_);
lean_dec(v_a_836_);
lean_dec(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_825_);
lean_dec(v___y_824_);
lean_dec(v___y_823_);
lean_dec(v___y_822_);
v_tag_845_ = 1;
struct lean_results_1 _res = {v___y_840_, v_tag_845_};
return _res;
}
}
else
{
uint8_t v_tag_846_; 
lean_dec(v_a_836_);
lean_dec(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_825_);
lean_dec(v___y_824_);
lean_dec(v___y_823_);
lean_dec(v___y_822_);
v_tag_846_ = 1;
struct lean_results_1 _res = {v___y_837_, v_tag_846_};
return _res;
}
}
v___jp_847_:
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v___x_861_ = l_Lean_Parser_Command_visibility_ofAttrKind(v___y_848_);
v___x_862_ = l_Lean_TSyntax_getId(v___y_849_);
lean_inc(v___x_862_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_resolveSyntaxKind(v___x_862_, v___y_856_, v___y_852_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v___x_865_; 
v___x_865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_865_, 0, v___y_863_);
v___y_822_ = v___y_849_;
v___y_823_ = v___y_850_;
v___y_824_ = v___y_851_;
v___y_825_ = v___y_860_;
v___y_826_ = v___y_852_;
v___y_827_ = v___y_853_;
v___y_828_ = v___x_862_;
v___y_829_ = v___y_854_;
v___y_830_ = v___y_855_;
v___y_831_ = v___y_856_;
v___y_832_ = v___y_857_;
v___y_833_ = v___y_858_;
v___y_834_ = v___x_861_;
v___y_835_ = v___y_859_;
v_a_836_ = v___x_865_;
goto v___jp_821_;
}
else
{
uint8_t v___x_866_; 
v___x_866_ = l_Lean_Exception_isInterrupt(v___y_863_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
lean_dec(v___y_863_);
v___x_867_ = lean_box(0);
v___y_822_ = v___y_849_;
v___y_823_ = v___y_850_;
v___y_824_ = v___y_851_;
v___y_825_ = v___y_860_;
v___y_826_ = v___y_852_;
v___y_827_ = v___y_853_;
v___y_828_ = v___x_862_;
v___y_829_ = v___y_854_;
v___y_830_ = v___y_855_;
v___y_831_ = v___y_856_;
v___y_832_ = v___y_857_;
v___y_833_ = v___y_858_;
v___y_834_ = v___x_861_;
v___y_835_ = v___y_859_;
v_a_836_ = v___x_867_;
goto v___jp_821_;
}
else
{
uint8_t v_tag_868_; 
lean_dec(v___x_862_);
lean_dec(v___x_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_854_);
lean_dec(v___y_851_);
lean_dec(v___y_850_);
lean_dec(v___y_849_);
v_tag_868_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_868_};
return _res;
}
}
}
v___jp_869_:
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_885_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__16));
lean_inc_ref(v___y_881_);
v___x_886_ = l_Lean_Name_mkStr4(v___x_725_, v___x_726_, v___y_881_, v___x_885_);
v___x_887_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__19));
v___x_888_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__20));
lean_inc_n(v___y_878_, 2);
v___x_889_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_889_, 0, v___y_878_);
lean_ctor_set(v___x_889_, 1, v___x_887_);
lean_inc(v___y_871_);
v___x_890_ = l_Lean_Syntax_node2(v___y_878_, v___x_888_, v___x_889_, v___y_871_);
lean_inc(v___y_870_);
v___x_891_ = l_Lean_Syntax_node2(v___y_878_, v___x_886_, v___y_870_, v___x_890_);
if (!lean_is_scalar(v___y_876_))
{
lean_object* v_val_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v_val_896_ = lean_ctor_get(v___y_876_, 0);
lean_inc(v_val_896_);
lean_dec_ref_known(v___y_876_, 1);
v___x_897_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__21));
v___x_898_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_val_896_);
lean_dec(v_val_896_);
v___x_899_ = lean_array_push(v___x_898_, v___x_891_);
v___x_900_ = l_Lean_Syntax_SepArray_ofElems(v___x_897_, v___x_899_);
lean_dec_ref(v___x_899_);
v___y_848_ = v___y_870_;
v___y_849_ = v___y_871_;
v___y_850_ = v___y_872_;
v___y_851_ = v___y_873_;
v___y_852_ = v___y_874_;
v___y_853_ = v___y_875_;
v___y_854_ = v___y_877_;
v___y_855_ = v___y_879_;
v___y_856_ = v___y_880_;
v___y_857_ = v___y_881_;
v___y_858_ = v___y_882_;
v___y_859_ = v___y_883_;
v___y_860_ = v___x_900_;
goto v___jp_847_;
}
else
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_892_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__21));
v___x_893_ = lean_mk_empty_array_with_capacity(v___y_884_);
v___x_894_ = lean_array_push(v___x_893_, v___x_891_);
v___x_895_ = l_Lean_Syntax_SepArray_ofElems(v___x_892_, v___x_894_);
lean_dec_ref(v___x_894_);
v___y_848_ = v___y_870_;
v___y_849_ = v___y_871_;
v___y_850_ = v___y_872_;
v___y_851_ = v___y_873_;
v___y_852_ = v___y_874_;
v___y_853_ = v___y_875_;
v___y_854_ = v___y_877_;
v___y_855_ = v___y_879_;
v___y_856_ = v___y_880_;
v___y_857_ = v___y_881_;
v___y_858_ = v___y_882_;
v___y_859_ = v___y_883_;
v___y_860_ = v___x_895_;
goto v___jp_847_;
}
}
v___jp_901_:
{
lean_object* v___x_907_; lean_object* v_attrKind_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v___x_911_; 
v___x_907_ = lean_unsigned_to_nat(2u);
v_attrKind_908_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_907_);
v___x_909_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__2));
v___x_910_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__8));
lean_inc(v_attrKind_908_);
v___x_911_ = l_Lean_Syntax_isOfKind(v_attrKind_908_, v___x_910_);
if (v___x_911_ == 0)
{
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___x_914_; lean_object* v_tk_915_; lean_object* v___x_916_; lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_914_ = lean_unsigned_to_nat(3u);
v_tk_915_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_914_);
v___x_916_ = lean_unsigned_to_nat(4u);
v___x_917_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_916_);
lean_inc(v___x_917_);
v___x_918_ = l_Lean_Syntax_matchesNull(v___x_917_, v___x_799_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; uint8_t v___x_920_; 
v___x_919_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_917_);
v___x_920_ = l_Lean_Syntax_matchesNull(v___x_917_, v___x_919_);
if (v___x_920_ == 0)
{
lean_dec(v___x_917_);
lean_dec(v_tk_915_);
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_923_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_919_);
lean_dec(v_stx_721_);
v___x_924_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__6));
lean_inc(v___x_923_);
v___x_925_ = l_Lean_Syntax_isOfKind(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
lean_dec(v___x_923_);
lean_dec(v___x_917_);
lean_dec(v_tk_915_);
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v_kind_928_; lean_object* v___x_929_; uint8_t v___x_930_; 
v_kind_928_ = l_Lean_Syntax_getArg(v___x_917_, v___x_914_);
lean_dec(v___x_917_);
v___x_929_ = l_Lean_Syntax_getArg(v___x_923_, v___x_799_);
lean_dec(v___x_923_);
lean_inc(v___x_929_);
v___x_930_ = l_Lean_Syntax_matchesNull(v___x_929_, v___y_905_);
if (v___x_930_ == 0)
{
lean_object* v_alts_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___f_940_; lean_object* v___x_941_; uint8_t v___x_942_; 
v_alts_931_ = l_Lean_Syntax_getArgs(v___x_929_);
lean_dec(v___x_929_);
v___x_932_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_933_ = lean_box(2);
lean_inc_ref(v_alts_931_);
v___x_934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
lean_ctor_set(v___x_934_, 1, v___x_932_);
lean_ctor_set(v___x_934_, 2, v_alts_931_);
v___x_935_ = lean_mk_empty_array_with_capacity(v___x_907_);
lean_inc(v_tk_915_);
v___x_936_ = lean_array_push(v___x_935_, v_tk_915_);
v___x_937_ = lean_array_push(v___x_936_, v___x_934_);
v___x_938_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_938_, 0, v___x_933_);
lean_ctor_set(v___x_938_, 1, v___x_932_);
lean_ctor_set(v___x_938_, 2, v___x_937_);
v___x_939_ = l_Lean_TSyntax_getId(v_kind_928_);
lean_dec(v_kind_928_);
lean_inc(v_attrKind_908_);
v___f_940_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___lam__0___boxed), 10, 7);
lean_closure_set(v___f_940_, 0, v___x_938_);
lean_closure_set(v___f_940_, 1, v___x_939_);
lean_closure_set(v___f_940_, 2, v___y_904_);
lean_closure_set(v___f_940_, 3, v_attrs_x3f_906_);
lean_closure_set(v___f_940_, 4, v_attrKind_908_);
lean_closure_set(v___f_940_, 5, v_tk_915_);
lean_closure_set(v___f_940_, 6, v_alts_931_);
v___x_941_ = l_Lean_Syntax_getArg(v_attrKind_908_, v___x_799_);
lean_dec(v_attrKind_908_);
lean_inc(v___x_941_);
v___x_942_ = l_Lean_Syntax_matchesNull(v___x_941_, v___y_905_);
if (v___x_942_ == 0)
{
lean_dec(v___x_941_);
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_940_, v___x_925_, v___y_903_, v___y_902_);
}
else
{
lean_object* v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v___x_945_ = l_Lean_Syntax_getArg(v___x_941_, v___x_799_);
lean_dec(v___x_941_);
v___x_946_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10));
v___x_947_ = l_Lean_Syntax_isOfKind(v___x_945_, v___x_946_);
if (v___x_947_ == 0)
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_940_, v___x_925_, v___y_903_, v___y_902_);
}
else
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_940_, v___x_930_, v___y_903_, v___y_902_);
}
}
}
else
{
lean_object* v___x_952_; lean_object* v___x_953_; uint8_t v___x_954_; 
v___x_952_ = l_Lean_Syntax_getArg(v___x_929_, v___x_799_);
v___x_953_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__11));
lean_inc(v___x_952_);
v___x_954_ = l_Lean_Syntax_isOfKind(v___x_952_, v___x_953_);
if (v___x_954_ == 0)
{
lean_object* v_alts_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___x_965_; uint8_t v___x_966_; 
lean_dec(v___x_952_);
v_alts_955_ = l_Lean_Syntax_getArgs(v___x_929_);
lean_dec(v___x_929_);
v___x_956_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_957_ = lean_box(2);
lean_inc_ref(v_alts_955_);
v___x_958_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
lean_ctor_set(v___x_958_, 1, v___x_956_);
lean_ctor_set(v___x_958_, 2, v_alts_955_);
v___x_959_ = lean_mk_empty_array_with_capacity(v___x_907_);
lean_inc(v_tk_915_);
v___x_960_ = lean_array_push(v___x_959_, v_tk_915_);
v___x_961_ = lean_array_push(v___x_960_, v___x_958_);
v___x_962_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_962_, 0, v___x_957_);
lean_ctor_set(v___x_962_, 1, v___x_956_);
lean_ctor_set(v___x_962_, 2, v___x_961_);
v___x_963_ = l_Lean_TSyntax_getId(v_kind_928_);
lean_dec(v_kind_928_);
lean_inc(v_attrKind_908_);
v___f_964_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___lam__0___boxed), 10, 7);
lean_closure_set(v___f_964_, 0, v___x_962_);
lean_closure_set(v___f_964_, 1, v___x_963_);
lean_closure_set(v___f_964_, 2, v___y_904_);
lean_closure_set(v___f_964_, 3, v_attrs_x3f_906_);
lean_closure_set(v___f_964_, 4, v_attrKind_908_);
lean_closure_set(v___f_964_, 5, v_tk_915_);
lean_closure_set(v___f_964_, 6, v_alts_955_);
v___x_965_ = l_Lean_Syntax_getArg(v_attrKind_908_, v___x_799_);
lean_dec(v_attrKind_908_);
lean_inc(v___x_965_);
v___x_966_ = l_Lean_Syntax_matchesNull(v___x_965_, v___y_905_);
if (v___x_966_ == 0)
{
lean_dec(v___x_965_);
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_964_, v___x_930_, v___y_903_, v___y_902_);
}
else
{
lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_969_ = l_Lean_Syntax_getArg(v___x_965_, v___x_799_);
lean_dec(v___x_965_);
v___x_970_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10));
v___x_971_ = l_Lean_Syntax_isOfKind(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_964_, v___x_930_, v___y_903_, v___y_902_);
}
else
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_964_, v___x_954_, v___y_903_, v___y_902_);
}
}
}
else
{
lean_object* v___x_976_; uint8_t v___x_977_; 
v___x_976_ = l_Lean_Syntax_getArg(v___x_952_, v___y_905_);
lean_inc(v___x_976_);
v___x_977_ = l_Lean_Syntax_matchesNull(v___x_976_, v___y_905_);
if (v___x_977_ == 0)
{
lean_object* v_alts_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___f_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
lean_dec(v___x_976_);
lean_dec(v___x_952_);
v_alts_978_ = l_Lean_Syntax_getArgs(v___x_929_);
lean_dec(v___x_929_);
v___x_979_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_980_ = lean_box(2);
lean_inc_ref(v_alts_978_);
v___x_981_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v___x_979_);
lean_ctor_set(v___x_981_, 2, v_alts_978_);
v___x_982_ = lean_mk_empty_array_with_capacity(v___x_907_);
lean_inc(v_tk_915_);
v___x_983_ = lean_array_push(v___x_982_, v_tk_915_);
v___x_984_ = lean_array_push(v___x_983_, v___x_981_);
v___x_985_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_985_, 0, v___x_980_);
lean_ctor_set(v___x_985_, 1, v___x_979_);
lean_ctor_set(v___x_985_, 2, v___x_984_);
v___x_986_ = l_Lean_TSyntax_getId(v_kind_928_);
lean_dec(v_kind_928_);
lean_inc(v_attrKind_908_);
v___f_987_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___lam__0___boxed), 10, 7);
lean_closure_set(v___f_987_, 0, v___x_985_);
lean_closure_set(v___f_987_, 1, v___x_986_);
lean_closure_set(v___f_987_, 2, v___y_904_);
lean_closure_set(v___f_987_, 3, v_attrs_x3f_906_);
lean_closure_set(v___f_987_, 4, v_attrKind_908_);
lean_closure_set(v___f_987_, 5, v_tk_915_);
lean_closure_set(v___f_987_, 6, v_alts_978_);
v___x_988_ = l_Lean_Syntax_getArg(v_attrKind_908_, v___x_799_);
lean_dec(v_attrKind_908_);
lean_inc(v___x_988_);
v___x_989_ = l_Lean_Syntax_matchesNull(v___x_988_, v___y_905_);
if (v___x_989_ == 0)
{
lean_dec(v___x_988_);
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_987_, v___x_954_, v___y_903_, v___y_902_);
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; 
v___x_992_ = l_Lean_Syntax_getArg(v___x_988_, v___x_799_);
lean_dec(v___x_988_);
v___x_993_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10));
v___x_994_ = l_Lean_Syntax_isOfKind(v___x_992_, v___x_993_);
if (v___x_994_ == 0)
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_987_, v___x_954_, v___y_903_, v___y_902_);
}
else
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_987_, v___x_977_, v___y_903_, v___y_902_);
}
}
}
else
{
lean_object* v___x_999_; uint8_t v___x_1000_; 
v___x_999_ = l_Lean_Syntax_getArg(v___x_976_, v___x_799_);
lean_dec(v___x_976_);
lean_inc(v___x_999_);
v___x_1000_ = l_Lean_Syntax_matchesNull(v___x_999_, v___y_905_);
if (v___x_1000_ == 0)
{
lean_object* v_alts_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___f_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
lean_dec(v___x_999_);
lean_dec(v___x_952_);
v_alts_1001_ = l_Lean_Syntax_getArgs(v___x_929_);
lean_dec(v___x_929_);
v___x_1002_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_1003_ = lean_box(2);
lean_inc_ref(v_alts_1001_);
v___x_1004_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
lean_ctor_set(v___x_1004_, 1, v___x_1002_);
lean_ctor_set(v___x_1004_, 2, v_alts_1001_);
v___x_1005_ = lean_mk_empty_array_with_capacity(v___x_907_);
lean_inc(v_tk_915_);
v___x_1006_ = lean_array_push(v___x_1005_, v_tk_915_);
v___x_1007_ = lean_array_push(v___x_1006_, v___x_1004_);
v___x_1008_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1003_);
lean_ctor_set(v___x_1008_, 1, v___x_1002_);
lean_ctor_set(v___x_1008_, 2, v___x_1007_);
v___x_1009_ = l_Lean_TSyntax_getId(v_kind_928_);
lean_dec(v_kind_928_);
lean_inc(v_attrKind_908_);
v___f_1010_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___lam__0___boxed), 10, 7);
lean_closure_set(v___f_1010_, 0, v___x_1008_);
lean_closure_set(v___f_1010_, 1, v___x_1009_);
lean_closure_set(v___f_1010_, 2, v___y_904_);
lean_closure_set(v___f_1010_, 3, v_attrs_x3f_906_);
lean_closure_set(v___f_1010_, 4, v_attrKind_908_);
lean_closure_set(v___f_1010_, 5, v_tk_915_);
lean_closure_set(v___f_1010_, 6, v_alts_1001_);
v___x_1011_ = l_Lean_Syntax_getArg(v_attrKind_908_, v___x_799_);
lean_dec(v_attrKind_908_);
lean_inc(v___x_1011_);
v___x_1012_ = l_Lean_Syntax_matchesNull(v___x_1011_, v___y_905_);
if (v___x_1012_ == 0)
{
lean_dec(v___x_1011_);
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_1010_, v___x_977_, v___y_903_, v___y_902_);
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1016_; uint8_t v___x_1017_; 
v___x_1015_ = l_Lean_Syntax_getArg(v___x_1011_, v___x_799_);
lean_dec(v___x_1011_);
v___x_1016_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10));
v___x_1017_ = l_Lean_Syntax_isOfKind(v___x_1015_, v___x_1016_);
if (v___x_1017_ == 0)
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_1010_, v___x_977_, v___y_903_, v___y_902_);
}
else
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_1010_, v___x_1000_, v___y_903_, v___y_902_);
}
}
}
else
{
lean_object* v___x_1022_; lean_object* v___x_1023_; uint8_t v___x_1024_; 
v___x_1022_ = l_Lean_Syntax_getArg(v___x_999_, v___x_799_);
lean_dec(v___x_999_);
v___x_1023_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__12));
lean_inc(v___x_1022_);
v___x_1024_ = l_Lean_Syntax_isOfKind(v___x_1022_, v___x_1023_);
if (v___x_1024_ == 0)
{
lean_object* v_alts_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___f_1034_; lean_object* v___x_1035_; uint8_t v___x_1036_; 
lean_dec(v___x_1022_);
lean_dec(v___x_952_);
v_alts_1025_ = l_Lean_Syntax_getArgs(v___x_929_);
lean_dec(v___x_929_);
v___x_1026_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_1027_ = lean_box(2);
lean_inc_ref(v_alts_1025_);
v___x_1028_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
lean_ctor_set(v___x_1028_, 1, v___x_1026_);
lean_ctor_set(v___x_1028_, 2, v_alts_1025_);
v___x_1029_ = lean_mk_empty_array_with_capacity(v___x_907_);
lean_inc(v_tk_915_);
v___x_1030_ = lean_array_push(v___x_1029_, v_tk_915_);
v___x_1031_ = lean_array_push(v___x_1030_, v___x_1028_);
v___x_1032_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1027_);
lean_ctor_set(v___x_1032_, 1, v___x_1026_);
lean_ctor_set(v___x_1032_, 2, v___x_1031_);
v___x_1033_ = l_Lean_TSyntax_getId(v_kind_928_);
lean_dec(v_kind_928_);
lean_inc(v_attrKind_908_);
v___f_1034_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___lam__0___boxed), 10, 7);
lean_closure_set(v___f_1034_, 0, v___x_1032_);
lean_closure_set(v___f_1034_, 1, v___x_1033_);
lean_closure_set(v___f_1034_, 2, v___y_904_);
lean_closure_set(v___f_1034_, 3, v_attrs_x3f_906_);
lean_closure_set(v___f_1034_, 4, v_attrKind_908_);
lean_closure_set(v___f_1034_, 5, v_tk_915_);
lean_closure_set(v___f_1034_, 6, v_alts_1025_);
v___x_1035_ = l_Lean_Syntax_getArg(v_attrKind_908_, v___x_799_);
lean_dec(v_attrKind_908_);
lean_inc(v___x_1035_);
v___x_1036_ = l_Lean_Syntax_matchesNull(v___x_1035_, v___y_905_);
if (v___x_1036_ == 0)
{
lean_dec(v___x_1035_);
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_1034_, v___x_1000_, v___y_903_, v___y_902_);
}
else
{
lean_object* v___x_1039_; lean_object* v___x_1040_; uint8_t v___x_1041_; 
v___x_1039_ = l_Lean_Syntax_getArg(v___x_1035_, v___x_799_);
lean_dec(v___x_1035_);
v___x_1040_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__10));
v___x_1041_ = l_Lean_Syntax_isOfKind(v___x_1039_, v___x_1040_);
if (v___x_1041_ == 0)
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_1034_, v___x_1000_, v___y_903_, v___y_902_);
}
else
{
return l_Lean_withExporting___at___00Lean_Elab_Command_elabMacroRules_spec__1___redArg(v___f_1034_, v___x_918_, v___y_903_, v___y_902_);
}
}
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; 
lean_dec(v___x_929_);
v___x_1046_ = l_Lean_Syntax_getArg(v___x_952_, v___x_914_);
lean_dec(v___x_952_);
v___x_1047_ = lean_mk_empty_array_with_capacity(v___x_907_);
lean_inc(v_tk_915_);
v___x_1048_ = lean_array_push(v___x_1047_, v_tk_915_);
lean_inc(v___x_1046_);
v___x_1049_ = lean_array_push(v___x_1048_, v___x_1046_);
v___x_1050_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_1051_ = lean_box(2);
v___x_1052_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
lean_ctor_set(v___x_1052_, 1, v___x_1050_);
lean_ctor_set(v___x_1052_, 2, v___x_1049_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_903_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_object* v_fileName_1055_; lean_object* v_fileMap_1056_; lean_object* v_currRecDepth_1057_; lean_object* v_cmdPos_1058_; lean_object* v_macroStack_1059_; lean_object* v_quotContext_x3f_1060_; lean_object* v_currMacroScope_1061_; lean_object* v_snap_x3f_1062_; lean_object* v_cancelTk_x3f_1063_; uint8_t v_suppressElabErrors_1064_; uint8_t v_checkDeprecated_1065_; lean_object* v_ref_1066_; lean_object* v___x_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; 
v_fileName_1055_ = lean_ctor_get(v___y_903_, 0);
v_fileMap_1056_ = lean_ctor_get(v___y_903_, 1);
v_currRecDepth_1057_ = lean_ctor_get(v___y_903_, 2);
v_cmdPos_1058_ = lean_ctor_get(v___y_903_, 3);
v_macroStack_1059_ = lean_ctor_get(v___y_903_, 4);
v_quotContext_x3f_1060_ = lean_ctor_get(v___y_903_, 5);
v_currMacroScope_1061_ = lean_ctor_get(v___y_903_, 6);
v_snap_x3f_1062_ = lean_ctor_get(v___y_903_, 8);
v_cancelTk_x3f_1063_ = lean_ctor_get(v___y_903_, 9);
v_suppressElabErrors_1064_ = lean_ctor_get_uint8(v___y_903_, sizeof(void*)*10);
v_checkDeprecated_1065_ = lean_ctor_get_uint8(v___y_903_, sizeof(void*)*10 + 1);
v_ref_1066_ = l_Lean_replaceRef(v___x_1052_, v___y_1053_);
lean_dec(v___y_1053_);
lean_dec_ref_known(v___x_1052_, 3);
lean_inc(v_cancelTk_x3f_1063_);
lean_inc(v_snap_x3f_1062_);
lean_inc(v_currMacroScope_1061_);
lean_inc(v_quotContext_x3f_1060_);
lean_inc(v_macroStack_1059_);
lean_inc(v_cmdPos_1058_);
lean_inc(v_currRecDepth_1057_);
lean_inc_ref(v_fileMap_1056_);
lean_inc_ref(v_fileName_1055_);
v___x_1067_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1067_, 0, v_fileName_1055_);
lean_ctor_set(v___x_1067_, 1, v_fileMap_1056_);
lean_ctor_set(v___x_1067_, 2, v_currRecDepth_1057_);
lean_ctor_set(v___x_1067_, 3, v_cmdPos_1058_);
lean_ctor_set(v___x_1067_, 4, v_macroStack_1059_);
lean_ctor_set(v___x_1067_, 5, v_quotContext_x3f_1060_);
lean_ctor_set(v___x_1067_, 6, v_currMacroScope_1061_);
lean_ctor_set(v___x_1067_, 7, v_ref_1066_);
lean_ctor_set(v___x_1067_, 8, v_snap_x3f_1062_);
lean_ctor_set(v___x_1067_, 9, v_cancelTk_x3f_1063_);
lean_ctor_set_uint8(v___x_1067_, sizeof(void*)*10, v_suppressElabErrors_1064_);
lean_ctor_set_uint8(v___x_1067_, sizeof(void*)*10 + 1, v_checkDeprecated_1065_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___x_1067_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
lean_object* v___x_1070_; lean_object* v___y_1071_; uint8_t v___y_1072_; 
v___x_1070_ = l_Lean_SourceInfo_fromRef(v___y_1068_, v___x_918_);
lean_dec(v___y_1068_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getCurrMacroScope___redArg(v___x_1067_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
lean_dec(v___y_1071_);
if (!lean_is_scalar(v_quotContext_x3f_1060_))
{
v___y_870_ = v_attrKind_908_;
v___y_871_ = v_kind_928_;
v___y_872_ = v___x_1046_;
v___y_873_ = v___y_904_;
v___y_874_ = v___y_902_;
v___y_875_ = v___x_918_;
v___y_876_ = v_attrs_x3f_906_;
v___y_877_ = v_tk_915_;
v___y_878_ = v___x_1070_;
v___y_879_ = v_quotContext_x3f_1060_;
v___y_880_ = v___x_1067_;
v___y_881_ = v___x_909_;
v___y_882_ = v___x_1022_;
v___y_883_ = v___x_1050_;
v___y_884_ = v___y_905_;
goto v___jp_869_;
}
else
{
lean_object* v___y_1073_; uint8_t v___y_1074_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Elab_Command_mkMacroRulesFun_spec__1___redArg(v___y_902_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
lean_dec(v___y_1073_);
v___y_870_ = v_attrKind_908_;
v___y_871_ = v_kind_928_;
v___y_872_ = v___x_1046_;
v___y_873_ = v___y_904_;
v___y_874_ = v___y_902_;
v___y_875_ = v___x_918_;
v___y_876_ = v_attrs_x3f_906_;
v___y_877_ = v_tk_915_;
v___y_878_ = v___x_1070_;
v___y_879_ = v_quotContext_x3f_1060_;
v___y_880_ = v___x_1067_;
v___y_881_ = v___x_909_;
v___y_882_ = v___x_1022_;
v___y_883_ = v___x_1050_;
v___y_884_ = v___y_905_;
goto v___jp_869_;
}
}
else
{
uint8_t v_tag_1075_; 
lean_dec(v___x_1070_);
lean_dec_ref_known(v___x_1067_, 10);
lean_dec(v___x_1046_);
lean_dec(v___x_1022_);
lean_dec(v_kind_928_);
lean_dec(v_tk_915_);
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
v_tag_1075_ = 1;
struct lean_results_1 _res = {v___y_1071_, v_tag_1075_};
return _res;
}
}
else
{
uint8_t v_tag_1076_; 
lean_dec_ref_known(v___x_1067_, 10);
lean_dec(v___x_1046_);
lean_dec(v___x_1022_);
lean_dec(v_kind_928_);
lean_dec(v_tk_915_);
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1068_, v_tag_1076_};
return _res;
}
}
else
{
uint8_t v_tag_1077_; 
lean_dec_ref_known(v___x_1052_, 3);
lean_dec(v___x_1046_);
lean_dec(v___x_1022_);
lean_dec(v_kind_928_);
lean_dec(v_tk_915_);
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___y_1053_, v_tag_1077_};
return _res;
}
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
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
lean_dec(v___x_917_);
v___x_1078_ = lean_unsigned_to_nat(5u);
v___x_1079_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_1078_);
lean_dec(v_stx_721_);
v___x_1080_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__6));
lean_inc(v___x_1079_);
v___x_1081_ = l_Lean_Syntax_isOfKind(v___x_1079_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_dec(v___x_1079_);
lean_dec(v_tk_915_);
lean_dec(v_attrKind_908_);
lean_dec(v_attrs_x3f_906_);
lean_dec(v___y_904_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___f_1084_; lean_object* v___x_1085_; lean_object* v_alts_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v___f_1084_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___lam__5___boxed), 15, 10);
lean_closure_set(v___f_1084_, 0, v___x_1080_);
lean_closure_set(v___f_1084_, 1, v___x_728_);
lean_closure_set(v___f_1084_, 2, v_attrKind_908_);
lean_closure_set(v___f_1084_, 3, v___x_727_);
lean_closure_set(v___f_1084_, 4, v___x_799_);
lean_closure_set(v___f_1084_, 5, v_attrs_x3f_906_);
lean_closure_set(v___f_1084_, 6, v___x_725_);
lean_closure_set(v___f_1084_, 7, v___x_726_);
lean_closure_set(v___f_1084_, 8, v___x_909_);
lean_closure_set(v___f_1084_, 9, v___y_904_);
v___x_1085_ = l_Lean_Syntax_getArg(v___x_1079_, v___x_799_);
lean_dec(v___x_1079_);
v_alts_1086_ = l_Lean_Syntax_getArgs(v___x_1085_);
lean_dec(v___x_1085_);
v___x_1087_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__8));
v___x_1088_ = lean_box(2);
lean_inc_ref(v_alts_1086_);
v___x_1089_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
lean_ctor_set(v___x_1089_, 1, v___x_1087_);
lean_ctor_set(v___x_1089_, 2, v_alts_1086_);
v___x_1090_ = lean_mk_empty_array_with_capacity(v___x_907_);
v___x_1091_ = lean_array_push(v___x_1090_, v_tk_915_);
v___x_1092_ = lean_array_push(v___x_1091_, v___x_1089_);
v___x_1093_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1093_, 0, v___x_1088_);
lean_ctor_set(v___x_1093_, 1, v___x_1087_);
lean_ctor_set(v___x_1093_, 2, v___x_1092_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_903_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v_fileName_1096_; lean_object* v_fileMap_1097_; lean_object* v_currRecDepth_1098_; lean_object* v_cmdPos_1099_; lean_object* v_macroStack_1100_; lean_object* v_quotContext_x3f_1101_; lean_object* v_currMacroScope_1102_; lean_object* v_snap_x3f_1103_; lean_object* v_cancelTk_x3f_1104_; uint8_t v_suppressElabErrors_1105_; uint8_t v_checkDeprecated_1106_; lean_object* v_ref_1107_; lean_object* v___x_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; 
v_fileName_1096_ = lean_ctor_get(v___y_903_, 0);
v_fileMap_1097_ = lean_ctor_get(v___y_903_, 1);
v_currRecDepth_1098_ = lean_ctor_get(v___y_903_, 2);
v_cmdPos_1099_ = lean_ctor_get(v___y_903_, 3);
v_macroStack_1100_ = lean_ctor_get(v___y_903_, 4);
v_quotContext_x3f_1101_ = lean_ctor_get(v___y_903_, 5);
v_currMacroScope_1102_ = lean_ctor_get(v___y_903_, 6);
v_snap_x3f_1103_ = lean_ctor_get(v___y_903_, 8);
v_cancelTk_x3f_1104_ = lean_ctor_get(v___y_903_, 9);
v_suppressElabErrors_1105_ = lean_ctor_get_uint8(v___y_903_, sizeof(void*)*10);
v_checkDeprecated_1106_ = lean_ctor_get_uint8(v___y_903_, sizeof(void*)*10 + 1);
v_ref_1107_ = l_Lean_replaceRef(v___x_1093_, v___y_1094_);
lean_dec(v___y_1094_);
lean_dec_ref_known(v___x_1093_, 3);
lean_inc(v_cancelTk_x3f_1104_);
lean_inc(v_snap_x3f_1103_);
lean_inc(v_currMacroScope_1102_);
lean_inc(v_quotContext_x3f_1101_);
lean_inc(v_macroStack_1100_);
lean_inc(v_cmdPos_1099_);
lean_inc(v_currRecDepth_1098_);
lean_inc_ref(v_fileMap_1097_);
lean_inc_ref(v_fileName_1096_);
v___x_1108_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1108_, 0, v_fileName_1096_);
lean_ctor_set(v___x_1108_, 1, v_fileMap_1097_);
lean_ctor_set(v___x_1108_, 2, v_currRecDepth_1098_);
lean_ctor_set(v___x_1108_, 3, v_cmdPos_1099_);
lean_ctor_set(v___x_1108_, 4, v_macroStack_1100_);
lean_ctor_set(v___x_1108_, 5, v_quotContext_x3f_1101_);
lean_ctor_set(v___x_1108_, 6, v_currMacroScope_1102_);
lean_ctor_set(v___x_1108_, 7, v_ref_1107_);
lean_ctor_set(v___x_1108_, 8, v_snap_x3f_1103_);
lean_ctor_set(v___x_1108_, 9, v_cancelTk_x3f_1104_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*10, v_suppressElabErrors_1105_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*10 + 1, v_checkDeprecated_1106_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_expandNoKindMacroRulesAux(v_alts_1086_, v___x_727_, v___f_1084_, v___x_1108_, v___y_902_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
lean_dec_ref_known(v___x_1108_, 10);
lean_dec_ref(v_alts_1086_);
if (v___y_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v_tag_1113_; 
v___x_1111_ = lean_box(0);
v___x_1112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
lean_ctor_set(v___x_1112_, 1, v___y_1109_);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v___x_1112_, v_tag_1113_};
return _res;
}
else
{
uint8_t v_tag_1114_; 
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1114_};
return _res;
}
}
else
{
uint8_t v_tag_1115_; 
lean_dec_ref_known(v___x_1093_, 3);
lean_dec_ref(v_alts_1086_);
lean_dec_ref(v___f_1084_);
v_tag_1115_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1115_};
return _res;
}
}
}
}
}
v___jp_1116_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1120_ = lean_unsigned_to_nat(1u);
v___x_1121_ = l_Lean_Syntax_getArg(v_stx_721_, v___x_1120_);
v___x_1122_ = l_Lean_Syntax_isNone(v___x_1121_);
if (v___x_1122_ == 0)
{
uint8_t v___x_1123_; 
lean_inc(v___x_1121_);
v___x_1123_ = l_Lean_Syntax_matchesNull(v___x_1121_, v___x_1120_);
if (v___x_1123_ == 0)
{
lean_dec(v___x_1121_);
lean_dec(v_doc_x3f_1117_);
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1126_ = l_Lean_Syntax_getArg(v___x_1121_, v___x_799_);
lean_dec(v___x_1121_);
v___x_1127_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__13));
lean_inc(v___x_1126_);
v___x_1128_ = l_Lean_Syntax_isOfKind(v___x_1126_, v___x_1127_);
if (v___x_1128_ == 0)
{
lean_dec(v___x_1126_);
lean_dec(v_doc_x3f_1117_);
lean_dec(v_stx_721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Command_elabMacroRules_spec__0___redArg();
}
else
{
lean_object* v___x_1131_; lean_object* v_attrs_x3f_1132_; lean_object* v___x_1133_; 
v___x_1131_ = l_Lean_Syntax_getArg(v___x_1126_, v___x_1120_);
lean_dec(v___x_1126_);
v_attrs_x3f_1132_ = l_Lean_Syntax_getArgs(v___x_1131_);
lean_dec(v___x_1131_);
v___x_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1133_, 0, v_attrs_x3f_1132_);
v___y_902_ = v___y_1119_;
v___y_903_ = v___y_1118_;
v___y_904_ = v_doc_x3f_1117_;
v___y_905_ = v___x_1120_;
v_attrs_x3f_906_ = v___x_1133_;
goto v___jp_901_;
}
}
}
else
{
lean_object* v___x_1134_; 
lean_dec(v___x_1121_);
v___x_1134_ = lean_box(0);
v___y_902_ = v___y_1119_;
v___y_903_ = v___y_1118_;
v___y_904_ = v_doc_x3f_1117_;
v___y_905_ = v___x_1120_;
v_attrs_x3f_906_ = v___x_1134_;
goto v___jp_901_;
}
}
}
v___jp_730_:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; uint8_t v_tag_796_; 
lean_inc_ref_n(v___y_738_, 3);
v___x_748_ = l_Array_append___redArg(v___y_738_, v___y_747_);
lean_dec_ref(v___y_747_);
lean_inc_n(v___y_746_, 6);
lean_inc_n(v___y_740_, 17);
v___x_749_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_749_, 0, v___y_740_);
lean_ctor_set(v___x_749_, 1, v___y_746_);
lean_ctor_set(v___x_749_, 2, v___x_748_);
v___x_750_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__1));
lean_inc_ref_n(v___y_743_, 2);
v___x_751_ = l_Lean_Name_mkStr4(v___x_725_, v___x_726_, v___y_743_, v___x_750_);
v___x_752_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__2));
v___x_753_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_753_, 0, v___y_740_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v___x_754_ = l_Array_append___redArg(v___y_738_, v___y_736_);
lean_dec_ref(v___y_736_);
v___x_755_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_755_, 0, v___y_740_);
lean_ctor_set(v___x_755_, 1, v___y_746_);
lean_ctor_set(v___x_755_, 2, v___x_754_);
v___x_756_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__3));
v___x_757_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_757_, 0, v___y_740_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v___x_758_ = l_Lean_Syntax_node3(v___y_740_, v___x_751_, v___x_753_, v___x_755_, v___x_757_);
v___x_759_ = l_Lean_Syntax_node1(v___y_740_, v___y_746_, v___x_758_);
lean_inc_ref(v___y_731_);
v___x_760_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_760_, 0, v___y_740_);
lean_ctor_set(v___x_760_, 1, v___y_731_);
v___x_761_ = l_Lean_mkIdentFrom(v___y_741_, v___y_739_, v___x_729_);
lean_dec(v___y_741_);
v___x_762_ = l_Lean_Syntax_node2(v___y_740_, v___y_746_, v___x_761_, v___y_732_);
v___x_763_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__7));
v___x_764_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_764_, 0, v___y_740_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
v___x_765_ = lean_obj_once(&l_Lean_Elab_Command_elabMacroRulesAux___closed__8, &l_Lean_Elab_Command_elabMacroRulesAux___closed__8_once, _init_l_Lean_Elab_Command_elabMacroRulesAux___closed__8);
v___x_766_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__9));
v___x_767_ = l_Lean_addMacroScope(v___y_735_, v___x_766_, v___y_734_);
v___x_768_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__5));
v___x_769_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_769_, 0, v___y_740_);
lean_ctor_set(v___x_769_, 1, v___x_765_);
lean_ctor_set(v___x_769_, 2, v___x_767_);
lean_ctor_set(v___x_769_, 3, v___x_768_);
v___x_770_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRulesAux___closed__10));
v___x_771_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_771_, 0, v___y_740_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
v___x_772_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__3));
v___x_773_ = l_Lean_Name_mkStr4(v___x_725_, v___x_726_, v___y_743_, v___x_772_);
v___x_774_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_774_, 0, v___y_740_);
lean_ctor_set(v___x_774_, 1, v___x_772_);
v___x_775_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__6));
v___x_776_ = l_Lean_Name_mkStr4(v___x_725_, v___x_726_, v___y_743_, v___x_775_);
v___x_777_ = l_Lean_Syntax_node1(v___y_740_, v___y_746_, v___y_744_);
v___x_778_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_778_, 0, v___y_740_);
lean_ctor_set(v___x_778_, 1, v___y_746_);
lean_ctor_set(v___x_778_, 2, v___y_738_);
v___x_779_ = ((lean_object*)(l_Lean_Elab_Command_mkMacroRulesFun___closed__16));
v___x_780_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_780_, 0, v___y_740_);
lean_ctor_set(v___x_780_, 1, v___x_779_);
v___x_781_ = l_Lean_Syntax_node4(v___y_740_, v___x_776_, v___x_777_, v___x_778_, v___x_780_, v___y_733_);
v___x_782_ = l_Lean_Syntax_node2(v___y_740_, v___x_773_, v___x_774_, v___x_781_);
v___x_783_ = lean_unsigned_to_nat(9u);
v___x_784_ = lean_mk_empty_array_with_capacity(v___x_783_);
v___x_785_ = lean_array_push(v___x_784_, v___x_749_);
v___x_786_ = lean_array_push(v___x_785_, v___x_759_);
v___x_787_ = lean_array_push(v___x_786_, v___y_745_);
v___x_788_ = lean_array_push(v___x_787_, v___x_760_);
v___x_789_ = lean_array_push(v___x_788_, v___x_762_);
v___x_790_ = lean_array_push(v___x_789_, v___x_764_);
v___x_791_ = lean_array_push(v___x_790_, v___x_769_);
v___x_792_ = lean_array_push(v___x_791_, v___x_771_);
v___x_793_ = lean_array_push(v___x_792_, v___x_782_);
lean_inc(v___y_737_);
v___x_794_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_794_, 0, v___y_740_);
lean_ctor_set(v___x_794_, 1, v___y_737_);
lean_ctor_set(v___x_794_, 2, v___x_793_);
v___x_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_795_, 0, v___y_742_);
lean_ctor_set(v___x_795_, 1, v___x_794_);
v_tag_796_ = 0;
struct lean_results_1 _res = {v___x_795_, v_tag_796_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___lam__1___boxed(lean_object* v_stx_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabMacroRules___lam__1(v_stx_1148_, v___y_1149_, v___y_1150_);
v_res_1152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1152_, 0, _res.v0);
}
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
return v_res_1152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabMacroRules(lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v___f_1158_; 
v___f_1158_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___closed__0));
return l_Lean_Elab_Command_adaptRulesExpander(v___f_1158_, v_a_1154_, v_a_1155_, v_a_1156_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabMacroRules___boxed(lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_){
_start:
{
lean_object* v_res_1165_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabMacroRules(v_a_1161_, v_a_1162_, v_a_1163_);
v_res_1165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1165_, 0, _res.v0);
}
lean_dec(v_a_1163_);
lean_dec_ref(v_a_1162_);
return v_res_1165_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1(){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1173_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1174_ = ((lean_object*)(l_Lean_Elab_Command_elabMacroRules___lam__1___closed__0));
v___x_1175_ = ((lean_object*)(l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1));
v___x_1176_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabMacroRules___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1173_, v___x_1174_, v___x_1175_, v___x_1176_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___boxed(lean_object* v_a_1179_){
_start:
{
lean_object* v_res_1180_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1();
v_res_1180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1180_, 0, _res.v0);
}
return v_res_1180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3(){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1207_ = ((lean_object*)(l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___closed__1));
v___x_1208_ = ((lean_object*)(l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1207_, v___x_1208_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___boxed(lean_object* v_a_1211_){
_start:
{
lean_object* v_res_1212_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3();
v_res_1212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1212_, 0, _res.v0);
}
return v_res_1212_;
}
}
lean_object* runtime_initialize_Lean_Elab_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_AuxDef(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_MacroRules(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_AuxDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_MacroRules_0__Lean_Elab_Command_elabMacroRules___regBuiltin_Lean_Elab_Command_elabMacroRules_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_MacroRules(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Elab_AuxDef(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_MacroRules(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_AuxDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_MacroRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_MacroRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_MacroRules(builtin);
}
#ifdef __cplusplus
}
#endif
