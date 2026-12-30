// Lean compiler output
// Module: Lean.Elab.Do.NestedActions
// Imports: public import Lean.Elab.Term meta import Lean.Parser.Do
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_withFreshMacroScope___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t l_Lean_Syntax_isQuot(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isAntiquot(lean_object*);
uint8_t l_Lean_Syntax_isEscapedAntiquot(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Parser_getParserCategory_x3f(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__3 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__3_value),LEAN_SCALAR_PTR_LITERAL(181, 206, 135, 90, 45, 65, 187, 80)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doSeqIndent"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__5 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__5_value),LEAN_SCALAR_PTR_LITERAL(93, 115, 138, 230, 225, 195, 43, 46)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "doSeqBracketed"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__7 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__7_value),LEAN_SCALAR_PTR_LITERAL(138, 57, 219, 150, 35, 125, 74, 168)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "termReturn"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__9 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__9_value),LEAN_SCALAR_PTR_LITERAL(199, 245, 184, 22, 191, 152, 219, 48)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "termUnless"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__11 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__11_value),LEAN_SCALAR_PTR_LITERAL(177, 93, 2, 77, 146, 4, 53, 233)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termTry"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__13 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__13_value),LEAN_SCALAR_PTR_LITERAL(126, 80, 182, 167, 150, 154, 214, 88)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termFor"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__15 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__15_value),LEAN_SCALAR_PTR_LITERAL(97, 224, 91, 133, 33, 161, 189, 246)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16_value;
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "letPatDecl"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 25, 156, 50, 29, 105, 147, 239)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "letEqnsDecl"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__2_value),LEAN_SCALAR_PTR_LITERAL(82, 210, 72, 51, 179, 245, 26, 94)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__4_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5_value;
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclHasBinders(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclHasBinders___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 155, 133, 242, 71, 132, 191, 97)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__2_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doLetRec"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__4_value),LEAN_SCALAR_PTR_LITERAL(82, 47, 84, 182, 64, 225, 123, 219)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "letrec"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__6 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__6_value),LEAN_SCALAR_PTR_LITERAL(164, 19, 234, 96, 193, 73, 5, 238)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__8 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__8_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9_value;
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nestedAction"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 27, 24, 243, 204, 49, 153, 202)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "termDepIfThenElse"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__2_value),LEAN_SCALAR_PTR_LITERAL(191, 94, 17, 11, 145, 108, 236, 173)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termIfThenElse"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__4_value),LEAN_SCALAR_PTR_LITERAL(225, 209, 193, 165, 165, 31, 104, 198)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5_value;
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Cannot lift nested action `"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 183, .m_capacity = 183, .m_length = 182, .m_data = "` over a binder.\nThis error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`."};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(lean_object*, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doLetArrow"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doIdDecl"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "←"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doElem"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(224, 169, 39, 82, 97, 101, 60, 174)}};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(lean_object*, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "` over inconsistent syntax variants.\nConsider lifting out the binding manually."};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(lean_object*, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_expandNestedActions___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "__do_lift"};
static const lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_expandNestedActions___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 24, 119, 46, 142, 174, 151, 148)}};
static const lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__1_value;
static const lean_closure_object l_Lean_Elab_Do_expandNestedActions___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__1_value)} };
static const lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_expandNestedActions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_expandNestedActions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(lean_object* v_k_46_){
_start:
{
lean_object* v___x_47_; uint8_t v___x_48_; 
v___x_47_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__4));
v___x_48_ = lean_name_eq(v_k_46_, v___x_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_49_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__6));
v___x_50_ = lean_name_eq(v_k_46_, v___x_49_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; uint8_t v___x_52_; 
v___x_51_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__8));
v___x_52_ = lean_name_eq(v_k_46_, v___x_51_);
if (v___x_52_ == 0)
{
lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_53_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__10));
v___x_54_ = lean_name_eq(v_k_46_, v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_55_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__12));
v___x_56_ = lean_name_eq(v_k_46_, v___x_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; uint8_t v___x_58_; 
v___x_57_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__14));
v___x_58_ = lean_name_eq(v_k_46_, v___x_57_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_59_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__16));
v___x_60_ = lean_name_eq(v_k_46_, v___x_59_);
return v___x_60_;
}
else
{
return v___x_58_;
}
}
else
{
return v___x_56_;
}
}
else
{
return v___x_54_;
}
}
else
{
return v___x_52_;
}
}
else
{
return v___x_50_;
}
}
else
{
return v___x_48_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___boxed(lean_object* v_k_61_){
_start:
{
uint8_t v_res_62_; lean_object* v_r_63_; 
v_res_62_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(v_k_61_);
lean_dec(v_k_61_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders(lean_object* v_letDeclArg_82_){
_start:
{
lean_object* v_k_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
lean_inc(v_letDeclArg_82_);
v_k_83_ = l_Lean_Syntax_getKind(v_letDeclArg_82_);
v___x_84_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__1));
v___x_85_ = lean_name_eq(v_k_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__3));
v___x_87_ = lean_name_eq(v_k_83_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; uint8_t v___x_89_; 
v___x_88_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___closed__5));
v___x_89_ = lean_name_eq(v_k_83_, v___x_88_);
lean_dec(v_k_83_);
if (v___x_89_ == 0)
{
lean_dec(v_letDeclArg_82_);
return v___x_89_;
}
else
{
lean_object* v___x_90_; lean_object* v_binders_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_90_ = lean_unsigned_to_nat(1u);
v_binders_91_ = l_Lean_Syntax_getArg(v_letDeclArg_82_, v___x_90_);
lean_dec(v_letDeclArg_82_);
v___x_92_ = lean_unsigned_to_nat(0u);
v___x_93_ = l_Lean_Syntax_getNumArgs(v_binders_91_);
lean_dec(v_binders_91_);
v___x_94_ = lean_nat_dec_lt(v___x_92_, v___x_93_);
lean_dec(v___x_93_);
return v___x_94_;
}
}
else
{
lean_dec(v_k_83_);
lean_dec(v_letDeclArg_82_);
return v___x_87_;
}
}
else
{
uint8_t v___x_95_; 
lean_dec(v_k_83_);
lean_dec(v_letDeclArg_82_);
v___x_95_ = 0;
return v___x_95_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders___boxed(lean_object* v_letDeclArg_96_){
_start:
{
uint8_t v_res_97_; lean_object* v_r_98_; 
v_res_97_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders(v_letDeclArg_96_);
v_r_98_ = lean_box(v_res_97_);
return v_r_98_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclHasBinders(lean_object* v_letDecl_99_){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = l_Lean_Syntax_getArg(v_letDecl_99_, v___x_100_);
v___x_102_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclArgHasBinders(v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclHasBinders___boxed(lean_object* v_letDecl_103_){
_start:
{
uint8_t v_res_104_; lean_object* v_r_105_; 
v_res_104_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclHasBinders(v_letDecl_103_);
lean_dec(v_letDecl_103_);
v_r_105_ = lean_box(v_res_104_);
return v_r_105_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder(lean_object* v_stx_136_){
_start:
{
lean_object* v_k_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
lean_inc(v_stx_136_);
v_k_137_ = l_Lean_Syntax_getKind(v_stx_136_);
v___x_138_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__1));
v___x_139_ = lean_name_eq(v_k_137_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; uint8_t v___x_141_; 
v___x_140_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__3));
v___x_141_ = lean_name_eq(v_k_137_, v___x_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__5));
v___x_143_ = lean_name_eq(v_k_137_, v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_144_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__7));
v___x_145_ = lean_name_eq(v_k_137_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_146_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___closed__9));
v___x_147_ = lean_name_eq(v_k_137_, v___x_146_);
lean_dec(v_k_137_);
if (v___x_147_ == 0)
{
lean_dec(v_stx_136_);
return v___x_147_;
}
else
{
uint8_t v___x_148_; 
v___x_148_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_letDeclHasBinders(v_stx_136_);
lean_dec(v_stx_136_);
return v___x_148_;
}
}
else
{
lean_dec(v_k_137_);
lean_dec(v_stx_136_);
return v___x_145_;
}
}
else
{
lean_dec(v_k_137_);
lean_dec(v_stx_136_);
return v___x_143_;
}
}
else
{
lean_dec(v_k_137_);
lean_dec(v_stx_136_);
return v___x_141_;
}
}
else
{
lean_dec(v_k_137_);
lean_dec(v_stx_136_);
return v___x_139_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder___boxed(lean_object* v_stx_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder(v_stx_149_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(lean_object* v_x_164_){
_start:
{
if (lean_obj_tag(v_x_164_) == 1)
{
lean_object* v_kind_165_; lean_object* v_args_166_; uint8_t v___x_167_; 
v_kind_165_ = lean_ctor_get(v_x_164_, 1);
v_args_166_ = lean_ctor_get(v_x_164_, 2);
v___x_167_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(v_kind_165_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_168_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1));
v___x_169_ = lean_name_eq(v_kind_165_, v___x_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_170_ = lean_box(0);
v___x_178_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3));
v___x_179_ = lean_name_eq(v_kind_165_, v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5));
v___x_181_ = lean_name_eq(v_kind_165_, v___x_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = lean_array_get_size(v_args_166_);
v___x_184_ = lean_nat_dec_lt(v___x_182_, v___x_183_);
if (v___x_184_ == 0)
{
return v___x_184_;
}
else
{
if (v___x_184_ == 0)
{
return v___x_184_;
}
else
{
size_t v___x_185_; size_t v___x_186_; uint8_t v___x_187_; 
v___x_185_ = ((size_t)0ULL);
v___x_186_ = lean_usize_of_nat(v___x_183_);
v___x_187_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift_spec__0(v_args_166_, v___x_185_, v___x_186_);
return v___x_187_;
}
}
}
else
{
goto v___jp_171_;
}
}
else
{
goto v___jp_171_;
}
v___jp_171_:
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_172_ = lean_unsigned_to_nat(2u);
v___x_173_ = lean_array_get_size(v_args_166_);
v___x_174_ = lean_nat_dec_le(v___x_172_, v___x_173_);
if (v___x_174_ == 0)
{
return v___x_169_;
}
else
{
lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_175_ = lean_unsigned_to_nat(1u);
v___x_176_ = lean_array_get_borrowed(v___x_170_, v_args_166_, v___x_175_);
v_x_164_ = v___x_176_;
goto _start;
}
}
}
else
{
return v___x_169_;
}
}
else
{
uint8_t v___x_188_; 
v___x_188_ = 0;
return v___x_188_;
}
}
else
{
uint8_t v___x_189_; 
v___x_189_ = 0;
return v___x_189_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift_spec__0(lean_object* v_as_190_, size_t v_i_191_, size_t v_stop_192_){
_start:
{
uint8_t v___x_193_; 
v___x_193_ = lean_usize_dec_eq(v_i_191_, v_stop_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_194_ = lean_array_uget_borrowed(v_as_190_, v_i_191_);
v___x_195_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(v___x_194_);
if (v___x_195_ == 0)
{
size_t v___x_196_; size_t v___x_197_; 
v___x_196_ = ((size_t)1ULL);
v___x_197_ = lean_usize_add(v_i_191_, v___x_196_);
v_i_191_ = v___x_197_;
goto _start;
}
else
{
return v___x_195_;
}
}
else
{
uint8_t v___x_199_; 
v___x_199_ = 0;
return v___x_199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift_spec__0___boxed(lean_object* v_as_200_, lean_object* v_i_201_, lean_object* v_stop_202_){
_start:
{
size_t v_i_boxed_203_; size_t v_stop_boxed_204_; uint8_t v_res_205_; lean_object* v_r_206_; 
v_i_boxed_203_ = lean_unbox_usize(v_i_201_);
lean_dec(v_i_201_);
v_stop_boxed_204_ = lean_unbox_usize(v_stop_202_);
lean_dec(v_stop_202_);
v_res_205_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift_spec__0(v_as_200_, v_i_boxed_203_, v_stop_boxed_204_);
lean_dec_ref(v_as_200_);
v_r_206_ = lean_box(v_res_205_);
return v_r_206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___boxed(lean_object* v_x_207_){
_start:
{
uint8_t v_res_208_; lean_object* v_r_209_; 
v_res_208_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(v_x_207_);
lean_dec(v_x_207_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(lean_object* v_val_210_, uint8_t v_canonical_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_ref_215_; lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v_tag_218_; 
v_ref_215_ = lean_ctor_get(v___y_213_, 2);
v___x_216_ = l_Lean_mkIdentFrom(v_ref_215_, v_val_210_, v_canonical_211_);
v___x_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
lean_ctor_set(v___x_217_, 1, v___y_212_);
v_tag_218_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg___boxed(lean_object* v_val_219_, lean_object* v_canonical_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
uint8_t v_canonical_boxed_224_; lean_object* v_res_225_; 
v_canonical_boxed_224_ = lean_unbox(v_canonical_220_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v_val_219_, v_canonical_boxed_224_, v___y_221_, v___y_222_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec_ref(v___y_222_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1(lean_object* v_val_226_, uint8_t v_canonical_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
return l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v_val_226_, v_canonical_227_, v___y_228_, v___y_233_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___boxed(lean_object* v_val_238_, lean_object* v_canonical_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
uint8_t v_canonical_boxed_248_; lean_object* v_res_249_; 
v_canonical_boxed_248_ = lean_unbox(v_canonical_239_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1(v_val_238_, v_canonical_boxed_248_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_);
v_res_249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_249_, 0, _res.v0);
}
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
return v_res_249_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(lean_object* v_keys_250_, lean_object* v_k_251_, uint8_t v_miss_252_, size_t v_i_253_){
_start:
{
size_t v___x_254_; uint8_t v___x_255_; 
v___x_254_ = lean_array_size(v_keys_250_);
v___x_255_ = lean_usize_dec_lt(v_i_253_, v___x_254_);
if (v___x_255_ == 0)
{
return v_miss_252_;
}
else
{
lean_object* v_key_256_; uint8_t v___x_257_; 
v_key_256_ = lean_array_uget_borrowed(v_keys_250_, v_i_253_);
v___x_257_ = lean_name_eq(v_k_251_, v_key_256_);
if (v___x_257_ == 0)
{
size_t v___x_258_; size_t v___x_259_; 
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_i_253_, v___x_258_);
v_i_253_ = v___x_259_;
goto _start;
}
else
{
return v___x_257_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_keys_261_, lean_object* v_k_262_, lean_object* v_miss_263_, lean_object* v_i_264_){
_start:
{
uint8_t v_miss_boxed_265_; size_t v_i_boxed_266_; uint8_t v_res_267_; lean_object* v_r_268_; 
v_miss_boxed_265_ = lean_unbox(v_miss_263_);
v_i_boxed_266_ = lean_unbox_usize(v_i_264_);
lean_dec(v_i_264_);
v_res_267_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_keys_261_, v_k_262_, v_miss_boxed_265_, v_i_boxed_266_);
lean_dec(v_k_262_);
lean_dec_ref(v_keys_261_);
v_r_268_ = lean_box(v_res_267_);
return v_r_268_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(lean_object* v_x_269_, size_t v_x_270_, lean_object* v_x_271_){
_start:
{
if (lean_ptr_tag(v_x_269_) == 0)
{
lean_object* v_es_272_; lean_object* v___x_273_; size_t v___x_274_; size_t v___x_275_; lean_object* v_j_276_; lean_object* v___x_277_; 
v_es_272_ = lean_ctor_get(v_x_269_, 0);
v___x_273_ = lean_box(2);
v___x_274_ = ((size_t)31ULL);
v___x_275_ = lean_usize_land(v_x_270_, v___x_274_);
v_j_276_ = lean_usize_to_nat(v___x_275_);
v___x_277_ = lean_array_get_borrowed(v___x_273_, v_es_272_, v_j_276_);
lean_dec(v_j_276_);
switch(lean_obj_tag(v___x_277_))
{
case 0:
{
lean_object* v_key_278_; uint8_t v___x_279_; 
v_key_278_ = lean_ctor_get(v___x_277_, 0);
v___x_279_ = lean_name_eq(v_x_271_, v_key_278_);
return v___x_279_;
}
case 1:
{
lean_object* v_node_280_; size_t v___x_281_; size_t v___x_282_; 
v_node_280_ = lean_ctor_get(v___x_277_, 0);
v___x_281_ = ((size_t)5ULL);
v___x_282_ = lean_usize_shift_right(v_x_270_, v___x_281_);
v_x_269_ = v_node_280_;
v_x_270_ = v___x_282_;
goto _start;
}
case 2:
{
uint8_t v___x_284_; 
v___x_284_ = 0;
return v___x_284_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_285_; uint8_t v___x_286_; size_t v_i_287_; uint8_t v___x_288_; 
v_ks_285_ = lean_ctor_get(v_x_269_, 0);
v___x_286_ = 0;
v_i_287_ = ((size_t)0ULL);
v___x_288_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_ks_285_, v_x_271_, v___x_286_, v_i_287_);
return v___x_288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg___boxed(lean_object* v_x_289_, lean_object* v_x_290_, lean_object* v_x_291_){
_start:
{
size_t v_x_16523__boxed_292_; uint8_t v_res_293_; lean_object* v_r_294_; 
v_x_16523__boxed_292_ = lean_unbox_usize(v_x_290_);
lean_dec(v_x_290_);
v_res_293_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_289_, v_x_16523__boxed_292_, v_x_291_);
lean_dec(v_x_291_);
lean_dec_ref(v_x_289_);
v_r_294_ = lean_box(v_res_293_);
return v_r_294_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(lean_object* v_x_295_, lean_object* v_x_296_){
_start:
{
uint64_t v___y_298_; 
if (lean_obj_tag(v_x_296_) == 0)
{
uint64_t v___x_301_; 
v___x_301_ = 1723ULL;
v___y_298_ = v___x_301_;
goto v___jp_297_;
}
else
{
uint64_t v_hash_302_; 
v_hash_302_ = lean_ctor_get_uint64(v_x_296_, sizeof(void*)*2);
v___y_298_ = v_hash_302_;
goto v___jp_297_;
}
v___jp_297_:
{
size_t v___x_299_; uint8_t v___x_300_; 
v___x_299_ = lean_uint64_to_usize(v___y_298_);
v___x_300_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_295_, v___x_299_, v_x_296_);
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg___boxed(lean_object* v_x_303_, lean_object* v_x_304_){
_start:
{
uint8_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_x_303_, v_x_304_);
lean_dec(v_x_304_);
lean_dec_ref(v_x_303_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(size_t v_sz_307_, size_t v_i_308_, lean_object* v_bs_309_){
_start:
{
uint8_t v___x_310_; 
v___x_310_ = lean_usize_dec_lt(v_i_308_, v_sz_307_);
if (v___x_310_ == 0)
{
return v_bs_309_;
}
else
{
lean_object* v_v_311_; lean_object* v_fst_312_; lean_object* v___x_313_; lean_object* v_bs_x27_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v___x_317_; 
v_v_311_ = lean_array_uget_borrowed(v_bs_309_, v_i_308_);
v_fst_312_ = lean_ctor_get(v_v_311_, 0);
lean_inc(v_fst_312_);
v___x_313_ = lean_unsigned_to_nat(0u);
v_bs_x27_314_ = lean_array_uset(v_bs_309_, v_i_308_, v___x_313_);
v___x_315_ = ((size_t)1ULL);
v___x_316_ = lean_usize_add(v_i_308_, v___x_315_);
v___x_317_ = lean_array_uset(v_bs_x27_314_, v_i_308_, v_fst_312_);
v_i_308_ = v___x_316_;
v_bs_309_ = v___x_317_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5___boxed(lean_object* v_sz_319_, lean_object* v_i_320_, lean_object* v_bs_321_){
_start:
{
size_t v_sz_boxed_322_; size_t v_i_boxed_323_; lean_object* v_res_324_; 
v_sz_boxed_322_ = lean_unbox_usize(v_sz_319_);
lean_dec(v_sz_319_);
v_i_boxed_323_ = lean_unbox_usize(v_i_320_);
lean_dec(v_i_320_);
v_res_324_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(v_sz_boxed_322_, v_i_boxed_323_, v_bs_321_);
return v_res_324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(lean_object* v_msgData_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
lean_object* v___x_331_; lean_object* v_env_332_; uint8_t v___x_333_; lean_object* v_env_334_; lean_object* v___x_335_; lean_object* v_toCold_336_; lean_object* v_mctx_337_; lean_object* v_lctx_338_; lean_object* v_options_339_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v_tag_342_; 
v___x_331_ = lean_st_ref_get(v___y_329_);
v_env_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc_ref(v_env_332_);
lean_dec(v___x_331_);
v___x_333_ = 0;
v_env_334_ = l_Lean_Environment_setRecordingDeps(v_env_332_, v___x_333_);
v___x_335_ = lean_st_ref_get(v___y_327_);
v_toCold_336_ = lean_ctor_get(v___y_328_, 0);
v_mctx_337_ = lean_ctor_get(v___x_335_, 0);
lean_inc_ref(v_mctx_337_);
lean_dec(v___x_335_);
v_lctx_338_ = lean_ctor_get(v___y_326_, 2);
v_options_339_ = lean_ctor_get(v_toCold_336_, 2);
lean_inc_ref(v_options_339_);
lean_inc_ref(v_lctx_338_);
v___x_340_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_340_, 0, v_env_334_);
lean_ctor_set(v___x_340_, 1, v_mctx_337_);
lean_ctor_set(v___x_340_, 2, v_lctx_338_);
lean_ctor_set(v___x_340_, 3, v_options_339_);
v___x_341_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v_msgData_325_);
v_tag_342_ = 0;
struct lean_results_1 _res = {v___x_341_, v_tag_342_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6___boxed(lean_object* v_msgData_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(v_msgData_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
return v_res_349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(lean_object* v_msg_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v_ref_356_; lean_object* v___y_357_; uint8_t v___y_358_; lean_object* v___x_359_; uint8_t v_tag_360_; 
v_ref_356_ = lean_ctor_get(v___y_353_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(v_msg_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
lean_inc(v_ref_356_);
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v_ref_356_);
lean_ctor_set(v___x_359_, 1, v___y_357_);
v_tag_360_ = 1;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg___boxed(lean_object* v_msg_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v_res_367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_367_, 0, _res.v0);
}
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(lean_object* v_ref_368_, lean_object* v_msg_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v_toCold_378_; lean_object* v_currRecDepth_379_; lean_object* v_ref_380_; uint16_t v_optionFlags_381_; uint8_t v_suppressElabErrors_382_; uint8_t v_checkDeprecated_383_; uint8_t v_isRecordingDeps_384_; lean_object* v_ref_385_; lean_object* v___x_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v_toCold_378_ = lean_ctor_get(v___y_375_, 0);
v_currRecDepth_379_ = lean_ctor_get(v___y_375_, 1);
v_ref_380_ = lean_ctor_get(v___y_375_, 2);
v_optionFlags_381_ = lean_ctor_get_uint16(v___y_375_, sizeof(void*)*3);
v_suppressElabErrors_382_ = lean_ctor_get_uint8(v___y_375_, sizeof(void*)*3 + 2);
v_checkDeprecated_383_ = lean_ctor_get_uint8(v___y_375_, sizeof(void*)*3 + 3);
v_isRecordingDeps_384_ = lean_ctor_get_uint8(v___y_375_, sizeof(void*)*3 + 4);
v_ref_385_ = l_Lean_replaceRef(v_ref_368_, v_ref_380_);
lean_inc(v_currRecDepth_379_);
lean_inc_ref(v_toCold_378_);
v___x_386_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_386_, 0, v_toCold_378_);
lean_ctor_set(v___x_386_, 1, v_currRecDepth_379_);
lean_ctor_set(v___x_386_, 2, v_ref_385_);
lean_ctor_set_uint16(v___x_386_, sizeof(void*)*3, v_optionFlags_381_);
lean_ctor_set_uint8(v___x_386_, sizeof(void*)*3 + 2, v_suppressElabErrors_382_);
lean_ctor_set_uint8(v___x_386_, sizeof(void*)*3 + 3, v_checkDeprecated_383_);
lean_ctor_set_uint8(v___x_386_, sizeof(void*)*3 + 4, v_isRecordingDeps_384_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_369_, v___y_373_, v___y_374_, v___x_386_, v___y_376_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
lean_dec_ref_known(v___x_386_, 3);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg___boxed(lean_object* v_ref_389_, lean_object* v_msg_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_ref_389_, v_msg_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v_ref_389_);
return v_res_399_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0));
v___x_402_ = l_Lean_stringToMessageData(v___x_401_);
return v___x_402_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2));
v___x_405_ = l_Lean_stringToMessageData(v___x_404_);
return v___x_405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(uint8_t v_inBinder_406_, lean_object* v___f_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_x_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
if (v_inBinder_406_ == 0)
{
lean_object* v___x_417_; lean_object* v___x_418_; 
lean_dec(v_x_413_);
v___x_417_ = lean_box(0);
lean_inc(v_a_412_);
lean_inc_ref(v_a_411_);
lean_inc(v_a_410_);
lean_inc_ref(v_a_409_);
v___x_418_ = lean_apply_9(v___f_407_, v___x_417_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v___y_414_, v___y_415_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_418_);
lean_dec_ref(v___x_418_);
return _res;
}
else
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___y_424_; uint8_t v___y_425_; 
v___x_419_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1);
lean_inc(v_x_413_);
v___x_420_ = l_Lean_MessageData_ofSyntax(v_x_413_);
v___x_421_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_421_, 0, v___x_419_);
lean_ctor_set(v___x_421_, 1, v___x_420_);
v___x_422_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3);
v___x_423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_421_);
lean_ctor_set(v___x_423_, 1, v___x_422_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_x_413_, v___x_423_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v___y_414_, v___y_415_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
lean_dec_ref(v_a_408_);
lean_dec(v_x_413_);
if (v___y_425_ == 0)
{
lean_object* v_fst_426_; lean_object* v_snd_427_; lean_object* v___x_428_; 
v_fst_426_ = lean_ctor_get(v___y_424_, 0);
lean_inc(v_fst_426_);
v_snd_427_ = lean_ctor_get(v___y_424_, 1);
lean_inc(v_snd_427_);
lean_dec(v___y_424_);
lean_inc(v_a_412_);
lean_inc_ref(v_a_411_);
lean_inc(v_a_410_);
lean_inc_ref(v_a_409_);
v___x_428_ = lean_apply_9(v___f_407_, v_fst_426_, v_snd_427_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v___y_414_, v___y_415_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_428_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_428_);
lean_dec_ref(v___x_428_);
return _res;
}
else
{
uint8_t v_tag_429_; 
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec_ref(v___f_407_);
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_424_, v_tag_429_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed(lean_object* v_inBinder_430_, lean_object* v___f_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_x_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
uint8_t v_inBinder_boxed_441_; lean_object* v_res_442_; 
v_inBinder_boxed_441_ = lean_unbox(v_inBinder_430_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(v_inBinder_boxed_441_, v___f_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_x_437_, v___y_438_, v___y_439_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
return v_res_442_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(lean_object* v_xs_443_, lean_object* v_ys_444_, lean_object* v_x_445_){
_start:
{
lean_object* v_zero_446_; uint8_t v_isZero_447_; 
v_zero_446_ = lean_unsigned_to_nat(0u);
v_isZero_447_ = lean_nat_dec_eq(v_x_445_, v_zero_446_);
if (v_isZero_447_ == 1)
{
lean_dec(v_x_445_);
return v_isZero_447_;
}
else
{
lean_object* v_one_448_; lean_object* v_n_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_one_448_ = lean_unsigned_to_nat(1u);
v_n_449_ = lean_nat_sub(v_x_445_, v_one_448_);
lean_dec(v_x_445_);
v___x_450_ = lean_array_fget_borrowed(v_xs_443_, v_n_449_);
v___x_451_ = lean_array_fget_borrowed(v_ys_444_, v_n_449_);
v___x_452_ = l_Lean_Syntax_structEq(v___x_450_, v___x_451_);
if (v___x_452_ == 0)
{
lean_dec(v_n_449_);
return v___x_452_;
}
else
{
v_x_445_ = v_n_449_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg___boxed(lean_object* v_xs_454_, lean_object* v_ys_455_, lean_object* v_x_456_){
_start:
{
uint8_t v_res_457_; lean_object* v_r_458_; 
v_res_457_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_xs_454_, v_ys_455_, v_x_456_);
lean_dec_ref(v_ys_455_);
lean_dec_ref(v_xs_454_);
v_r_458_ = lean_box(v_res_457_);
return v_r_458_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(lean_object* v_snd_459_, uint8_t v___x_460_, lean_object* v_as_461_, size_t v_i_462_, size_t v_stop_463_){
_start:
{
uint8_t v___x_468_; 
v___x_468_ = lean_usize_dec_eq(v_i_462_, v_stop_463_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; lean_object* v_snd_470_; uint8_t v___x_471_; uint8_t v___y_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_469_ = lean_array_uget_borrowed(v_as_461_, v_i_462_);
v_snd_470_ = lean_ctor_get(v___x_469_, 1);
v___x_471_ = 1;
v___x_474_ = lean_array_get_size(v_snd_470_);
v___x_475_ = lean_array_get_size(v_snd_459_);
v___x_476_ = lean_nat_dec_eq(v___x_474_, v___x_475_);
if (v___x_476_ == 0)
{
v___y_473_ = v___x_460_;
goto v___jp_472_;
}
else
{
uint8_t v___x_477_; 
v___x_477_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_snd_470_, v_snd_459_, v___x_474_);
if (v___x_477_ == 0)
{
v___y_473_ = v___x_460_;
goto v___jp_472_;
}
else
{
goto v___jp_464_;
}
}
v___jp_472_:
{
if (v___y_473_ == 0)
{
goto v___jp_464_;
}
else
{
return v___x_471_;
}
}
}
else
{
uint8_t v___x_478_; 
v___x_478_ = 0;
return v___x_478_;
}
v___jp_464_:
{
size_t v___x_465_; size_t v___x_466_; 
v___x_465_ = ((size_t)1ULL);
v___x_466_ = lean_usize_add(v_i_462_, v___x_465_);
v_i_462_ = v___x_466_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7___boxed(lean_object* v_snd_479_, lean_object* v___x_480_, lean_object* v_as_481_, lean_object* v_i_482_, lean_object* v_stop_483_){
_start:
{
uint8_t v___x_16756__boxed_484_; size_t v_i_boxed_485_; size_t v_stop_boxed_486_; uint8_t v_res_487_; lean_object* v_r_488_; 
v___x_16756__boxed_484_ = lean_unbox(v___x_480_);
v_i_boxed_485_ = lean_unbox_usize(v_i_482_);
lean_dec(v_i_482_);
v_stop_boxed_486_ = lean_unbox_usize(v_stop_483_);
lean_dec(v_stop_483_);
v_res_487_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(v_snd_479_, v___x_16756__boxed_484_, v_as_481_, v_i_boxed_485_, v_stop_boxed_486_);
lean_dec_ref(v_as_481_);
lean_dec_ref(v_snd_479_);
v_r_488_ = lean_box(v_res_487_);
return v_r_488_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4(void){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l_Array_mkArray0___redArg();
return v___x_497_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(lean_object* v_baseId_505_, uint8_t v___y_506_, lean_object* v___x_507_, lean_object* v___x_508_, lean_object* v___x_509_, lean_object* v___x_510_, lean_object* v_args_511_, uint8_t v_inQuot_512_, uint8_t v_inBinder_513_, lean_object* v_____r_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_){
_start:
{
lean_object* v_act_524_; lean_object* v___y_525_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___y_562_; uint8_t v___y_563_; 
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_array_get_borrowed(v___x_510_, v_args_511_, v___x_560_);
lean_inc(v___x_561_);
lean_inc(v_baseId_505_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_505_, v_inQuot_512_, v_inBinder_513_, v___x_561_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v___y_562_ = _res.v0;
v___y_563_ = _res.v1;
}
if (v___y_563_ == 0)
{
lean_object* v_fst_564_; lean_object* v_snd_565_; lean_object* v___x_566_; uint8_t v___y_568_; lean_object* v_env_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_fst_564_ = lean_ctor_get(v___y_562_, 0);
lean_inc(v_fst_564_);
v_snd_565_ = lean_ctor_get(v___y_562_, 1);
lean_inc(v_snd_565_);
lean_dec(v___y_562_);
v___x_566_ = lean_st_ref_get(v___y_521_);
v_env_574_ = lean_ctor_get(v___x_566_, 0);
lean_inc_ref(v_env_574_);
lean_dec(v___x_566_);
v___x_575_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__10));
v___x_576_ = l_Lean_Parser_getParserCategory_x3f(v_env_574_, v___x_575_);
lean_dec_ref(v_env_574_);
if (!lean_is_scalar(v___x_576_))
{
lean_object* v_val_577_; lean_object* v_kinds_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v_val_577_ = lean_ctor_get(v___x_576_, 0);
lean_inc(v_val_577_);
lean_dec_ref_known(v___x_576_, 1);
v_kinds_578_ = lean_ctor_get(v_val_577_, 1);
lean_inc_ref(v_kinds_578_);
lean_dec(v_val_577_);
lean_inc(v_fst_564_);
v___x_579_ = l_Lean_Syntax_getKind(v_fst_564_);
v___x_580_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_kinds_578_, v___x_579_);
lean_dec(v___x_579_);
lean_dec_ref(v_kinds_578_);
v___y_568_ = v___x_580_;
goto v___jp_567_;
}
else
{
v___y_568_ = v___y_506_;
goto v___jp_567_;
}
v___jp_567_:
{
if (v___y_568_ == 0)
{
lean_object* v_ref_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v_ref_569_ = lean_ctor_get(v___y_520_, 2);
v___x_570_ = l_Lean_SourceInfo_fromRef(v_ref_569_, v___y_568_);
v___x_571_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__8));
lean_inc_ref(v___x_509_);
lean_inc_ref(v___x_508_);
lean_inc_ref(v___x_507_);
v___x_572_ = l_Lean_Name_mkStr4(v___x_507_, v___x_508_, v___x_509_, v___x_571_);
v___x_573_ = l_Lean_Syntax_node1(v___x_570_, v___x_572_, v_fst_564_);
v_act_524_ = v___x_573_;
v___y_525_ = v_snd_565_;
goto v___jp_523_;
}
else
{
v_act_524_ = v_fst_564_;
v___y_525_ = v_snd_565_;
goto v___jp_523_;
}
}
}
else
{
lean_dec_ref(v___x_509_);
lean_dec_ref(v___x_508_);
lean_dec_ref(v___x_507_);
lean_dec(v_baseId_505_);
struct lean_results_1 _res = {v___y_562_, v___y_563_};
return _res;
}
v___jp_523_:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___y_528_; uint8_t v___y_529_; 
v___x_526_ = lean_array_get_size(v___y_525_);
v___x_527_ = l_Lean_Name_num___override(v_baseId_505_, v___x_526_);
{
struct lean_results_1 _res = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v___x_527_, v___y_506_, v___y_525_, v___y_520_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
if (v___y_529_ == 0)
{
lean_object* v_fst_530_; lean_object* v_snd_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_558_; 
v_fst_530_ = lean_ctor_get(v___y_528_, 0);
v_snd_531_ = lean_ctor_get(v___y_528_, 1);
v_isSharedCheck_558_ = !lean_is_exclusive(v___y_528_);
if (v_isSharedCheck_558_ == 0)
{
v___x_533_ = v___y_528_;
v_isShared_534_ = v_isSharedCheck_558_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_snd_531_);
lean_inc(v_fst_530_);
lean_dec(v___y_528_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_558_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v_ref_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_555_; 
v_ref_535_ = lean_ctor_get(v___y_520_, 2);
v___x_536_ = l_Lean_SourceInfo_fromRef(v_ref_535_, v___y_506_);
v___x_537_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__0));
lean_inc_ref_n(v___x_509_, 2);
lean_inc_ref_n(v___x_508_, 2);
lean_inc_ref_n(v___x_507_, 2);
v___x_538_ = l_Lean_Name_mkStr4(v___x_507_, v___x_508_, v___x_509_, v___x_537_);
v___x_539_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__1));
lean_inc_n(v___x_536_, 5);
v___x_540_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_540_, 0, v___x_536_);
lean_ctor_set(v___x_540_, 1, v___x_539_);
v___x_541_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__3));
v___x_542_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4);
v___x_543_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_543_, 0, v___x_536_);
lean_ctor_set(v___x_543_, 1, v___x_541_);
lean_ctor_set(v___x_543_, 2, v___x_542_);
v___x_544_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__5));
v___x_545_ = l_Lean_Name_mkStr4(v___x_507_, v___x_508_, v___x_509_, v___x_544_);
lean_inc_ref_n(v___x_543_, 2);
v___x_546_ = l_Lean_Syntax_node1(v___x_536_, v___x_545_, v___x_543_);
v___x_547_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__6));
v___x_548_ = l_Lean_Name_mkStr4(v___x_507_, v___x_508_, v___x_509_, v___x_547_);
v___x_549_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__7));
v___x_550_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_550_, 0, v___x_536_);
lean_ctor_set(v___x_550_, 1, v___x_549_);
lean_inc(v_fst_530_);
v___x_551_ = l_Lean_Syntax_node4(v___x_536_, v___x_548_, v_fst_530_, v___x_543_, v___x_550_, v_act_524_);
v___x_552_ = l_Lean_Syntax_node4(v___x_536_, v___x_538_, v___x_540_, v___x_543_, v___x_546_, v___x_551_);
v___x_553_ = lean_array_push(v_snd_531_, v___x_552_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 1, v___x_553_);
v___x_555_ = v___x_533_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_fst_530_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v___x_553_);
v___x_555_ = v_reuseFailAlloc_557_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
uint8_t v_tag_556_; 
v_tag_556_ = 0;
struct lean_results_1 _res = {v___x_555_, v_tag_556_};
return _res;
}
}
}
else
{
uint8_t v_tag_559_; 
lean_dec(v_act_524_);
lean_dec_ref(v___x_509_);
lean_dec_ref(v___x_508_);
lean_dec_ref(v___x_507_);
v_tag_559_ = 1;
struct lean_results_1 _res = {v___y_528_, v_tag_559_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed(lean_object** _args){
lean_object* v_baseId_581_ = _args[0];
lean_object* v___y_582_ = _args[1];
lean_object* v___x_583_ = _args[2];
lean_object* v___x_584_ = _args[3];
lean_object* v___x_585_ = _args[4];
lean_object* v___x_586_ = _args[5];
lean_object* v_args_587_ = _args[6];
lean_object* v_inQuot_588_ = _args[7];
lean_object* v_inBinder_589_ = _args[8];
lean_object* v_____r_590_ = _args[9];
lean_object* v___y_591_ = _args[10];
lean_object* v___y_592_ = _args[11];
lean_object* v___y_593_ = _args[12];
lean_object* v___y_594_ = _args[13];
lean_object* v___y_595_ = _args[14];
lean_object* v___y_596_ = _args[15];
lean_object* v___y_597_ = _args[16];
lean_object* v___y_598_ = _args[17];
_start:
{
uint8_t v___y_16930__boxed_599_; uint8_t v_inQuot_boxed_600_; uint8_t v_inBinder_boxed_601_; lean_object* v_res_602_; 
v___y_16930__boxed_599_ = lean_unbox(v___y_582_);
v_inQuot_boxed_600_ = lean_unbox(v_inQuot_588_);
v_inBinder_boxed_601_ = lean_unbox(v_inBinder_589_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(v_baseId_581_, v___y_16930__boxed_599_, v___x_583_, v___x_584_, v___x_585_, v___x_586_, v_args_587_, v_inQuot_boxed_600_, v_inBinder_boxed_601_, v_____r_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
lean_dec_ref(v_args_587_);
lean_dec(v___x_586_);
return v_res_602_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2(void){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = l_Array_instInhabited___redArg();
return v___x_603_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3(void){
_start:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_604_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2);
v___x_605_ = lean_box(0);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
lean_ctor_set(v___x_606_, 1, v___x_604_);
return v___x_606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(lean_object* v_baseId_609_, uint8_t v_inQuot_610_, uint8_t v_inBinder_611_, size_t v_sz_612_, size_t v_i_613_, lean_object* v_bs_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
uint8_t v___x_623_; 
v___x_623_ = lean_usize_dec_lt(v_i_613_, v_sz_612_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; uint8_t v_tag_625_; 
lean_dec(v_baseId_609_);
v___x_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_624_, 0, v_bs_614_);
lean_ctor_set(v___x_624_, 1, v___y_615_);
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
else
{
lean_object* v_v_626_; lean_object* v___x_627_; lean_object* v_bs_x27_628_; lean_object* v___x_629_; lean_object* v___y_630_; uint8_t v___y_631_; 
v_v_626_ = lean_array_uget(v_bs_614_, v_i_613_);
v___x_627_ = lean_unsigned_to_nat(0u);
v_bs_x27_628_ = lean_array_uset(v_bs_614_, v_i_613_, v___x_627_);
v___x_629_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
lean_inc(v_baseId_609_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_609_, v_inQuot_610_, v_inBinder_611_, v_v_626_, v___x_629_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
size_t v___x_632_; size_t v___x_633_; lean_object* v___x_634_; 
v___x_632_ = ((size_t)1ULL);
v___x_633_ = lean_usize_add(v_i_613_, v___x_632_);
v___x_634_ = lean_array_uset(v_bs_x27_628_, v_i_613_, v___y_630_);
v_i_613_ = v___x_633_;
v_bs_614_ = v___x_634_;
goto _start;
}
else
{
uint8_t v_tag_637_; 
lean_dec_ref(v_bs_x27_628_);
lean_dec_ref(v___y_615_);
lean_dec(v_baseId_609_);
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_637_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5(void){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_639_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4));
v___x_640_ = l_Lean_stringToMessageData(v___x_639_);
return v___x_640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(lean_object* v_baseId_641_, uint8_t v_inQuot_642_, uint8_t v_inBinder_643_, lean_object* v_x_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
if (lean_obj_tag(v_x_644_) == 1)
{
lean_object* v_info_653_; lean_object* v_kind_654_; lean_object* v_args_655_; uint8_t v___y_657_; uint8_t v___y_658_; uint8_t v___y_676_; uint8_t v___y_679_; lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v_info_653_ = lean_ctor_get(v_x_644_, 0);
v_kind_654_ = lean_ctor_get(v_x_644_, 1);
v_args_655_ = lean_ctor_get(v_x_644_, 2);
v___x_698_ = lean_box(0);
v___x_699_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__1));
v___x_700_ = lean_name_eq(v_kind_654_, v___x_699_);
if (v___x_700_ == 0)
{
uint8_t v___x_701_; 
v___x_701_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(v_kind_654_);
if (v___x_701_ == 0)
{
uint8_t v___x_702_; uint8_t v___y_704_; uint8_t v___y_705_; uint8_t v___y_707_; uint8_t v___y_711_; uint8_t v___y_712_; uint8_t v___y_713_; uint8_t v___y_715_; uint8_t v___y_716_; uint8_t v___y_719_; uint8_t v___y_723_; lean_object* v___x_739_; lean_object* v___x_740_; uint8_t v___x_741_; 
lean_inc_ref(v_args_655_);
lean_inc(v_kind_654_);
lean_inc(v_info_653_);
v___x_702_ = 1;
v___x_739_ = lean_unsigned_to_nat(2u);
v___x_740_ = lean_array_get_size(v_args_655_);
v___x_741_ = lean_nat_dec_le(v___x_739_, v___x_740_);
if (v___x_741_ == 0)
{
v___y_723_ = v___x_701_;
goto v___jp_722_;
}
else
{
lean_object* v___x_742_; uint8_t v___x_743_; 
v___x_742_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3));
v___x_743_ = lean_name_eq(v_kind_654_, v___x_742_);
if (v___x_743_ == 0)
{
lean_object* v___x_744_; uint8_t v___x_745_; 
v___x_744_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5));
v___x_745_ = lean_name_eq(v_kind_654_, v___x_744_);
if (v___x_745_ == 0)
{
v___y_723_ = v___x_745_;
goto v___jp_722_;
}
else
{
v___y_707_ = v___x_745_;
goto v___jp_706_;
}
}
else
{
v___y_707_ = v___x_702_;
goto v___jp_706_;
}
}
v___jp_703_:
{
if (v_inQuot_642_ == 0)
{
goto v___jp_696_;
}
else
{
if (v___y_705_ == 0)
{
if (v___y_704_ == 0)
{
goto v___jp_696_;
}
else
{
lean_dec_ref_known(v_x_644_, 3);
v___y_679_ = v___x_702_;
goto v___jp_678_;
}
}
else
{
goto v___jp_696_;
}
}
}
v___jp_706_:
{
uint8_t v___x_708_; 
v___x_708_ = l_Lean_Syntax_isAntiquot(v_x_644_);
if (v___x_708_ == 0)
{
v___y_704_ = v___y_707_;
v___y_705_ = v___x_701_;
goto v___jp_703_;
}
else
{
uint8_t v___x_709_; 
v___x_709_ = l_Lean_Syntax_isEscapedAntiquot(v_x_644_);
if (v___x_709_ == 0)
{
v___y_704_ = v___y_707_;
v___y_705_ = v___y_707_;
goto v___jp_703_;
}
else
{
v___y_704_ = v___y_707_;
v___y_705_ = v___x_701_;
goto v___jp_703_;
}
}
}
v___jp_710_:
{
if (v_inQuot_642_ == 0)
{
v___y_676_ = v___y_713_;
goto v___jp_675_;
}
else
{
if (v___y_711_ == 0)
{
lean_dec_ref_known(v_x_644_, 3);
v___y_657_ = v___y_713_;
v___y_658_ = v___x_702_;
goto v___jp_656_;
}
else
{
if (v___y_712_ == 0)
{
v___y_676_ = v___y_713_;
goto v___jp_675_;
}
else
{
lean_dec_ref_known(v_x_644_, 3);
v___y_657_ = v___y_713_;
v___y_658_ = v___x_702_;
goto v___jp_656_;
}
}
}
}
v___jp_714_:
{
if (v_inBinder_643_ == 0)
{
if (v_inQuot_642_ == 0)
{
uint8_t v___x_717_; 
lean_inc_ref(v_x_644_);
v___x_717_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder(v_x_644_);
v___y_711_ = v___y_716_;
v___y_712_ = v___y_715_;
v___y_713_ = v___x_717_;
goto v___jp_710_;
}
else
{
v___y_711_ = v___y_716_;
v___y_712_ = v___y_715_;
v___y_713_ = v___x_701_;
goto v___jp_710_;
}
}
else
{
v___y_711_ = v___y_716_;
v___y_712_ = v___y_715_;
v___y_713_ = v___x_702_;
goto v___jp_710_;
}
}
v___jp_718_:
{
uint8_t v___x_720_; 
v___x_720_ = l_Lean_Syntax_isAntiquot(v_x_644_);
if (v___x_720_ == 0)
{
v___y_715_ = v___y_719_;
v___y_716_ = v___x_701_;
goto v___jp_714_;
}
else
{
uint8_t v___x_721_; 
v___x_721_ = l_Lean_Syntax_isEscapedAntiquot(v_x_644_);
if (v___x_721_ == 0)
{
v___y_715_ = v___y_719_;
v___y_716_ = v___x_720_;
goto v___jp_714_;
}
else
{
v___y_715_ = v___y_719_;
v___y_716_ = v___y_719_;
goto v___jp_714_;
}
}
}
v___jp_722_:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; uint8_t v___x_728_; 
v___x_724_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0));
v___x_725_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1));
v___x_726_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2));
v___x_727_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1));
v___x_728_ = lean_name_eq(v_kind_654_, v___x_727_);
if (v___x_728_ == 0)
{
v___y_719_ = v___x_701_;
goto v___jp_718_;
}
else
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___f_732_; lean_object* v___x_733_; lean_object* v___f_734_; 
v___x_729_ = lean_box(v___y_723_);
v___x_730_ = lean_box(v_inQuot_642_);
v___x_731_ = lean_box(v_inBinder_643_);
lean_inc_ref(v_args_655_);
lean_inc(v_baseId_641_);
v___f_732_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed), 18, 9);
lean_closure_set(v___f_732_, 0, v_baseId_641_);
lean_closure_set(v___f_732_, 1, v___x_729_);
lean_closure_set(v___f_732_, 2, v___x_724_);
lean_closure_set(v___f_732_, 3, v___x_725_);
lean_closure_set(v___f_732_, 4, v___x_726_);
lean_closure_set(v___f_732_, 5, v___x_698_);
lean_closure_set(v___f_732_, 6, v_args_655_);
lean_closure_set(v___f_732_, 7, v___x_730_);
lean_closure_set(v___f_732_, 8, v___x_731_);
v___x_733_ = lean_box(v_inBinder_643_);
lean_inc_ref(v_x_644_);
lean_inc(v_a_649_);
lean_inc_ref(v_a_648_);
lean_inc(v_a_647_);
lean_inc_ref(v_a_646_);
lean_inc_ref(v_a_645_);
v___f_734_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed), 11, 8);
lean_closure_set(v___f_734_, 0, v___x_733_);
lean_closure_set(v___f_734_, 1, v___f_732_);
lean_closure_set(v___f_734_, 2, v_a_645_);
lean_closure_set(v___f_734_, 3, v_a_646_);
lean_closure_set(v___f_734_, 4, v_a_647_);
lean_closure_set(v___f_734_, 5, v_a_648_);
lean_closure_set(v___f_734_, 6, v_a_649_);
lean_closure_set(v___f_734_, 7, v_x_644_);
if (v_inQuot_642_ == 0)
{
lean_dec_ref(v_args_655_);
lean_dec(v_kind_654_);
lean_dec(v_info_653_);
lean_dec_ref_known(v_x_644_, 3);
lean_dec_ref(v_a_645_);
lean_dec(v_baseId_641_);
return l_Lean_Core_withFreshMacroScope___redArg(v___f_734_, v_a_650_, v_a_651_);
}
else
{
if (v___y_723_ == 0)
{
lean_dec_ref(v___f_734_);
v___y_719_ = v___y_723_;
goto v___jp_718_;
}
else
{
lean_dec_ref(v_args_655_);
lean_dec(v_kind_654_);
lean_dec(v_info_653_);
lean_dec_ref_known(v_x_644_, 3);
lean_dec_ref(v_a_645_);
lean_dec(v_baseId_641_);
return l_Lean_Core_withFreshMacroScope___redArg(v___f_734_, v_a_650_, v_a_651_);
}
}
}
}
}
else
{
lean_object* v___x_746_; uint8_t v_tag_747_; 
lean_dec(v_baseId_641_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v_x_644_);
lean_ctor_set(v___x_746_, 1, v_a_645_);
v_tag_747_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_747_};
return _res;
}
}
else
{
lean_object* v___x_748_; lean_object* v___x_749_; size_t v_sz_750_; size_t v___x_751_; lean_object* v___y_752_; uint8_t v___y_753_; 
lean_inc(v_kind_654_);
lean_inc(v_info_653_);
v___x_748_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3);
v___x_749_ = l_Lean_Syntax_getArgs(v_x_644_);
v_sz_750_ = lean_array_size(v___x_749_);
v___x_751_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(v_baseId_641_, v_inQuot_642_, v_inBinder_643_, v_sz_750_, v___x_751_, v___x_749_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
v___y_752_ = _res.v0;
v___y_753_ = _res.v1;
}
if (v___y_753_ == 0)
{
lean_object* v_fst_754_; lean_object* v_snd_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_792_; 
v_fst_754_ = lean_ctor_get(v___y_752_, 0);
v_snd_755_ = lean_ctor_get(v___y_752_, 1);
v_isSharedCheck_792_ = !lean_is_exclusive(v___y_752_);
if (v_isSharedCheck_792_ == 0)
{
v___x_757_ = v___y_752_;
v_isShared_758_ = v_isSharedCheck_792_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_snd_755_);
lean_inc(v_fst_754_);
lean_dec(v___y_752_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_792_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v_snd_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_790_; 
v___x_759_ = lean_unsigned_to_nat(0u);
v___x_760_ = lean_array_get(v___x_748_, v_fst_754_, v___x_759_);
v_snd_761_ = lean_ctor_get(v___x_760_, 1);
v_isSharedCheck_790_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_790_ == 0)
{
lean_object* v_unused_791_; 
v_unused_791_ = lean_ctor_get(v___x_760_, 0);
lean_dec(v_unused_791_);
v___x_763_ = v___x_760_;
v_isShared_764_ = v_isSharedCheck_790_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_snd_761_);
lean_dec(v___x_760_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_790_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___y_766_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_775_ = lean_array_get_size(v_fst_754_);
v___x_776_ = lean_nat_dec_lt(v___x_759_, v___x_775_);
if (v___x_776_ == 0)
{
lean_del_object(v___x_757_);
lean_dec_ref_known(v_x_644_, 3);
v___y_766_ = v_snd_755_;
goto v___jp_765_;
}
else
{
if (v___x_776_ == 0)
{
lean_del_object(v___x_757_);
lean_dec_ref_known(v_x_644_, 3);
v___y_766_ = v_snd_755_;
goto v___jp_765_;
}
else
{
size_t v___x_777_; uint8_t v___x_778_; 
v___x_777_ = lean_usize_of_nat(v___x_775_);
v___x_778_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(v_snd_761_, v___x_700_, v_fst_754_, v___x_751_, v___x_777_);
if (v___x_778_ == 0)
{
lean_del_object(v___x_757_);
lean_dec_ref_known(v_x_644_, 3);
v___y_766_ = v_snd_755_;
goto v___jp_765_;
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_782_; 
v___x_779_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1);
lean_inc_ref(v_x_644_);
v___x_780_ = l_Lean_MessageData_ofSyntax(v_x_644_);
if (v_isShared_758_ == 0)
{
lean_ctor_set_tag(v___x_757_, 8);
lean_ctor_set(v___x_757_, 1, v___x_780_);
lean_ctor_set(v___x_757_, 0, v___x_779_);
v___x_782_ = v___x_757_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_779_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v___x_780_);
v___x_782_ = v_reuseFailAlloc_789_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___y_785_; uint8_t v___y_786_; 
v___x_783_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5);
v___x_784_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_782_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_x_644_, v___x_784_, v_snd_755_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
v___y_785_ = _res.v0;
v___y_786_ = _res.v1;
}
lean_dec(v_snd_755_);
lean_dec_ref_known(v_x_644_, 3);
if (v___y_786_ == 0)
{
lean_object* v_snd_787_; 
v_snd_787_ = lean_ctor_get(v___y_785_, 1);
lean_inc(v_snd_787_);
lean_dec(v___y_785_);
v___y_766_ = v_snd_787_;
goto v___jp_765_;
}
else
{
uint8_t v_tag_788_; 
lean_del_object(v___x_763_);
lean_dec(v_snd_761_);
lean_dec(v_fst_754_);
lean_dec(v_kind_654_);
lean_dec(v_info_653_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_785_, v_tag_788_};
return _res;
}
}
}
}
}
v___jp_765_:
{
lean_object* v___x_767_; size_t v_sz_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_772_; 
v___x_767_ = l_Array_append___redArg(v___y_766_, v_snd_761_);
lean_dec(v_snd_761_);
v_sz_768_ = lean_array_size(v_fst_754_);
v___x_769_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(v_sz_768_, v___x_751_, v_fst_754_);
v___x_770_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_770_, 0, v_info_653_);
lean_ctor_set(v___x_770_, 1, v_kind_654_);
lean_ctor_set(v___x_770_, 2, v___x_769_);
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 1, v___x_767_);
lean_ctor_set(v___x_763_, 0, v___x_770_);
v___x_772_ = v___x_763_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_770_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v___x_767_);
v___x_772_ = v_reuseFailAlloc_774_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
uint8_t v_tag_773_; 
v_tag_773_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_773_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_793_; 
lean_dec(v_kind_654_);
lean_dec_ref_known(v_x_644_, 3);
lean_dec(v_info_653_);
v_tag_793_ = 1;
struct lean_results_1 _res = {v___y_752_, v_tag_793_};
return _res;
}
}
v___jp_656_:
{
size_t v_sz_659_; size_t v___x_660_; lean_object* v___y_661_; uint8_t v___y_662_; 
v_sz_659_ = lean_array_size(v_args_655_);
v___x_660_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(v_baseId_641_, v___y_658_, v___y_657_, v_sz_659_, v___x_660_, v_args_655_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
v___y_661_ = _res.v0;
v___y_662_ = _res.v1;
}
if (v___y_662_ == 0)
{
lean_object* v_fst_663_; lean_object* v_snd_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_673_; 
v_fst_663_ = lean_ctor_get(v___y_661_, 0);
v_snd_664_ = lean_ctor_get(v___y_661_, 1);
v_isSharedCheck_673_ = !lean_is_exclusive(v___y_661_);
if (v_isSharedCheck_673_ == 0)
{
v___x_666_ = v___y_661_;
v_isShared_667_ = v_isSharedCheck_673_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_snd_664_);
lean_inc(v_fst_663_);
lean_dec(v___y_661_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_673_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_668_; lean_object* v___x_670_; 
v___x_668_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_668_, 0, v_info_653_);
lean_ctor_set(v___x_668_, 1, v_kind_654_);
lean_ctor_set(v___x_668_, 2, v_fst_663_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 0, v___x_668_);
v___x_670_ = v___x_666_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_snd_664_);
v___x_670_ = v_reuseFailAlloc_672_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
uint8_t v_tag_671_; 
v_tag_671_ = 0;
struct lean_results_1 _res = {v___x_670_, v_tag_671_};
return _res;
}
}
}
else
{
uint8_t v_tag_674_; 
lean_dec(v_kind_654_);
lean_dec(v_info_653_);
v_tag_674_ = 1;
struct lean_results_1 _res = {v___y_661_, v_tag_674_};
return _res;
}
}
v___jp_675_:
{
uint8_t v___x_677_; 
v___x_677_ = l_Lean_Syntax_isQuot(v_x_644_);
lean_dec_ref_known(v_x_644_, 3);
v___y_657_ = v___y_676_;
v___y_658_ = v___x_677_;
goto v___jp_656_;
}
v___jp_678_:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___y_682_; uint8_t v___y_683_; 
v___x_680_ = lean_unsigned_to_nat(1u);
v___x_681_ = lean_array_fget_borrowed(v_args_655_, v___x_680_);
lean_inc(v___x_681_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_641_, v___y_679_, v_inBinder_643_, v___x_681_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
lean_object* v_fst_684_; lean_object* v_snd_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_695_; 
v_fst_684_ = lean_ctor_get(v___y_682_, 0);
v_snd_685_ = lean_ctor_get(v___y_682_, 1);
v_isSharedCheck_695_ = !lean_is_exclusive(v___y_682_);
if (v_isSharedCheck_695_ == 0)
{
v___x_687_ = v___y_682_;
v_isShared_688_ = v_isSharedCheck_695_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_snd_685_);
lean_inc(v_fst_684_);
lean_dec(v___y_682_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_695_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_692_; 
v___x_689_ = lean_array_set(v_args_655_, v___x_680_, v_fst_684_);
v___x_690_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_690_, 0, v_info_653_);
lean_ctor_set(v___x_690_, 1, v_kind_654_);
lean_ctor_set(v___x_690_, 2, v___x_689_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_690_);
v___x_692_ = v___x_687_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_690_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_snd_685_);
v___x_692_ = v_reuseFailAlloc_694_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
uint8_t v_tag_693_; 
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
}
else
{
lean_dec_ref(v_args_655_);
lean_dec(v_kind_654_);
lean_dec(v_info_653_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
}
v___jp_696_:
{
uint8_t v___x_697_; 
v___x_697_ = l_Lean_Syntax_isQuot(v_x_644_);
lean_dec_ref_known(v_x_644_, 3);
v___y_679_ = v___x_697_;
goto v___jp_678_;
}
}
else
{
lean_object* v___x_794_; uint8_t v_tag_795_; 
lean_dec(v_baseId_641_);
v___x_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_794_, 0, v_x_644_);
lean_ctor_set(v___x_794_, 1, v_a_645_);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(lean_object* v_baseId_796_, uint8_t v___y_797_, uint8_t v___y_798_, size_t v_sz_799_, size_t v_i_800_, lean_object* v_bs_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
uint8_t v___x_810_; 
v___x_810_ = lean_usize_dec_lt(v_i_800_, v_sz_799_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; uint8_t v_tag_812_; 
lean_dec(v_baseId_796_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v_bs_801_);
lean_ctor_set(v___x_811_, 1, v___y_802_);
v_tag_812_ = 0;
struct lean_results_1 _res = {v___x_811_, v_tag_812_};
return _res;
}
else
{
lean_object* v_v_813_; lean_object* v___x_814_; lean_object* v_bs_x27_815_; lean_object* v___y_816_; uint8_t v___y_817_; 
v_v_813_ = lean_array_uget(v_bs_801_, v_i_800_);
v___x_814_ = lean_unsigned_to_nat(0u);
v_bs_x27_815_ = lean_array_uset(v_bs_801_, v_i_800_, v___x_814_);
lean_inc(v_baseId_796_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_796_, v___y_797_, v___y_798_, v_v_813_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
lean_object* v_fst_818_; lean_object* v_snd_819_; size_t v___x_820_; size_t v___x_821_; lean_object* v___x_822_; 
v_fst_818_ = lean_ctor_get(v___y_816_, 0);
lean_inc(v_fst_818_);
v_snd_819_ = lean_ctor_get(v___y_816_, 1);
lean_inc(v_snd_819_);
lean_dec(v___y_816_);
v___x_820_ = ((size_t)1ULL);
v___x_821_ = lean_usize_add(v_i_800_, v___x_820_);
v___x_822_ = lean_array_uset(v_bs_x27_815_, v_i_800_, v_fst_818_);
v_i_800_ = v___x_821_;
v_bs_801_ = v___x_822_;
v___y_802_ = v_snd_819_;
goto _start;
}
else
{
uint8_t v_tag_825_; 
lean_dec_ref(v_bs_x27_815_);
lean_dec(v_baseId_796_);
v_tag_825_ = 1;
struct lean_results_1 _res = {v___y_816_, v_tag_825_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0___boxed(lean_object* v_baseId_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v_sz_829_, lean_object* v_i_830_, lean_object* v_bs_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
uint8_t v___y_16870__boxed_840_; uint8_t v___y_16871__boxed_841_; size_t v_sz_boxed_842_; size_t v_i_boxed_843_; lean_object* v_res_844_; 
v___y_16870__boxed_840_ = lean_unbox(v___y_827_);
v___y_16871__boxed_841_ = lean_unbox(v___y_828_);
v_sz_boxed_842_ = lean_unbox_usize(v_sz_829_);
lean_dec(v_sz_829_);
v_i_boxed_843_ = lean_unbox_usize(v_i_830_);
lean_dec(v_i_830_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(v_baseId_826_, v___y_16870__boxed_840_, v___y_16871__boxed_841_, v_sz_boxed_842_, v_i_boxed_843_, v_bs_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___boxed(lean_object* v_baseId_845_, lean_object* v_inQuot_846_, lean_object* v_inBinder_847_, lean_object* v_sz_848_, lean_object* v_i_849_, lean_object* v_bs_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
uint8_t v_inQuot_boxed_859_; uint8_t v_inBinder_boxed_860_; size_t v_sz_boxed_861_; size_t v_i_boxed_862_; lean_object* v_res_863_; 
v_inQuot_boxed_859_ = lean_unbox(v_inQuot_846_);
v_inBinder_boxed_860_ = lean_unbox(v_inBinder_847_);
v_sz_boxed_861_ = lean_unbox_usize(v_sz_848_);
lean_dec(v_sz_848_);
v_i_boxed_862_ = lean_unbox_usize(v_i_849_);
lean_dec(v_i_849_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(v_baseId_845_, v_inQuot_boxed_859_, v_inBinder_boxed_860_, v_sz_boxed_861_, v_i_boxed_862_, v_bs_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___boxed(lean_object* v_baseId_864_, lean_object* v_inQuot_865_, lean_object* v_inBinder_866_, lean_object* v_x_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_){
_start:
{
uint8_t v_inQuot_boxed_876_; uint8_t v_inBinder_boxed_877_; lean_object* v_res_878_; 
v_inQuot_boxed_876_ = lean_unbox(v_inQuot_865_);
v_inBinder_boxed_877_ = lean_unbox(v_inBinder_866_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_864_, v_inQuot_boxed_876_, v_inBinder_boxed_877_, v_x_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v_res_878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_878_, 0, _res.v0);
}
lean_dec(v_a_874_);
lean_dec_ref(v_a_873_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
return v_res_878_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(lean_object* v_00_u03b2_879_, lean_object* v_x_880_, lean_object* v_x_881_){
_start:
{
uint8_t v___x_882_; 
v___x_882_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_x_880_, v_x_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___boxed(lean_object* v_00_u03b2_883_, lean_object* v_x_884_, lean_object* v_x_885_){
_start:
{
uint8_t v_res_886_; lean_object* v_r_887_; 
v_res_886_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(v_00_u03b2_883_, v_x_884_, v_x_885_);
lean_dec(v_x_885_);
lean_dec_ref(v_x_884_);
v_r_887_ = lean_box(v_res_886_);
return v_r_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(lean_object* v_00_u03b1_888_, lean_object* v_ref_889_, lean_object* v_msg_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_ref_889_, v_msg_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___boxed(lean_object* v_00_u03b1_901_, lean_object* v_ref_902_, lean_object* v_msg_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v_res_912_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(v_00_u03b1_901_, v_ref_902_, v_msg_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec(v_ref_902_);
return v_res_912_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(lean_object* v_xs_913_, lean_object* v_ys_914_, lean_object* v_hsz_915_, lean_object* v_x_916_, lean_object* v_x_917_){
_start:
{
uint8_t v___x_918_; 
v___x_918_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_xs_913_, v_ys_914_, v_x_916_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___boxed(lean_object* v_xs_919_, lean_object* v_ys_920_, lean_object* v_hsz_921_, lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
uint8_t v_res_924_; lean_object* v_r_925_; 
v_res_924_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(v_xs_919_, v_ys_920_, v_hsz_921_, v_x_922_, v_x_923_);
lean_dec_ref(v_ys_920_);
lean_dec_ref(v_xs_919_);
v_r_925_ = lean_box(v_res_924_);
return v_r_925_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(lean_object* v_00_u03b2_926_, lean_object* v_x_927_, size_t v_x_928_, lean_object* v_x_929_){
_start:
{
uint8_t v___x_930_; 
v___x_930_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_927_, v_x_928_, v_x_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___boxed(lean_object* v_00_u03b2_931_, lean_object* v_x_932_, lean_object* v_x_933_, lean_object* v_x_934_){
_start:
{
size_t v_x_17517__boxed_935_; uint8_t v_res_936_; lean_object* v_r_937_; 
v_x_17517__boxed_935_ = lean_unbox_usize(v_x_933_);
lean_dec(v_x_933_);
v_res_936_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(v_00_u03b2_931_, v_x_932_, v_x_17517__boxed_935_, v_x_934_);
lean_dec(v_x_934_);
lean_dec_ref(v_x_932_);
v_r_937_ = lean_box(v_res_936_);
return v_r_937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(lean_object* v_00_u03b1_938_, lean_object* v_msg_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_939_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___boxed(lean_object* v_00_u03b1_950_, lean_object* v_msg_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(v_00_u03b1_950_, v_msg_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec(v___y_954_);
lean_dec_ref(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_960_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(lean_object* v_00_u03b2_961_, lean_object* v_keys_962_, lean_object* v_vals_963_, lean_object* v_heq_964_, lean_object* v_k_965_, uint8_t v_miss_966_, size_t v_i_967_){
_start:
{
uint8_t v___x_968_; 
v___x_968_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_keys_962_, v_k_965_, v_miss_966_, v_i_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___boxed(lean_object* v_00_u03b2_969_, lean_object* v_keys_970_, lean_object* v_vals_971_, lean_object* v_heq_972_, lean_object* v_k_973_, lean_object* v_miss_974_, lean_object* v_i_975_){
_start:
{
uint8_t v_miss_boxed_976_; size_t v_i_boxed_977_; uint8_t v_res_978_; lean_object* v_r_979_; 
v_miss_boxed_976_ = lean_unbox(v_miss_974_);
v_i_boxed_977_ = lean_unbox_usize(v_i_975_);
lean_dec(v_i_975_);
v_res_978_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(v_00_u03b2_969_, v_keys_970_, v_vals_971_, v_heq_972_, v_k_973_, v_miss_boxed_976_, v_i_boxed_977_);
lean_dec(v_k_973_);
lean_dec_ref(v_vals_971_);
lean_dec_ref(v_keys_970_);
v_r_979_ = lean_box(v_res_978_);
return v_r_979_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(lean_object* v___x_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
lean_object* v_toCold_984_; lean_object* v_quotContext_985_; lean_object* v_currMacroScope_986_; lean_object* v___x_987_; uint8_t v_tag_988_; 
v_toCold_984_ = lean_ctor_get(v___y_981_, 0);
lean_inc_ref(v_toCold_984_);
lean_dec_ref(v___y_981_);
v_quotContext_985_ = lean_ctor_get(v_toCold_984_, 8);
lean_inc(v_quotContext_985_);
v_currMacroScope_986_ = lean_ctor_get(v_toCold_984_, 9);
lean_inc(v_currMacroScope_986_);
lean_dec_ref(v_toCold_984_);
v___x_987_ = l_Lean_addMacroScope(v_quotContext_985_, v___x_980_, v_currMacroScope_986_);
v_tag_988_ = 0;
struct lean_results_1 _res = {v___x_987_, v_tag_988_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed(lean_object* v___x_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_res_993_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(v___x_989_, v___y_990_, v___y_991_);
v_res_993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_993_, 0, _res.v0);
}
lean_dec(v___y_991_);
return v_res_993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_expandNestedActions___redArg(lean_object* v_stx_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
uint8_t v___x_1007_; 
v___x_1007_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(v_stx_999_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v_tag_1010_; 
v___x_1008_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
v___x_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
lean_ctor_set(v___x_1009_, 1, v_stx_999_);
v_tag_1010_ = 0;
struct lean_results_1 _res = {v___x_1009_, v_tag_1010_};
return _res;
}
else
{
uint8_t v___x_1011_; lean_object* v___f_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v___x_1011_ = 0;
v___f_1012_ = ((lean_object*)(l_Lean_Elab_Do_expandNestedActions___redArg___closed__2));
{
struct lean_results_1 _res = l_Lean_Core_withFreshMacroScope___redArg(v___f_1012_, v_a_1004_, v_a_1005_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___y_1016_; uint8_t v___y_1017_; 
v___x_1015_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v___y_1013_, v___x_1011_, v___x_1011_, v_stx_999_, v___x_1015_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
if (v___y_1017_ == 0)
{
lean_object* v_fst_1018_; lean_object* v_snd_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1027_; 
v_fst_1018_ = lean_ctor_get(v___y_1016_, 0);
v_snd_1019_ = lean_ctor_get(v___y_1016_, 1);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___y_1016_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1021_ = v___y_1016_;
v_isShared_1022_ = v_isSharedCheck_1027_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_snd_1019_);
lean_inc(v_fst_1018_);
lean_dec(v___y_1016_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1027_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1024_; 
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 1, v_fst_1018_);
lean_ctor_set(v___x_1021_, 0, v_snd_1019_);
v___x_1024_ = v___x_1021_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_snd_1019_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v_fst_1018_);
v___x_1024_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
uint8_t v_tag_1025_; 
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___x_1024_, v_tag_1025_};
return _res;
}
}
}
else
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1028_};
return _res;
}
}
else
{
uint8_t v_tag_1029_; 
lean_dec(v_stx_999_);
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1029_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___boxed(lean_object* v_stx_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec(v_a_1034_);
lean_dec_ref(v_a_1033_);
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_expandNestedActions(lean_object* v_kind_1039_, lean_object* v_stx_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_){
_start:
{
return l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_1040_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___boxed(lean_object* v_kind_1050_, lean_object* v_stx_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_){
_start:
{
lean_object* v_res_1059_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_expandNestedActions(v_kind_1050_, v_stx_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_);
v_res_1059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1059_, 0, _res.v0);
}
lean_dec(v_a_1057_);
lean_dec_ref(v_a_1056_);
lean_dec(v_a_1055_);
lean_dec_ref(v_a_1054_);
lean_dec(v_a_1053_);
lean_dec_ref(v_a_1052_);
lean_dec(v_kind_1050_);
return v_res_1059_;
}
}
lean_object* runtime_initialize_Lean_Elab_Term(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Do_NestedActions(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Do_NestedActions(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Term(uint8_t builtin);
lean_object* initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Do_NestedActions(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_NestedActions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Do_NestedActions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Do_NestedActions(builtin);
}
#ifdef __cplusplus
}
#endif
