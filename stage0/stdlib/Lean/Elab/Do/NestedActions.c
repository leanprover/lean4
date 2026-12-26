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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_withFreshMacroScope___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Cannot lift nested action `"};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1;
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 183, .m_capacity = 183, .m_length = 182, .m_data = "` over a binder.\nThis error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`."};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(lean_object*, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "` over inconsistent syntax variants.\nConsider lifting out the binding manually."};
static const lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(lean_object*, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_expandNestedActions___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "__do_lift"};
static const lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_expandNestedActions___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 24, 119, 46, 142, 174, 151, 148)}};
static const lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__1_value;
static const lean_closure_object l_Lean_Elab_Do_expandNestedActions___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__1_value)} };
static const lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Do_expandNestedActions___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(lean_object* v_val_210_, uint8_t v_canonical_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_ref_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v_ref_215_ = lean_ctor_get(v___y_213_, 2);
v___x_216_ = l_Lean_mkIdentFrom(v_ref_215_, v_val_210_, v_canonical_211_);
v___x_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
lean_ctor_set(v___x_217_, 1, v___y_212_);
v___x_218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg___boxed(lean_object* v_val_219_, lean_object* v_canonical_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
uint8_t v_canonical_boxed_224_; lean_object* v_res_225_; 
v_canonical_boxed_224_ = lean_unbox(v_canonical_220_);
v_res_225_ = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v_val_219_, v_canonical_boxed_224_, v___y_221_, v___y_222_);
lean_dec_ref(v___y_222_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1(lean_object* v_val_226_, uint8_t v_canonical_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v_val_226_, v_canonical_227_, v___y_228_, v___y_233_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___boxed(lean_object* v_val_237_, lean_object* v_canonical_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
uint8_t v_canonical_boxed_247_; lean_object* v_res_248_; 
v_canonical_boxed_247_ = lean_unbox(v_canonical_238_);
v_res_248_ = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1(v_val_237_, v_canonical_boxed_247_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
return v_res_248_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(lean_object* v_keys_249_, lean_object* v_i_250_, lean_object* v_k_251_){
_start:
{
lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_252_ = lean_array_get_size(v_keys_249_);
v___x_253_ = lean_nat_dec_lt(v_i_250_, v___x_252_);
if (v___x_253_ == 0)
{
lean_dec(v_i_250_);
return v___x_253_;
}
else
{
lean_object* v_k_x27_254_; uint8_t v___x_255_; 
v_k_x27_254_ = lean_array_fget_borrowed(v_keys_249_, v_i_250_);
v___x_255_ = lean_name_eq(v_k_251_, v_k_x27_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = lean_nat_add(v_i_250_, v___x_256_);
lean_dec(v_i_250_);
v_i_250_ = v___x_257_;
goto _start;
}
else
{
lean_dec(v_i_250_);
return v___x_253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_keys_259_, lean_object* v_i_260_, lean_object* v_k_261_){
_start:
{
uint8_t v_res_262_; lean_object* v_r_263_; 
v_res_262_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_keys_259_, v_i_260_, v_k_261_);
lean_dec(v_k_261_);
lean_dec_ref(v_keys_259_);
v_r_263_ = lean_box(v_res_262_);
return v_r_263_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(lean_object* v_x_264_, size_t v_x_265_, lean_object* v_x_266_){
_start:
{
if (lean_obj_tag(v_x_264_) == 0)
{
lean_object* v_es_267_; lean_object* v___x_268_; size_t v___x_269_; size_t v___x_270_; lean_object* v_j_271_; lean_object* v___x_272_; 
v_es_267_ = lean_ctor_get(v_x_264_, 0);
v___x_268_ = lean_box(2);
v___x_269_ = ((size_t)31ULL);
v___x_270_ = lean_usize_land(v_x_265_, v___x_269_);
v_j_271_ = lean_usize_to_nat(v___x_270_);
v___x_272_ = lean_array_get_borrowed(v___x_268_, v_es_267_, v_j_271_);
lean_dec(v_j_271_);
switch(lean_obj_tag(v___x_272_))
{
case 0:
{
lean_object* v_key_273_; uint8_t v___x_274_; 
v_key_273_ = lean_ctor_get(v___x_272_, 0);
v___x_274_ = lean_name_eq(v_x_266_, v_key_273_);
return v___x_274_;
}
case 1:
{
lean_object* v_node_275_; size_t v___x_276_; size_t v___x_277_; 
v_node_275_ = lean_ctor_get(v___x_272_, 0);
v___x_276_ = ((size_t)5ULL);
v___x_277_ = lean_usize_shift_right(v_x_265_, v___x_276_);
v_x_264_ = v_node_275_;
v_x_265_ = v___x_277_;
goto _start;
}
default: 
{
uint8_t v___x_279_; 
v___x_279_ = 0;
return v___x_279_;
}
}
}
else
{
lean_object* v_ks_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v_ks_280_ = lean_ctor_get(v_x_264_, 0);
v___x_281_ = lean_unsigned_to_nat(0u);
v___x_282_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_ks_280_, v___x_281_, v_x_266_);
return v___x_282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg___boxed(lean_object* v_x_283_, lean_object* v_x_284_, lean_object* v_x_285_){
_start:
{
size_t v_x_22853__boxed_286_; uint8_t v_res_287_; lean_object* v_r_288_; 
v_x_22853__boxed_286_ = lean_unbox_usize(v_x_284_);
lean_dec(v_x_284_);
v_res_287_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_283_, v_x_22853__boxed_286_, v_x_285_);
lean_dec(v_x_285_);
lean_dec_ref(v_x_283_);
v_r_288_ = lean_box(v_res_287_);
return v_r_288_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(lean_object* v_x_289_, lean_object* v_x_290_){
_start:
{
uint64_t v___y_292_; 
if (lean_obj_tag(v_x_290_) == 0)
{
uint64_t v___x_295_; 
v___x_295_ = 1723ULL;
v___y_292_ = v___x_295_;
goto v___jp_291_;
}
else
{
uint64_t v_hash_296_; 
v_hash_296_ = lean_ctor_get_uint64(v_x_290_, sizeof(void*)*2);
v___y_292_ = v_hash_296_;
goto v___jp_291_;
}
v___jp_291_:
{
size_t v___x_293_; uint8_t v___x_294_; 
v___x_293_ = lean_uint64_to_usize(v___y_292_);
v___x_294_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_289_, v___x_293_, v_x_290_);
return v___x_294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg___boxed(lean_object* v_x_297_, lean_object* v_x_298_){
_start:
{
uint8_t v_res_299_; lean_object* v_r_300_; 
v_res_299_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_x_297_, v_x_298_);
lean_dec(v_x_298_);
lean_dec_ref(v_x_297_);
v_r_300_ = lean_box(v_res_299_);
return v_r_300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(size_t v_sz_301_, size_t v_i_302_, lean_object* v_bs_303_){
_start:
{
uint8_t v___x_304_; 
v___x_304_ = lean_usize_dec_lt(v_i_302_, v_sz_301_);
if (v___x_304_ == 0)
{
return v_bs_303_;
}
else
{
lean_object* v_v_305_; lean_object* v_fst_306_; lean_object* v___x_307_; lean_object* v_bs_x27_308_; size_t v___x_309_; size_t v___x_310_; lean_object* v___x_311_; 
v_v_305_ = lean_array_uget_borrowed(v_bs_303_, v_i_302_);
v_fst_306_ = lean_ctor_get(v_v_305_, 0);
lean_inc(v_fst_306_);
v___x_307_ = lean_unsigned_to_nat(0u);
v_bs_x27_308_ = lean_array_uset(v_bs_303_, v_i_302_, v___x_307_);
v___x_309_ = ((size_t)1ULL);
v___x_310_ = lean_usize_add(v_i_302_, v___x_309_);
v___x_311_ = lean_array_uset(v_bs_x27_308_, v_i_302_, v_fst_306_);
v_i_302_ = v___x_310_;
v_bs_303_ = v___x_311_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5___boxed(lean_object* v_sz_313_, lean_object* v_i_314_, lean_object* v_bs_315_){
_start:
{
size_t v_sz_boxed_316_; size_t v_i_boxed_317_; lean_object* v_res_318_; 
v_sz_boxed_316_ = lean_unbox_usize(v_sz_313_);
lean_dec(v_sz_313_);
v_i_boxed_317_ = lean_unbox_usize(v_i_314_);
lean_dec(v_i_314_);
v_res_318_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(v_sz_boxed_316_, v_i_boxed_317_, v_bs_315_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(lean_object* v_msgData_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v___x_325_; lean_object* v_env_326_; uint8_t v___x_327_; lean_object* v_env_328_; lean_object* v___x_329_; lean_object* v_toCold_330_; lean_object* v_mctx_331_; lean_object* v_lctx_332_; lean_object* v_options_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_325_ = lean_st_ref_get(v___y_323_);
v_env_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc_ref(v_env_326_);
lean_dec(v___x_325_);
v___x_327_ = 0;
v_env_328_ = l_Lean_Environment_setRecordingDeps(v_env_326_, v___x_327_);
v___x_329_ = lean_st_ref_get(v___y_321_);
v_toCold_330_ = lean_ctor_get(v___y_322_, 0);
v_mctx_331_ = lean_ctor_get(v___x_329_, 0);
lean_inc_ref(v_mctx_331_);
lean_dec(v___x_329_);
v_lctx_332_ = lean_ctor_get(v___y_320_, 2);
v_options_333_ = lean_ctor_get(v_toCold_330_, 2);
lean_inc_ref(v_options_333_);
lean_inc_ref(v_lctx_332_);
v___x_334_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_334_, 0, v_env_328_);
lean_ctor_set(v___x_334_, 1, v_mctx_331_);
lean_ctor_set(v___x_334_, 2, v_lctx_332_);
lean_ctor_set(v___x_334_, 3, v_options_333_);
v___x_335_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v_msgData_319_);
v___x_336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6___boxed(lean_object* v_msgData_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(v_msgData_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(lean_object* v_msg_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v_ref_350_; lean_object* v___x_351_; lean_object* v_a_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_360_; 
v_ref_350_ = lean_ctor_get(v___y_347_, 2);
v___x_351_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(v_msg_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_);
v_a_352_ = lean_ctor_get(v___x_351_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_351_);
if (v_isSharedCheck_360_ == 0)
{
v___x_354_ = v___x_351_;
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_a_352_);
lean_dec(v___x_351_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_358_; 
lean_inc(v_ref_350_);
v___x_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_356_, 0, v_ref_350_);
lean_ctor_set(v___x_356_, 1, v_a_352_);
if (v_isShared_355_ == 0)
{
lean_ctor_set_tag(v___x_354_, 1);
lean_ctor_set(v___x_354_, 0, v___x_356_);
v___x_358_ = v___x_354_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg___boxed(lean_object* v_msg_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(lean_object* v_ref_368_, lean_object* v_msg_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v_toCold_378_; lean_object* v_currRecDepth_379_; lean_object* v_ref_380_; uint16_t v_optionFlags_381_; uint8_t v_suppressElabErrors_382_; uint8_t v_checkDeprecated_383_; uint8_t v_isRecordingDeps_384_; lean_object* v_ref_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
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
v___x_387_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_369_, v___y_373_, v___y_374_, v___x_386_, v___y_376_);
lean_dec_ref_known(v___x_386_, 3);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg___boxed(lean_object* v_ref_388_, lean_object* v_msg_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_ref_388_, v_msg_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v_ref_388_);
return v_res_398_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_400_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0));
v___x_401_ = l_Lean_stringToMessageData(v___x_400_);
return v___x_401_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3(void){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2));
v___x_404_ = l_Lean_stringToMessageData(v___x_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(uint8_t v_inBinder_405_, lean_object* v___f_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_x_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
if (v_inBinder_405_ == 0)
{
lean_object* v___x_416_; lean_object* v___x_417_; 
lean_dec(v_x_412_);
v___x_416_ = lean_box(0);
lean_inc(v_a_411_);
lean_inc_ref(v_a_410_);
lean_inc(v_a_409_);
lean_inc_ref(v_a_408_);
v___x_417_ = lean_apply_9(v___f_406_, v___x_416_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v___y_413_, v___y_414_, lean_box(0));
return v___x_417_;
}
else
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_418_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1);
lean_inc(v_x_412_);
v___x_419_ = l_Lean_MessageData_ofSyntax(v_x_412_);
v___x_420_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_420_, 0, v___x_418_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3);
v___x_422_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
v___x_423_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_x_412_, v___x_422_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v___y_413_, v___y_414_);
lean_dec_ref(v_a_407_);
lean_dec(v_x_412_);
if (lean_obj_tag(v___x_423_) == 0)
{
lean_object* v_a_424_; lean_object* v_fst_425_; lean_object* v_snd_426_; lean_object* v___x_427_; 
v_a_424_ = lean_ctor_get(v___x_423_, 0);
lean_inc(v_a_424_);
lean_dec_ref_known(v___x_423_, 1);
v_fst_425_ = lean_ctor_get(v_a_424_, 0);
lean_inc(v_fst_425_);
v_snd_426_ = lean_ctor_get(v_a_424_, 1);
lean_inc(v_snd_426_);
lean_dec(v_a_424_);
lean_inc(v_a_411_);
lean_inc_ref(v_a_410_);
lean_inc(v_a_409_);
lean_inc_ref(v_a_408_);
v___x_427_ = lean_apply_9(v___f_406_, v_fst_425_, v_snd_426_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v___y_413_, v___y_414_, lean_box(0));
return v___x_427_;
}
else
{
lean_object* v_a_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_435_; 
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec_ref(v___f_406_);
v_a_428_ = lean_ctor_get(v___x_423_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_435_ == 0)
{
v___x_430_ = v___x_423_;
v_isShared_431_ = v_isSharedCheck_435_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_a_428_);
lean_dec(v___x_423_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_435_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_433_; 
if (v_isShared_431_ == 0)
{
v___x_433_ = v___x_430_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v_a_428_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed(lean_object* v_inBinder_436_, lean_object* v___f_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_x_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
uint8_t v_inBinder_boxed_447_; lean_object* v_res_448_; 
v_inBinder_boxed_447_ = lean_unbox(v_inBinder_436_);
v_res_448_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(v_inBinder_boxed_447_, v___f_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_x_443_, v___y_444_, v___y_445_);
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
return v_res_448_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(lean_object* v_xs_449_, lean_object* v_ys_450_, lean_object* v_x_451_){
_start:
{
lean_object* v_zero_452_; uint8_t v_isZero_453_; 
v_zero_452_ = lean_unsigned_to_nat(0u);
v_isZero_453_ = lean_nat_dec_eq(v_x_451_, v_zero_452_);
if (v_isZero_453_ == 1)
{
lean_dec(v_x_451_);
return v_isZero_453_;
}
else
{
lean_object* v_one_454_; lean_object* v_n_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v_one_454_ = lean_unsigned_to_nat(1u);
v_n_455_ = lean_nat_sub(v_x_451_, v_one_454_);
lean_dec(v_x_451_);
v___x_456_ = lean_array_fget_borrowed(v_xs_449_, v_n_455_);
v___x_457_ = lean_array_fget_borrowed(v_ys_450_, v_n_455_);
v___x_458_ = l_Lean_Syntax_structEq(v___x_456_, v___x_457_);
if (v___x_458_ == 0)
{
lean_dec(v_n_455_);
return v___x_458_;
}
else
{
v_x_451_ = v_n_455_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg___boxed(lean_object* v_xs_460_, lean_object* v_ys_461_, lean_object* v_x_462_){
_start:
{
uint8_t v_res_463_; lean_object* v_r_464_; 
v_res_463_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_xs_460_, v_ys_461_, v_x_462_);
lean_dec_ref(v_ys_461_);
lean_dec_ref(v_xs_460_);
v_r_464_ = lean_box(v_res_463_);
return v_r_464_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(lean_object* v_snd_465_, uint8_t v___x_466_, lean_object* v_as_467_, size_t v_i_468_, size_t v_stop_469_){
_start:
{
uint8_t v___x_474_; 
v___x_474_ = lean_usize_dec_eq(v_i_468_, v_stop_469_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; lean_object* v_snd_476_; uint8_t v___x_477_; uint8_t v___y_479_; lean_object* v___x_480_; lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_475_ = lean_array_uget_borrowed(v_as_467_, v_i_468_);
v_snd_476_ = lean_ctor_get(v___x_475_, 1);
v___x_477_ = 1;
v___x_480_ = lean_array_get_size(v_snd_476_);
v___x_481_ = lean_array_get_size(v_snd_465_);
v___x_482_ = lean_nat_dec_eq(v___x_480_, v___x_481_);
if (v___x_482_ == 0)
{
v___y_479_ = v___x_466_;
goto v___jp_478_;
}
else
{
uint8_t v___x_483_; 
v___x_483_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_snd_476_, v_snd_465_, v___x_480_);
if (v___x_483_ == 0)
{
v___y_479_ = v___x_466_;
goto v___jp_478_;
}
else
{
goto v___jp_470_;
}
}
v___jp_478_:
{
if (v___y_479_ == 0)
{
goto v___jp_470_;
}
else
{
return v___x_477_;
}
}
}
else
{
uint8_t v___x_484_; 
v___x_484_ = 0;
return v___x_484_;
}
v___jp_470_:
{
size_t v___x_471_; size_t v___x_472_; 
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_468_, v___x_471_);
v_i_468_ = v___x_472_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7___boxed(lean_object* v_snd_485_, lean_object* v___x_486_, lean_object* v_as_487_, lean_object* v_i_488_, lean_object* v_stop_489_){
_start:
{
uint8_t v___x_23102__boxed_490_; size_t v_i_boxed_491_; size_t v_stop_boxed_492_; uint8_t v_res_493_; lean_object* v_r_494_; 
v___x_23102__boxed_490_ = lean_unbox(v___x_486_);
v_i_boxed_491_ = lean_unbox_usize(v_i_488_);
lean_dec(v_i_488_);
v_stop_boxed_492_ = lean_unbox_usize(v_stop_489_);
lean_dec(v_stop_489_);
v_res_493_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(v_snd_485_, v___x_23102__boxed_490_, v_as_487_, v_i_boxed_491_, v_stop_boxed_492_);
lean_dec_ref(v_as_487_);
lean_dec_ref(v_snd_485_);
v_r_494_ = lean_box(v_res_493_);
return v_r_494_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4(void){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_Array_mkArray0___redArg();
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(lean_object* v_baseId_511_, uint8_t v___y_512_, lean_object* v___x_513_, lean_object* v___x_514_, lean_object* v___x_515_, lean_object* v___x_516_, lean_object* v_args_517_, uint8_t v_inQuot_518_, uint8_t v_inBinder_519_, lean_object* v_____r_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
lean_object* v_act_530_; lean_object* v___y_531_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_579_ = lean_unsigned_to_nat(1u);
v___x_580_ = lean_array_get_borrowed(v___x_516_, v_args_517_, v___x_579_);
lean_inc(v___x_580_);
lean_inc(v_baseId_511_);
v___x_581_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_511_, v_inQuot_518_, v_inBinder_519_, v___x_580_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_);
if (lean_obj_tag(v___x_581_) == 0)
{
lean_object* v_a_582_; lean_object* v_fst_583_; lean_object* v_snd_584_; lean_object* v___x_585_; uint8_t v___y_587_; lean_object* v_env_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v_a_582_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_a_582_);
lean_dec_ref_known(v___x_581_, 1);
v_fst_583_ = lean_ctor_get(v_a_582_, 0);
lean_inc(v_fst_583_);
v_snd_584_ = lean_ctor_get(v_a_582_, 1);
lean_inc(v_snd_584_);
lean_dec(v_a_582_);
v___x_585_ = lean_st_ref_get(v___y_527_);
v_env_593_ = lean_ctor_get(v___x_585_, 0);
lean_inc_ref(v_env_593_);
lean_dec(v___x_585_);
v___x_594_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__10));
v___x_595_ = l_Lean_Parser_getParserCategory_x3f(v_env_593_, v___x_594_);
lean_dec_ref(v_env_593_);
if (lean_obj_tag(v___x_595_) == 0)
{
v___y_587_ = v___y_512_;
goto v___jp_586_;
}
else
{
lean_object* v_val_596_; lean_object* v_kinds_597_; lean_object* v___x_598_; uint8_t v___x_599_; 
v_val_596_ = lean_ctor_get(v___x_595_, 0);
lean_inc(v_val_596_);
lean_dec_ref_known(v___x_595_, 1);
v_kinds_597_ = lean_ctor_get(v_val_596_, 1);
lean_inc_ref(v_kinds_597_);
lean_dec(v_val_596_);
lean_inc(v_fst_583_);
v___x_598_ = l_Lean_Syntax_getKind(v_fst_583_);
v___x_599_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_kinds_597_, v___x_598_);
lean_dec(v___x_598_);
lean_dec_ref(v_kinds_597_);
v___y_587_ = v___x_599_;
goto v___jp_586_;
}
v___jp_586_:
{
if (v___y_587_ == 0)
{
lean_object* v_ref_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v_ref_588_ = lean_ctor_get(v___y_526_, 2);
v___x_589_ = l_Lean_SourceInfo_fromRef(v_ref_588_, v___y_587_);
v___x_590_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__8));
lean_inc_ref(v___x_515_);
lean_inc_ref(v___x_514_);
lean_inc_ref(v___x_513_);
v___x_591_ = l_Lean_Name_mkStr4(v___x_513_, v___x_514_, v___x_515_, v___x_590_);
v___x_592_ = l_Lean_Syntax_node1(v___x_589_, v___x_591_, v_fst_583_);
v_act_530_ = v___x_592_;
v___y_531_ = v_snd_584_;
goto v___jp_529_;
}
else
{
v_act_530_ = v_fst_583_;
v___y_531_ = v_snd_584_;
goto v___jp_529_;
}
}
}
else
{
lean_dec_ref(v___x_515_);
lean_dec_ref(v___x_514_);
lean_dec_ref(v___x_513_);
lean_dec(v_baseId_511_);
return v___x_581_;
}
v___jp_529_:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_532_ = lean_array_get_size(v___y_531_);
v___x_533_ = l_Lean_Name_num___override(v_baseId_511_, v___x_532_);
v___x_534_ = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v___x_533_, v___y_512_, v___y_531_, v___y_526_);
if (lean_obj_tag(v___x_534_) == 0)
{
lean_object* v_a_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_570_; 
v_a_535_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_570_ == 0)
{
v___x_537_ = v___x_534_;
v_isShared_538_ = v_isSharedCheck_570_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_a_535_);
lean_dec(v___x_534_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_570_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v_fst_539_; lean_object* v_snd_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_569_; 
v_fst_539_ = lean_ctor_get(v_a_535_, 0);
v_snd_540_ = lean_ctor_get(v_a_535_, 1);
v_isSharedCheck_569_ = !lean_is_exclusive(v_a_535_);
if (v_isSharedCheck_569_ == 0)
{
v___x_542_ = v_a_535_;
v_isShared_543_ = v_isSharedCheck_569_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_snd_540_);
lean_inc(v_fst_539_);
lean_dec(v_a_535_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_569_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v_ref_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
v_ref_544_ = lean_ctor_get(v___y_526_, 2);
v___x_545_ = l_Lean_SourceInfo_fromRef(v_ref_544_, v___y_512_);
v___x_546_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__0));
lean_inc_ref_n(v___x_515_, 2);
lean_inc_ref_n(v___x_514_, 2);
lean_inc_ref_n(v___x_513_, 2);
v___x_547_ = l_Lean_Name_mkStr4(v___x_513_, v___x_514_, v___x_515_, v___x_546_);
v___x_548_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__1));
lean_inc_n(v___x_545_, 5);
v___x_549_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_545_);
lean_ctor_set(v___x_549_, 1, v___x_548_);
v___x_550_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__3));
v___x_551_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4);
v___x_552_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_552_, 0, v___x_545_);
lean_ctor_set(v___x_552_, 1, v___x_550_);
lean_ctor_set(v___x_552_, 2, v___x_551_);
v___x_553_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__5));
v___x_554_ = l_Lean_Name_mkStr4(v___x_513_, v___x_514_, v___x_515_, v___x_553_);
lean_inc_ref_n(v___x_552_, 2);
v___x_555_ = l_Lean_Syntax_node1(v___x_545_, v___x_554_, v___x_552_);
v___x_556_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__6));
v___x_557_ = l_Lean_Name_mkStr4(v___x_513_, v___x_514_, v___x_515_, v___x_556_);
v___x_558_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__7));
v___x_559_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_559_, 0, v___x_545_);
lean_ctor_set(v___x_559_, 1, v___x_558_);
lean_inc(v_fst_539_);
v___x_560_ = l_Lean_Syntax_node4(v___x_545_, v___x_557_, v_fst_539_, v___x_552_, v___x_559_, v_act_530_);
v___x_561_ = l_Lean_Syntax_node4(v___x_545_, v___x_547_, v___x_549_, v___x_552_, v___x_555_, v___x_560_);
v___x_562_ = lean_array_push(v_snd_540_, v___x_561_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_562_);
v___x_564_ = v___x_542_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_fst_539_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_562_);
v___x_564_ = v_reuseFailAlloc_568_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_566_; 
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 0, v___x_564_);
v___x_566_ = v___x_537_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_564_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
}
}
else
{
lean_object* v_a_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_578_; 
lean_dec(v_act_530_);
lean_dec_ref(v___x_515_);
lean_dec_ref(v___x_514_);
lean_dec_ref(v___x_513_);
v_a_571_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_578_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_578_ == 0)
{
v___x_573_ = v___x_534_;
v_isShared_574_ = v_isSharedCheck_578_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_a_571_);
lean_dec(v___x_534_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_578_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_576_; 
if (v_isShared_574_ == 0)
{
v___x_576_ = v___x_573_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_a_571_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
return v___x_576_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed(lean_object** _args){
lean_object* v_baseId_600_ = _args[0];
lean_object* v___y_601_ = _args[1];
lean_object* v___x_602_ = _args[2];
lean_object* v___x_603_ = _args[3];
lean_object* v___x_604_ = _args[4];
lean_object* v___x_605_ = _args[5];
lean_object* v_args_606_ = _args[6];
lean_object* v_inQuot_607_ = _args[7];
lean_object* v_inBinder_608_ = _args[8];
lean_object* v_____r_609_ = _args[9];
lean_object* v___y_610_ = _args[10];
lean_object* v___y_611_ = _args[11];
lean_object* v___y_612_ = _args[12];
lean_object* v___y_613_ = _args[13];
lean_object* v___y_614_ = _args[14];
lean_object* v___y_615_ = _args[15];
lean_object* v___y_616_ = _args[16];
lean_object* v___y_617_ = _args[17];
_start:
{
uint8_t v___y_23238__boxed_618_; uint8_t v_inQuot_boxed_619_; uint8_t v_inBinder_boxed_620_; lean_object* v_res_621_; 
v___y_23238__boxed_618_ = lean_unbox(v___y_601_);
v_inQuot_boxed_619_ = lean_unbox(v_inQuot_607_);
v_inBinder_boxed_620_ = lean_unbox(v_inBinder_608_);
v_res_621_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(v_baseId_600_, v___y_23238__boxed_618_, v___x_602_, v___x_603_, v___x_604_, v___x_605_, v_args_606_, v_inQuot_boxed_619_, v_inBinder_boxed_620_, v_____r_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec_ref(v_args_606_);
lean_dec(v___x_605_);
return v_res_621_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2(void){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Array_instInhabited___redArg();
return v___x_622_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3(void){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_623_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2);
v___x_624_ = lean_box(0);
v___x_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
lean_ctor_set(v___x_625_, 1, v___x_623_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(lean_object* v_baseId_628_, uint8_t v_inQuot_629_, uint8_t v_inBinder_630_, size_t v_sz_631_, size_t v_i_632_, lean_object* v_bs_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_){
_start:
{
uint8_t v___x_642_; 
v___x_642_ = lean_usize_dec_lt(v_i_632_, v_sz_631_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___x_644_; 
lean_dec(v_baseId_628_);
v___x_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_643_, 0, v_bs_633_);
lean_ctor_set(v___x_643_, 1, v___y_634_);
v___x_644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
return v___x_644_;
}
else
{
lean_object* v_v_645_; lean_object* v___x_646_; lean_object* v_bs_x27_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v_v_645_ = lean_array_uget(v_bs_633_, v_i_632_);
v___x_646_ = lean_unsigned_to_nat(0u);
v_bs_x27_647_ = lean_array_uset(v_bs_633_, v_i_632_, v___x_646_);
v___x_648_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
lean_inc(v_baseId_628_);
v___x_649_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_628_, v_inQuot_629_, v_inBinder_630_, v_v_645_, v___x_648_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_);
if (lean_obj_tag(v___x_649_) == 0)
{
lean_object* v_a_650_; size_t v___x_651_; size_t v___x_652_; lean_object* v___x_653_; 
v_a_650_ = lean_ctor_get(v___x_649_, 0);
lean_inc(v_a_650_);
lean_dec_ref_known(v___x_649_, 1);
v___x_651_ = ((size_t)1ULL);
v___x_652_ = lean_usize_add(v_i_632_, v___x_651_);
v___x_653_ = lean_array_uset(v_bs_x27_647_, v_i_632_, v_a_650_);
v_i_632_ = v___x_652_;
v_bs_633_ = v___x_653_;
goto _start;
}
else
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec_ref(v_bs_x27_647_);
lean_dec_ref(v___y_634_);
lean_dec(v_baseId_628_);
v_a_655_ = lean_ctor_get(v___x_649_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_649_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v___x_649_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_649_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_a_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5(void){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4));
v___x_665_ = l_Lean_stringToMessageData(v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(lean_object* v_baseId_666_, uint8_t v_inQuot_667_, uint8_t v_inBinder_668_, lean_object* v_x_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
if (lean_obj_tag(v_x_669_) == 1)
{
lean_object* v_info_678_; lean_object* v_kind_679_; lean_object* v_args_680_; uint8_t v___y_682_; uint8_t v___y_683_; uint8_t v___y_714_; uint8_t v___y_717_; lean_object* v___x_742_; lean_object* v___x_743_; uint8_t v___x_744_; 
v_info_678_ = lean_ctor_get(v_x_669_, 0);
v_kind_679_ = lean_ctor_get(v_x_669_, 1);
v_args_680_ = lean_ctor_get(v_x_669_, 2);
v___x_742_ = lean_box(0);
v___x_743_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__1));
v___x_744_ = lean_name_eq(v_kind_679_, v___x_743_);
if (v___x_744_ == 0)
{
uint8_t v___x_745_; 
v___x_745_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(v_kind_679_);
if (v___x_745_ == 0)
{
uint8_t v___x_746_; uint8_t v___y_748_; uint8_t v___y_749_; uint8_t v___y_751_; uint8_t v___y_755_; uint8_t v___y_756_; uint8_t v___y_757_; uint8_t v___y_759_; uint8_t v___y_760_; uint8_t v___y_763_; uint8_t v___y_767_; lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
lean_inc_ref(v_args_680_);
lean_inc(v_kind_679_);
lean_inc(v_info_678_);
v___x_746_ = 1;
v___x_781_ = lean_unsigned_to_nat(2u);
v___x_782_ = lean_array_get_size(v_args_680_);
v___x_783_ = lean_nat_dec_le(v___x_781_, v___x_782_);
if (v___x_783_ == 0)
{
v___y_767_ = v___x_745_;
goto v___jp_766_;
}
else
{
lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_784_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3));
v___x_785_ = lean_name_eq(v_kind_679_, v___x_784_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; uint8_t v___x_787_; 
v___x_786_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5));
v___x_787_ = lean_name_eq(v_kind_679_, v___x_786_);
if (v___x_787_ == 0)
{
v___y_767_ = v___x_787_;
goto v___jp_766_;
}
else
{
v___y_751_ = v___x_787_;
goto v___jp_750_;
}
}
else
{
v___y_751_ = v___x_746_;
goto v___jp_750_;
}
}
v___jp_747_:
{
if (v_inQuot_667_ == 0)
{
goto v___jp_740_;
}
else
{
if (v___y_749_ == 0)
{
if (v___y_748_ == 0)
{
goto v___jp_740_;
}
else
{
lean_dec_ref_known(v_x_669_, 3);
v___y_717_ = v___x_746_;
goto v___jp_716_;
}
}
else
{
goto v___jp_740_;
}
}
}
v___jp_750_:
{
uint8_t v___x_752_; 
v___x_752_ = l_Lean_Syntax_isAntiquot(v_x_669_);
if (v___x_752_ == 0)
{
v___y_748_ = v___y_751_;
v___y_749_ = v___x_745_;
goto v___jp_747_;
}
else
{
uint8_t v___x_753_; 
v___x_753_ = l_Lean_Syntax_isEscapedAntiquot(v_x_669_);
if (v___x_753_ == 0)
{
v___y_748_ = v___y_751_;
v___y_749_ = v___y_751_;
goto v___jp_747_;
}
else
{
v___y_748_ = v___y_751_;
v___y_749_ = v___x_745_;
goto v___jp_747_;
}
}
}
v___jp_754_:
{
if (v_inQuot_667_ == 0)
{
v___y_714_ = v___y_757_;
goto v___jp_713_;
}
else
{
if (v___y_756_ == 0)
{
lean_dec_ref_known(v_x_669_, 3);
v___y_682_ = v___y_757_;
v___y_683_ = v___x_746_;
goto v___jp_681_;
}
else
{
if (v___y_755_ == 0)
{
v___y_714_ = v___y_757_;
goto v___jp_713_;
}
else
{
lean_dec_ref_known(v_x_669_, 3);
v___y_682_ = v___y_757_;
v___y_683_ = v___x_746_;
goto v___jp_681_;
}
}
}
}
v___jp_758_:
{
if (v_inBinder_668_ == 0)
{
if (v_inQuot_667_ == 0)
{
uint8_t v___x_761_; 
lean_inc_ref(v_x_669_);
v___x_761_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder(v_x_669_);
v___y_755_ = v___y_759_;
v___y_756_ = v___y_760_;
v___y_757_ = v___x_761_;
goto v___jp_754_;
}
else
{
v___y_755_ = v___y_759_;
v___y_756_ = v___y_760_;
v___y_757_ = v___x_745_;
goto v___jp_754_;
}
}
else
{
v___y_755_ = v___y_759_;
v___y_756_ = v___y_760_;
v___y_757_ = v___x_746_;
goto v___jp_754_;
}
}
v___jp_762_:
{
uint8_t v___x_764_; 
v___x_764_ = l_Lean_Syntax_isAntiquot(v_x_669_);
if (v___x_764_ == 0)
{
v___y_759_ = v___y_763_;
v___y_760_ = v___x_745_;
goto v___jp_758_;
}
else
{
uint8_t v___x_765_; 
v___x_765_ = l_Lean_Syntax_isEscapedAntiquot(v_x_669_);
if (v___x_765_ == 0)
{
v___y_759_ = v___y_763_;
v___y_760_ = v___x_764_;
goto v___jp_758_;
}
else
{
v___y_759_ = v___y_763_;
v___y_760_ = v___y_763_;
goto v___jp_758_;
}
}
}
v___jp_766_:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_768_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0));
v___x_769_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1));
v___x_770_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2));
v___x_771_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1));
v___x_772_ = lean_name_eq(v_kind_679_, v___x_771_);
if (v___x_772_ == 0)
{
v___y_763_ = v___x_745_;
goto v___jp_762_;
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___f_776_; lean_object* v___x_777_; lean_object* v___f_778_; 
v___x_773_ = lean_box(v___y_767_);
v___x_774_ = lean_box(v_inQuot_667_);
v___x_775_ = lean_box(v_inBinder_668_);
lean_inc_ref(v_args_680_);
lean_inc(v_baseId_666_);
v___f_776_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed), 18, 9);
lean_closure_set(v___f_776_, 0, v_baseId_666_);
lean_closure_set(v___f_776_, 1, v___x_773_);
lean_closure_set(v___f_776_, 2, v___x_768_);
lean_closure_set(v___f_776_, 3, v___x_769_);
lean_closure_set(v___f_776_, 4, v___x_770_);
lean_closure_set(v___f_776_, 5, v___x_742_);
lean_closure_set(v___f_776_, 6, v_args_680_);
lean_closure_set(v___f_776_, 7, v___x_774_);
lean_closure_set(v___f_776_, 8, v___x_775_);
v___x_777_ = lean_box(v_inBinder_668_);
lean_inc_ref(v_x_669_);
lean_inc(v_a_674_);
lean_inc_ref(v_a_673_);
lean_inc(v_a_672_);
lean_inc_ref(v_a_671_);
lean_inc_ref(v_a_670_);
v___f_778_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed), 11, 8);
lean_closure_set(v___f_778_, 0, v___x_777_);
lean_closure_set(v___f_778_, 1, v___f_776_);
lean_closure_set(v___f_778_, 2, v_a_670_);
lean_closure_set(v___f_778_, 3, v_a_671_);
lean_closure_set(v___f_778_, 4, v_a_672_);
lean_closure_set(v___f_778_, 5, v_a_673_);
lean_closure_set(v___f_778_, 6, v_a_674_);
lean_closure_set(v___f_778_, 7, v_x_669_);
if (v_inQuot_667_ == 0)
{
lean_object* v___x_779_; 
lean_dec_ref(v_args_680_);
lean_dec(v_kind_679_);
lean_dec_ref_known(v_x_669_, 3);
lean_dec(v_info_678_);
lean_dec_ref(v_a_670_);
lean_dec(v_baseId_666_);
v___x_779_ = l_Lean_Core_withFreshMacroScope___redArg(v___f_778_, v_a_675_, v_a_676_);
return v___x_779_;
}
else
{
if (v___y_767_ == 0)
{
lean_dec_ref(v___f_778_);
v___y_763_ = v___y_767_;
goto v___jp_762_;
}
else
{
lean_object* v___x_780_; 
lean_dec_ref(v_args_680_);
lean_dec(v_kind_679_);
lean_dec_ref_known(v_x_669_, 3);
lean_dec(v_info_678_);
lean_dec_ref(v_a_670_);
lean_dec(v_baseId_666_);
v___x_780_ = l_Lean_Core_withFreshMacroScope___redArg(v___f_778_, v_a_675_, v_a_676_);
return v___x_780_;
}
}
}
}
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; 
lean_dec(v_baseId_666_);
v___x_788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_788_, 0, v_x_669_);
lean_ctor_set(v___x_788_, 1, v_a_670_);
v___x_789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
return v___x_789_;
}
}
else
{
lean_object* v___x_790_; lean_object* v___x_791_; size_t v_sz_792_; size_t v___x_793_; lean_object* v___x_794_; 
lean_inc(v_kind_679_);
lean_inc(v_info_678_);
v___x_790_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3);
v___x_791_ = l_Lean_Syntax_getArgs(v_x_669_);
v_sz_792_ = lean_array_size(v___x_791_);
v___x_793_ = ((size_t)0ULL);
v___x_794_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(v_baseId_666_, v_inQuot_667_, v_inBinder_668_, v_sz_792_, v___x_793_, v___x_791_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
if (lean_obj_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_847_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_847_ == 0)
{
v___x_797_ = v___x_794_;
v_isShared_798_ = v_isSharedCheck_847_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_794_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_847_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v_fst_799_; lean_object* v_snd_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_846_; 
v_fst_799_ = lean_ctor_get(v_a_795_, 0);
v_snd_800_ = lean_ctor_get(v_a_795_, 1);
v_isSharedCheck_846_ = !lean_is_exclusive(v_a_795_);
if (v_isSharedCheck_846_ == 0)
{
v___x_802_ = v_a_795_;
v_isShared_803_ = v_isSharedCheck_846_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_snd_800_);
lean_inc(v_fst_799_);
lean_dec(v_a_795_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_846_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v_snd_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_844_; 
v___x_804_ = lean_unsigned_to_nat(0u);
v___x_805_ = lean_array_get(v___x_790_, v_fst_799_, v___x_804_);
v_snd_806_ = lean_ctor_get(v___x_805_, 1);
v_isSharedCheck_844_ = !lean_is_exclusive(v___x_805_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; 
v_unused_845_ = lean_ctor_get(v___x_805_, 0);
lean_dec(v_unused_845_);
v___x_808_ = v___x_805_;
v_isShared_809_ = v_isSharedCheck_844_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_snd_806_);
lean_dec(v___x_805_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_844_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___y_811_; lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = lean_array_get_size(v_fst_799_);
v___x_823_ = lean_nat_dec_lt(v___x_804_, v___x_822_);
if (v___x_823_ == 0)
{
lean_del_object(v___x_802_);
lean_dec_ref_known(v_x_669_, 3);
v___y_811_ = v_snd_800_;
goto v___jp_810_;
}
else
{
if (v___x_823_ == 0)
{
lean_del_object(v___x_802_);
lean_dec_ref_known(v_x_669_, 3);
v___y_811_ = v_snd_800_;
goto v___jp_810_;
}
else
{
size_t v___x_824_; uint8_t v___x_825_; 
v___x_824_ = lean_usize_of_nat(v___x_822_);
v___x_825_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(v_snd_806_, v___x_744_, v_fst_799_, v___x_793_, v___x_824_);
if (v___x_825_ == 0)
{
lean_del_object(v___x_802_);
lean_dec_ref_known(v_x_669_, 3);
v___y_811_ = v_snd_800_;
goto v___jp_810_;
}
else
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_829_; 
v___x_826_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1);
lean_inc_ref(v_x_669_);
v___x_827_ = l_Lean_MessageData_ofSyntax(v_x_669_);
if (v_isShared_803_ == 0)
{
lean_ctor_set_tag(v___x_802_, 7);
lean_ctor_set(v___x_802_, 1, v___x_827_);
lean_ctor_set(v___x_802_, 0, v___x_826_);
v___x_829_ = v___x_802_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v___x_827_);
v___x_829_ = v_reuseFailAlloc_843_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_830_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5);
v___x_831_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_829_);
lean_ctor_set(v___x_831_, 1, v___x_830_);
v___x_832_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_x_669_, v___x_831_, v_snd_800_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
lean_dec(v_snd_800_);
lean_dec_ref_known(v_x_669_, 3);
if (lean_obj_tag(v___x_832_) == 0)
{
lean_object* v_a_833_; lean_object* v_snd_834_; 
v_a_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_a_833_);
lean_dec_ref_known(v___x_832_, 1);
v_snd_834_ = lean_ctor_get(v_a_833_, 1);
lean_inc(v_snd_834_);
lean_dec(v_a_833_);
v___y_811_ = v_snd_834_;
goto v___jp_810_;
}
else
{
lean_object* v_a_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_842_; 
lean_del_object(v___x_808_);
lean_dec(v_snd_806_);
lean_dec(v_fst_799_);
lean_del_object(v___x_797_);
lean_dec(v_kind_679_);
lean_dec(v_info_678_);
v_a_835_ = lean_ctor_get(v___x_832_, 0);
v_isSharedCheck_842_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_842_ == 0)
{
v___x_837_ = v___x_832_;
v_isShared_838_ = v_isSharedCheck_842_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_a_835_);
lean_dec(v___x_832_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_842_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_840_; 
if (v_isShared_838_ == 0)
{
v___x_840_ = v___x_837_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_a_835_);
v___x_840_ = v_reuseFailAlloc_841_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
return v___x_840_;
}
}
}
}
}
}
}
v___jp_810_:
{
lean_object* v___x_812_; size_t v_sz_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_817_; 
v___x_812_ = l_Array_append___redArg(v___y_811_, v_snd_806_);
lean_dec(v_snd_806_);
v_sz_813_ = lean_array_size(v_fst_799_);
v___x_814_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(v_sz_813_, v___x_793_, v_fst_799_);
v___x_815_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_815_, 0, v_info_678_);
lean_ctor_set(v___x_815_, 1, v_kind_679_);
lean_ctor_set(v___x_815_, 2, v___x_814_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 1, v___x_812_);
lean_ctor_set(v___x_808_, 0, v___x_815_);
v___x_817_ = v___x_808_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_815_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v___x_812_);
v___x_817_ = v_reuseFailAlloc_821_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
lean_object* v___x_819_; 
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 0, v___x_817_);
v___x_819_ = v___x_797_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_817_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
lean_dec(v_kind_679_);
lean_dec_ref_known(v_x_669_, 3);
lean_dec(v_info_678_);
v_a_848_ = lean_ctor_get(v___x_794_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_855_ == 0)
{
v___x_850_ = v___x_794_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_794_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_848_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
v___jp_681_:
{
size_t v_sz_684_; size_t v___x_685_; lean_object* v___x_686_; 
v_sz_684_ = lean_array_size(v_args_680_);
v___x_685_ = ((size_t)0ULL);
v___x_686_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(v_baseId_666_, v___y_683_, v___y_682_, v_sz_684_, v___x_685_, v_args_680_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
if (lean_obj_tag(v___x_686_) == 0)
{
lean_object* v_a_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_704_; 
v_a_687_ = lean_ctor_get(v___x_686_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_704_ == 0)
{
v___x_689_ = v___x_686_;
v_isShared_690_ = v_isSharedCheck_704_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_a_687_);
lean_dec(v___x_686_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_704_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v_fst_691_; lean_object* v_snd_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_703_; 
v_fst_691_ = lean_ctor_get(v_a_687_, 0);
v_snd_692_ = lean_ctor_get(v_a_687_, 1);
v_isSharedCheck_703_ = !lean_is_exclusive(v_a_687_);
if (v_isSharedCheck_703_ == 0)
{
v___x_694_ = v_a_687_;
v_isShared_695_ = v_isSharedCheck_703_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_snd_692_);
lean_inc(v_fst_691_);
lean_dec(v_a_687_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_703_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_696_; lean_object* v___x_698_; 
v___x_696_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_696_, 0, v_info_678_);
lean_ctor_set(v___x_696_, 1, v_kind_679_);
lean_ctor_set(v___x_696_, 2, v_fst_691_);
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 0, v___x_696_);
v___x_698_ = v___x_694_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_snd_692_);
v___x_698_ = v_reuseFailAlloc_702_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_700_; 
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_698_);
v___x_700_ = v___x_689_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v___x_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
}
}
else
{
lean_object* v_a_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_712_; 
lean_dec(v_kind_679_);
lean_dec(v_info_678_);
v_a_705_ = lean_ctor_get(v___x_686_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_712_ == 0)
{
v___x_707_ = v___x_686_;
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_a_705_);
lean_dec(v___x_686_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_a_705_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
v___jp_713_:
{
uint8_t v___x_715_; 
v___x_715_ = l_Lean_Syntax_isQuot(v_x_669_);
lean_dec_ref_known(v_x_669_, 3);
v___y_682_ = v___y_714_;
v___y_683_ = v___x_715_;
goto v___jp_681_;
}
v___jp_716_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_718_ = lean_unsigned_to_nat(1u);
v___x_719_ = lean_array_fget_borrowed(v_args_680_, v___x_718_);
lean_inc(v___x_719_);
v___x_720_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_666_, v___y_717_, v_inBinder_668_, v___x_719_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
if (lean_obj_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_739_; 
v_a_721_ = lean_ctor_get(v___x_720_, 0);
v_isSharedCheck_739_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_739_ == 0)
{
v___x_723_ = v___x_720_;
v_isShared_724_ = v_isSharedCheck_739_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_a_721_);
lean_dec(v___x_720_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_739_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v_fst_725_; lean_object* v_snd_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_738_; 
v_fst_725_ = lean_ctor_get(v_a_721_, 0);
v_snd_726_ = lean_ctor_get(v_a_721_, 1);
v_isSharedCheck_738_ = !lean_is_exclusive(v_a_721_);
if (v_isSharedCheck_738_ == 0)
{
v___x_728_ = v_a_721_;
v_isShared_729_ = v_isSharedCheck_738_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_snd_726_);
lean_inc(v_fst_725_);
lean_dec(v_a_721_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_738_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_733_; 
v___x_730_ = lean_array_set(v_args_680_, v___x_718_, v_fst_725_);
v___x_731_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_731_, 0, v_info_678_);
lean_ctor_set(v___x_731_, 1, v_kind_679_);
lean_ctor_set(v___x_731_, 2, v___x_730_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_731_);
v___x_733_ = v___x_728_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_snd_726_);
v___x_733_ = v_reuseFailAlloc_737_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_735_; 
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___x_733_);
v___x_735_ = v___x_723_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
}
}
else
{
lean_dec_ref(v_args_680_);
lean_dec(v_kind_679_);
lean_dec(v_info_678_);
return v___x_720_;
}
}
v___jp_740_:
{
uint8_t v___x_741_; 
v___x_741_ = l_Lean_Syntax_isQuot(v_x_669_);
lean_dec_ref_known(v_x_669_, 3);
v___y_717_ = v___x_741_;
goto v___jp_716_;
}
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; 
lean_dec(v_baseId_666_);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v_x_669_);
lean_ctor_set(v___x_856_, 1, v_a_670_);
v___x_857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
return v___x_857_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(lean_object* v_baseId_858_, uint8_t v___y_859_, uint8_t v___y_860_, size_t v_sz_861_, size_t v_i_862_, lean_object* v_bs_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
uint8_t v___x_872_; 
v___x_872_ = lean_usize_dec_lt(v_i_862_, v_sz_861_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; lean_object* v___x_874_; 
lean_dec(v_baseId_858_);
v___x_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_873_, 0, v_bs_863_);
lean_ctor_set(v___x_873_, 1, v___y_864_);
v___x_874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
return v___x_874_;
}
else
{
lean_object* v_v_875_; lean_object* v___x_876_; lean_object* v_bs_x27_877_; lean_object* v___x_878_; 
v_v_875_ = lean_array_uget(v_bs_863_, v_i_862_);
v___x_876_ = lean_unsigned_to_nat(0u);
v_bs_x27_877_ = lean_array_uset(v_bs_863_, v_i_862_, v___x_876_);
lean_inc(v_baseId_858_);
v___x_878_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_858_, v___y_859_, v___y_860_, v_v_875_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
if (lean_obj_tag(v___x_878_) == 0)
{
lean_object* v_a_879_; lean_object* v_fst_880_; lean_object* v_snd_881_; size_t v___x_882_; size_t v___x_883_; lean_object* v___x_884_; 
v_a_879_ = lean_ctor_get(v___x_878_, 0);
lean_inc(v_a_879_);
lean_dec_ref_known(v___x_878_, 1);
v_fst_880_ = lean_ctor_get(v_a_879_, 0);
lean_inc(v_fst_880_);
v_snd_881_ = lean_ctor_get(v_a_879_, 1);
lean_inc(v_snd_881_);
lean_dec(v_a_879_);
v___x_882_ = ((size_t)1ULL);
v___x_883_ = lean_usize_add(v_i_862_, v___x_882_);
v___x_884_ = lean_array_uset(v_bs_x27_877_, v_i_862_, v_fst_880_);
v_i_862_ = v___x_883_;
v_bs_863_ = v___x_884_;
v___y_864_ = v_snd_881_;
goto _start;
}
else
{
lean_object* v_a_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_893_; 
lean_dec_ref(v_bs_x27_877_);
lean_dec(v_baseId_858_);
v_a_886_ = lean_ctor_get(v___x_878_, 0);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_893_ == 0)
{
v___x_888_ = v___x_878_;
v_isShared_889_ = v_isSharedCheck_893_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_a_886_);
lean_dec(v___x_878_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_893_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_891_; 
if (v_isShared_889_ == 0)
{
v___x_891_ = v___x_888_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_a_886_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0___boxed(lean_object* v_baseId_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v_sz_897_, lean_object* v_i_898_, lean_object* v_bs_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
uint8_t v___y_23178__boxed_908_; uint8_t v___y_23179__boxed_909_; size_t v_sz_boxed_910_; size_t v_i_boxed_911_; lean_object* v_res_912_; 
v___y_23178__boxed_908_ = lean_unbox(v___y_895_);
v___y_23179__boxed_909_ = lean_unbox(v___y_896_);
v_sz_boxed_910_ = lean_unbox_usize(v_sz_897_);
lean_dec(v_sz_897_);
v_i_boxed_911_ = lean_unbox_usize(v_i_898_);
lean_dec(v_i_898_);
v_res_912_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(v_baseId_894_, v___y_23178__boxed_908_, v___y_23179__boxed_909_, v_sz_boxed_910_, v_i_boxed_911_, v_bs_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___boxed(lean_object* v_baseId_913_, lean_object* v_inQuot_914_, lean_object* v_inBinder_915_, lean_object* v_sz_916_, lean_object* v_i_917_, lean_object* v_bs_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
uint8_t v_inQuot_boxed_927_; uint8_t v_inBinder_boxed_928_; size_t v_sz_boxed_929_; size_t v_i_boxed_930_; lean_object* v_res_931_; 
v_inQuot_boxed_927_ = lean_unbox(v_inQuot_914_);
v_inBinder_boxed_928_ = lean_unbox(v_inBinder_915_);
v_sz_boxed_929_ = lean_unbox_usize(v_sz_916_);
lean_dec(v_sz_916_);
v_i_boxed_930_ = lean_unbox_usize(v_i_917_);
lean_dec(v_i_917_);
v_res_931_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(v_baseId_913_, v_inQuot_boxed_927_, v_inBinder_boxed_928_, v_sz_boxed_929_, v_i_boxed_930_, v_bs_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
return v_res_931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___boxed(lean_object* v_baseId_932_, lean_object* v_inQuot_933_, lean_object* v_inBinder_934_, lean_object* v_x_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_){
_start:
{
uint8_t v_inQuot_boxed_944_; uint8_t v_inBinder_boxed_945_; lean_object* v_res_946_; 
v_inQuot_boxed_944_ = lean_unbox(v_inQuot_933_);
v_inBinder_boxed_945_ = lean_unbox(v_inBinder_934_);
v_res_946_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_932_, v_inQuot_boxed_944_, v_inBinder_boxed_945_, v_x_935_, v_a_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
return v_res_946_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(lean_object* v_00_u03b2_947_, lean_object* v_x_948_, lean_object* v_x_949_){
_start:
{
uint8_t v___x_950_; 
v___x_950_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_x_948_, v_x_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___boxed(lean_object* v_00_u03b2_951_, lean_object* v_x_952_, lean_object* v_x_953_){
_start:
{
uint8_t v_res_954_; lean_object* v_r_955_; 
v_res_954_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(v_00_u03b2_951_, v_x_952_, v_x_953_);
lean_dec(v_x_953_);
lean_dec_ref(v_x_952_);
v_r_955_ = lean_box(v_res_954_);
return v_r_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(lean_object* v_00_u03b1_956_, lean_object* v_ref_957_, lean_object* v_msg_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v___x_967_; 
v___x_967_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_ref_957_, v_msg_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___boxed(lean_object* v_00_u03b1_968_, lean_object* v_ref_969_, lean_object* v_msg_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(v_00_u03b1_968_, v_ref_969_, v_msg_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_);
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v_ref_969_);
return v_res_979_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(lean_object* v_xs_980_, lean_object* v_ys_981_, lean_object* v_hsz_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
uint8_t v___x_985_; 
v___x_985_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_xs_980_, v_ys_981_, v_x_983_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___boxed(lean_object* v_xs_986_, lean_object* v_ys_987_, lean_object* v_hsz_988_, lean_object* v_x_989_, lean_object* v_x_990_){
_start:
{
uint8_t v_res_991_; lean_object* v_r_992_; 
v_res_991_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(v_xs_986_, v_ys_987_, v_hsz_988_, v_x_989_, v_x_990_);
lean_dec_ref(v_ys_987_);
lean_dec_ref(v_xs_986_);
v_r_992_ = lean_box(v_res_991_);
return v_r_992_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(lean_object* v_00_u03b2_993_, lean_object* v_x_994_, size_t v_x_995_, lean_object* v_x_996_){
_start:
{
uint8_t v___x_997_; 
v___x_997_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_994_, v_x_995_, v_x_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___boxed(lean_object* v_00_u03b2_998_, lean_object* v_x_999_, lean_object* v_x_1000_, lean_object* v_x_1001_){
_start:
{
size_t v_x_23947__boxed_1002_; uint8_t v_res_1003_; lean_object* v_r_1004_; 
v_x_23947__boxed_1002_ = lean_unbox_usize(v_x_1000_);
lean_dec(v_x_1000_);
v_res_1003_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(v_00_u03b2_998_, v_x_999_, v_x_23947__boxed_1002_, v_x_1001_);
lean_dec(v_x_1001_);
lean_dec_ref(v_x_999_);
v_r_1004_ = lean_box(v_res_1003_);
return v_r_1004_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(lean_object* v_00_u03b1_1005_, lean_object* v_msg_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_1006_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1016_, lean_object* v_msg_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v_res_1026_; 
v_res_1026_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(v_00_u03b1_1016_, v_msg_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec_ref(v___y_1018_);
return v_res_1026_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(lean_object* v_00_u03b2_1027_, lean_object* v_keys_1028_, lean_object* v_vals_1029_, lean_object* v_heq_1030_, lean_object* v_i_1031_, lean_object* v_k_1032_){
_start:
{
uint8_t v___x_1033_; 
v___x_1033_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_keys_1028_, v_i_1031_, v_k_1032_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1034_, lean_object* v_keys_1035_, lean_object* v_vals_1036_, lean_object* v_heq_1037_, lean_object* v_i_1038_, lean_object* v_k_1039_){
_start:
{
uint8_t v_res_1040_; lean_object* v_r_1041_; 
v_res_1040_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(v_00_u03b2_1034_, v_keys_1035_, v_vals_1036_, v_heq_1037_, v_i_1038_, v_k_1039_);
lean_dec(v_k_1039_);
lean_dec_ref(v_vals_1036_);
lean_dec_ref(v_keys_1035_);
v_r_1041_ = lean_box(v_res_1040_);
return v_r_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(lean_object* v___x_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
lean_object* v_toCold_1046_; lean_object* v_quotContext_1047_; lean_object* v_currMacroScope_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v_toCold_1046_ = lean_ctor_get(v___y_1043_, 0);
lean_inc_ref(v_toCold_1046_);
lean_dec_ref(v___y_1043_);
v_quotContext_1047_ = lean_ctor_get(v_toCold_1046_, 8);
lean_inc(v_quotContext_1047_);
v_currMacroScope_1048_ = lean_ctor_get(v_toCold_1046_, 9);
lean_inc(v_currMacroScope_1048_);
lean_dec_ref(v_toCold_1046_);
v___x_1049_ = l_Lean_addMacroScope(v_quotContext_1047_, v___x_1042_, v_currMacroScope_1048_);
v___x_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1049_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed(lean_object* v___x_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(v___x_1051_, v___y_1052_, v___y_1053_);
lean_dec(v___y_1053_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg(lean_object* v_stx_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_){
_start:
{
uint8_t v___x_1069_; 
v___x_1069_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(v_stx_1061_);
if (v___x_1069_ == 0)
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1070_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
v___x_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1070_);
lean_ctor_set(v___x_1071_, 1, v_stx_1061_);
v___x_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
return v___x_1072_;
}
else
{
uint8_t v___x_1073_; lean_object* v___f_1074_; lean_object* v___x_1075_; 
v___x_1073_ = 0;
v___f_1074_ = ((lean_object*)(l_Lean_Elab_Do_expandNestedActions___redArg___closed__2));
v___x_1075_ = l_Lean_Core_withFreshMacroScope___redArg(v___f_1074_, v_a_1066_, v_a_1067_);
if (lean_obj_tag(v___x_1075_) == 0)
{
lean_object* v_a_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v_a_1076_ = lean_ctor_get(v___x_1075_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v___x_1075_, 1);
v___x_1077_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
v___x_1078_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_a_1076_, v___x_1073_, v___x_1073_, v_stx_1061_, v___x_1077_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_);
if (lean_obj_tag(v___x_1078_) == 0)
{
lean_object* v_a_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1095_; 
v_a_1079_ = lean_ctor_get(v___x_1078_, 0);
v_isSharedCheck_1095_ = !lean_is_exclusive(v___x_1078_);
if (v_isSharedCheck_1095_ == 0)
{
v___x_1081_ = v___x_1078_;
v_isShared_1082_ = v_isSharedCheck_1095_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_a_1079_);
lean_dec(v___x_1078_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1095_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v_fst_1083_; lean_object* v_snd_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1094_; 
v_fst_1083_ = lean_ctor_get(v_a_1079_, 0);
v_snd_1084_ = lean_ctor_get(v_a_1079_, 1);
v_isSharedCheck_1094_ = !lean_is_exclusive(v_a_1079_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1086_ = v_a_1079_;
v_isShared_1087_ = v_isSharedCheck_1094_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_snd_1084_);
lean_inc(v_fst_1083_);
lean_dec(v_a_1079_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1094_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
lean_object* v___x_1089_; 
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 1, v_fst_1083_);
lean_ctor_set(v___x_1086_, 0, v_snd_1084_);
v___x_1089_ = v___x_1086_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_snd_1084_);
lean_ctor_set(v_reuseFailAlloc_1093_, 1, v_fst_1083_);
v___x_1089_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
lean_object* v___x_1091_; 
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 0, v___x_1089_);
v___x_1091_ = v___x_1081_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
}
else
{
lean_object* v_a_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1103_; 
v_a_1096_ = lean_ctor_get(v___x_1078_, 0);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1078_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1098_ = v___x_1078_;
v_isShared_1099_ = v_isSharedCheck_1103_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_a_1096_);
lean_dec(v___x_1078_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1103_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
lean_object* v___x_1101_; 
if (v_isShared_1099_ == 0)
{
v___x_1101_ = v___x_1098_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v_a_1096_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
}
else
{
lean_object* v_a_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1111_; 
lean_dec(v_stx_1061_);
v_a_1104_ = lean_ctor_get(v___x_1075_, 0);
v_isSharedCheck_1111_ = !lean_is_exclusive(v___x_1075_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1106_ = v___x_1075_;
v_isShared_1107_ = v_isSharedCheck_1111_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_a_1104_);
lean_dec(v___x_1075_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1111_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1109_; 
if (v_isShared_1107_ == 0)
{
v___x_1109_ = v___x_1106_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v_a_1104_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___boxed(lean_object* v_stx_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v_res_1120_; 
v_res_1120_ = l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_);
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec_ref(v_a_1113_);
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions(lean_object* v_kind_1121_, lean_object* v_stx_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_){
_start:
{
lean_object* v___x_1130_; 
v___x_1130_ = l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___boxed(lean_object* v_kind_1131_, lean_object* v_stx_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Lean_Elab_Do_expandNestedActions(v_kind_1131_, v_stx_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_);
lean_dec(v_a_1138_);
lean_dec_ref(v_a_1137_);
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec_ref(v_a_1133_);
lean_dec(v_kind_1131_);
return v_res_1140_;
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
