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
lean_object* l_Lean_Core_withFreshMacroScope___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(lean_object* v_keys_249_, lean_object* v_k_250_, uint8_t v_miss_251_, size_t v_i_252_){
_start:
{
size_t v___x_253_; uint8_t v___x_254_; 
v___x_253_ = lean_array_size(v_keys_249_);
v___x_254_ = lean_usize_dec_lt(v_i_252_, v___x_253_);
if (v___x_254_ == 0)
{
return v_miss_251_;
}
else
{
lean_object* v_key_255_; uint8_t v___x_256_; 
v_key_255_ = lean_array_uget_borrowed(v_keys_249_, v_i_252_);
v___x_256_ = lean_name_eq(v_k_250_, v_key_255_);
if (v___x_256_ == 0)
{
size_t v___x_257_; size_t v___x_258_; 
v___x_257_ = ((size_t)1ULL);
v___x_258_ = lean_usize_add(v_i_252_, v___x_257_);
v_i_252_ = v___x_258_;
goto _start;
}
else
{
return v___x_256_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_keys_260_, lean_object* v_k_261_, lean_object* v_miss_262_, lean_object* v_i_263_){
_start:
{
uint8_t v_miss_boxed_264_; size_t v_i_boxed_265_; uint8_t v_res_266_; lean_object* v_r_267_; 
v_miss_boxed_264_ = lean_unbox(v_miss_262_);
v_i_boxed_265_ = lean_unbox_usize(v_i_263_);
lean_dec(v_i_263_);
v_res_266_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_keys_260_, v_k_261_, v_miss_boxed_264_, v_i_boxed_265_);
lean_dec(v_k_261_);
lean_dec_ref(v_keys_260_);
v_r_267_ = lean_box(v_res_266_);
return v_r_267_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(lean_object* v_x_268_, size_t v_x_269_, lean_object* v_x_270_){
_start:
{
if (lean_ptr_tag(v_x_268_) == 0)
{
lean_object* v_es_271_; lean_object* v___x_272_; size_t v___x_273_; size_t v___x_274_; lean_object* v_j_275_; lean_object* v___x_276_; 
v_es_271_ = lean_ctor_get(v_x_268_, 0);
v___x_272_ = lean_box(2);
v___x_273_ = ((size_t)31ULL);
v___x_274_ = lean_usize_land(v_x_269_, v___x_273_);
v_j_275_ = lean_usize_to_nat(v___x_274_);
v___x_276_ = lean_array_get_borrowed(v___x_272_, v_es_271_, v_j_275_);
lean_dec(v_j_275_);
switch(lean_obj_tag(v___x_276_))
{
case 0:
{
lean_object* v_key_277_; uint8_t v___x_278_; 
v_key_277_ = lean_ctor_get(v___x_276_, 0);
v___x_278_ = lean_name_eq(v_x_270_, v_key_277_);
return v___x_278_;
}
case 1:
{
lean_object* v_node_279_; size_t v___x_280_; size_t v___x_281_; 
v_node_279_ = lean_ctor_get(v___x_276_, 0);
v___x_280_ = ((size_t)5ULL);
v___x_281_ = lean_usize_shift_right(v_x_269_, v___x_280_);
v_x_268_ = v_node_279_;
v_x_269_ = v___x_281_;
goto _start;
}
case 2:
{
uint8_t v___x_283_; 
v___x_283_ = 0;
return v___x_283_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_284_; uint8_t v___x_285_; size_t v_i_286_; uint8_t v___x_287_; 
v_ks_284_ = lean_ctor_get(v_x_268_, 0);
v___x_285_ = 0;
v_i_286_ = ((size_t)0ULL);
v___x_287_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_ks_284_, v_x_270_, v___x_285_, v_i_286_);
return v___x_287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg___boxed(lean_object* v_x_288_, lean_object* v_x_289_, lean_object* v_x_290_){
_start:
{
size_t v_x_16518__boxed_291_; uint8_t v_res_292_; lean_object* v_r_293_; 
v_x_16518__boxed_291_ = lean_unbox_usize(v_x_289_);
lean_dec(v_x_289_);
v_res_292_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_288_, v_x_16518__boxed_291_, v_x_290_);
lean_dec(v_x_290_);
lean_dec_ref(v_x_288_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(lean_object* v_x_294_, lean_object* v_x_295_){
_start:
{
uint64_t v___y_297_; 
if (lean_obj_tag(v_x_295_) == 0)
{
uint64_t v___x_300_; 
v___x_300_ = 1723ULL;
v___y_297_ = v___x_300_;
goto v___jp_296_;
}
else
{
uint64_t v_hash_301_; 
v_hash_301_ = lean_ctor_get_uint64(v_x_295_, sizeof(void*)*2);
v___y_297_ = v_hash_301_;
goto v___jp_296_;
}
v___jp_296_:
{
size_t v___x_298_; uint8_t v___x_299_; 
v___x_298_ = lean_uint64_to_usize(v___y_297_);
v___x_299_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_294_, v___x_298_, v_x_295_);
return v___x_299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg___boxed(lean_object* v_x_302_, lean_object* v_x_303_){
_start:
{
uint8_t v_res_304_; lean_object* v_r_305_; 
v_res_304_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_x_302_, v_x_303_);
lean_dec(v_x_303_);
lean_dec_ref(v_x_302_);
v_r_305_ = lean_box(v_res_304_);
return v_r_305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(size_t v_sz_306_, size_t v_i_307_, lean_object* v_bs_308_){
_start:
{
uint8_t v___x_309_; 
v___x_309_ = lean_usize_dec_lt(v_i_307_, v_sz_306_);
if (v___x_309_ == 0)
{
return v_bs_308_;
}
else
{
lean_object* v_v_310_; lean_object* v_fst_311_; lean_object* v___x_312_; lean_object* v_bs_x27_313_; size_t v___x_314_; size_t v___x_315_; lean_object* v___x_316_; 
v_v_310_ = lean_array_uget_borrowed(v_bs_308_, v_i_307_);
v_fst_311_ = lean_ctor_get(v_v_310_, 0);
lean_inc(v_fst_311_);
v___x_312_ = lean_unsigned_to_nat(0u);
v_bs_x27_313_ = lean_array_uset(v_bs_308_, v_i_307_, v___x_312_);
v___x_314_ = ((size_t)1ULL);
v___x_315_ = lean_usize_add(v_i_307_, v___x_314_);
v___x_316_ = lean_array_uset(v_bs_x27_313_, v_i_307_, v_fst_311_);
v_i_307_ = v___x_315_;
v_bs_308_ = v___x_316_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5___boxed(lean_object* v_sz_318_, lean_object* v_i_319_, lean_object* v_bs_320_){
_start:
{
size_t v_sz_boxed_321_; size_t v_i_boxed_322_; lean_object* v_res_323_; 
v_sz_boxed_321_ = lean_unbox_usize(v_sz_318_);
lean_dec(v_sz_318_);
v_i_boxed_322_ = lean_unbox_usize(v_i_319_);
lean_dec(v_i_319_);
v_res_323_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(v_sz_boxed_321_, v_i_boxed_322_, v_bs_320_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(lean_object* v_msgData_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
lean_object* v___x_330_; lean_object* v_env_331_; uint8_t v___x_332_; lean_object* v_env_333_; lean_object* v___x_334_; lean_object* v_toCold_335_; lean_object* v_mctx_336_; lean_object* v_lctx_337_; lean_object* v_options_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_330_ = lean_st_ref_get(v___y_328_);
v_env_331_ = lean_ctor_get(v___x_330_, 0);
lean_inc_ref(v_env_331_);
lean_dec(v___x_330_);
v___x_332_ = 0;
v_env_333_ = l_Lean_Environment_setRecordingDeps(v_env_331_, v___x_332_);
v___x_334_ = lean_st_ref_get(v___y_326_);
v_toCold_335_ = lean_ctor_get(v___y_327_, 0);
v_mctx_336_ = lean_ctor_get(v___x_334_, 0);
lean_inc_ref(v_mctx_336_);
lean_dec(v___x_334_);
v_lctx_337_ = lean_ctor_get(v___y_325_, 2);
v_options_338_ = lean_ctor_get(v_toCold_335_, 2);
lean_inc_ref(v_options_338_);
lean_inc_ref(v_lctx_337_);
v___x_339_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_339_, 0, v_env_333_);
lean_ctor_set(v___x_339_, 1, v_mctx_336_);
lean_ctor_set(v___x_339_, 2, v_lctx_337_);
lean_ctor_set(v___x_339_, 3, v_options_338_);
v___x_340_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_340_, 0, v___x_339_);
lean_ctor_set(v___x_340_, 1, v_msgData_324_);
v___x_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6___boxed(lean_object* v_msgData_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(v_msgData_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(lean_object* v_msg_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_ref_355_; lean_object* v___x_356_; lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_365_; 
v_ref_355_ = lean_ctor_get(v___y_352_, 2);
v___x_356_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4_spec__6(v_msg_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
v_a_357_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_365_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_365_ == 0)
{
v___x_359_ = v___x_356_;
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_dec(v___x_356_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_363_; 
lean_inc(v_ref_355_);
v___x_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_361_, 0, v_ref_355_);
lean_ctor_set(v___x_361_, 1, v_a_357_);
if (v_isShared_360_ == 0)
{
lean_ctor_set_tag(v___x_359_, 1);
lean_ctor_set(v___x_359_, 0, v___x_361_);
v___x_363_ = v___x_359_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_361_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg___boxed(lean_object* v_msg_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(lean_object* v_ref_373_, lean_object* v_msg_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
lean_object* v_toCold_383_; lean_object* v_currRecDepth_384_; lean_object* v_ref_385_; uint16_t v_optionFlags_386_; uint8_t v_suppressElabErrors_387_; uint8_t v_checkDeprecated_388_; uint8_t v_isRecordingDeps_389_; lean_object* v_ref_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v_toCold_383_ = lean_ctor_get(v___y_380_, 0);
v_currRecDepth_384_ = lean_ctor_get(v___y_380_, 1);
v_ref_385_ = lean_ctor_get(v___y_380_, 2);
v_optionFlags_386_ = lean_ctor_get_uint16(v___y_380_, sizeof(void*)*3);
v_suppressElabErrors_387_ = lean_ctor_get_uint8(v___y_380_, sizeof(void*)*3 + 2);
v_checkDeprecated_388_ = lean_ctor_get_uint8(v___y_380_, sizeof(void*)*3 + 3);
v_isRecordingDeps_389_ = lean_ctor_get_uint8(v___y_380_, sizeof(void*)*3 + 4);
v_ref_390_ = l_Lean_replaceRef(v_ref_373_, v_ref_385_);
lean_inc(v_currRecDepth_384_);
lean_inc_ref(v_toCold_383_);
v___x_391_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_391_, 0, v_toCold_383_);
lean_ctor_set(v___x_391_, 1, v_currRecDepth_384_);
lean_ctor_set(v___x_391_, 2, v_ref_390_);
lean_ctor_set_uint16(v___x_391_, sizeof(void*)*3, v_optionFlags_386_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*3 + 2, v_suppressElabErrors_387_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*3 + 3, v_checkDeprecated_388_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*3 + 4, v_isRecordingDeps_389_);
v___x_392_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_374_, v___y_378_, v___y_379_, v___x_391_, v___y_381_);
lean_dec_ref_known(v___x_391_, 3);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg___boxed(lean_object* v_ref_393_, lean_object* v_msg_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_ref_393_, v_msg_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v_ref_393_);
return v_res_403_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__0));
v___x_406_ = l_Lean_stringToMessageData(v___x_405_);
return v___x_406_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__2));
v___x_409_ = l_Lean_stringToMessageData(v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(uint8_t v_inBinder_410_, lean_object* v___f_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_x_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
if (v_inBinder_410_ == 0)
{
lean_object* v___x_421_; lean_object* v___x_422_; 
lean_dec(v_x_417_);
v___x_421_ = lean_box(0);
lean_inc(v_a_416_);
lean_inc_ref(v_a_415_);
lean_inc(v_a_414_);
lean_inc_ref(v_a_413_);
v___x_422_ = lean_apply_9(v___f_411_, v___x_421_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v___y_418_, v___y_419_, lean_box(0));
return v___x_422_;
}
else
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_423_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1);
lean_inc(v_x_417_);
v___x_424_ = l_Lean_MessageData_ofSyntax(v_x_417_);
v___x_425_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_423_);
lean_ctor_set(v___x_425_, 1, v___x_424_);
v___x_426_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__3);
v___x_427_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_425_);
lean_ctor_set(v___x_427_, 1, v___x_426_);
v___x_428_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_x_417_, v___x_427_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v___y_418_, v___y_419_);
lean_dec_ref(v_a_412_);
lean_dec(v_x_417_);
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; lean_object* v_fst_430_; lean_object* v_snd_431_; lean_object* v___x_432_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_a_429_);
lean_dec_ref_known(v___x_428_, 1);
v_fst_430_ = lean_ctor_get(v_a_429_, 0);
lean_inc(v_fst_430_);
v_snd_431_ = lean_ctor_get(v_a_429_, 1);
lean_inc(v_snd_431_);
lean_dec(v_a_429_);
lean_inc(v_a_416_);
lean_inc_ref(v_a_415_);
lean_inc(v_a_414_);
lean_inc_ref(v_a_413_);
v___x_432_ = lean_apply_9(v___f_411_, v_fst_430_, v_snd_431_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v___y_418_, v___y_419_, lean_box(0));
return v___x_432_;
}
else
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_440_; 
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec_ref(v___f_411_);
v_a_433_ = lean_ctor_get(v___x_428_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v___x_428_);
if (v_isSharedCheck_440_ == 0)
{
v___x_435_ = v___x_428_;
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v___x_428_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_a_433_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed(lean_object* v_inBinder_441_, lean_object* v___f_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_x_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
uint8_t v_inBinder_boxed_452_; lean_object* v_res_453_; 
v_inBinder_boxed_452_ = lean_unbox(v_inBinder_441_);
v_res_453_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1(v_inBinder_boxed_452_, v___f_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_x_448_, v___y_449_, v___y_450_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
lean_dec(v_a_445_);
lean_dec_ref(v_a_444_);
return v_res_453_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(lean_object* v_xs_454_, lean_object* v_ys_455_, lean_object* v_x_456_){
_start:
{
lean_object* v_zero_457_; uint8_t v_isZero_458_; 
v_zero_457_ = lean_unsigned_to_nat(0u);
v_isZero_458_ = lean_nat_dec_eq(v_x_456_, v_zero_457_);
if (v_isZero_458_ == 1)
{
lean_dec(v_x_456_);
return v_isZero_458_;
}
else
{
lean_object* v_one_459_; lean_object* v_n_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v_one_459_ = lean_unsigned_to_nat(1u);
v_n_460_ = lean_nat_sub(v_x_456_, v_one_459_);
lean_dec(v_x_456_);
v___x_461_ = lean_array_fget_borrowed(v_xs_454_, v_n_460_);
v___x_462_ = lean_array_fget_borrowed(v_ys_455_, v_n_460_);
v___x_463_ = l_Lean_Syntax_structEq(v___x_461_, v___x_462_);
if (v___x_463_ == 0)
{
lean_dec(v_n_460_);
return v___x_463_;
}
else
{
v_x_456_ = v_n_460_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg___boxed(lean_object* v_xs_465_, lean_object* v_ys_466_, lean_object* v_x_467_){
_start:
{
uint8_t v_res_468_; lean_object* v_r_469_; 
v_res_468_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_xs_465_, v_ys_466_, v_x_467_);
lean_dec_ref(v_ys_466_);
lean_dec_ref(v_xs_465_);
v_r_469_ = lean_box(v_res_468_);
return v_r_469_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(lean_object* v_snd_470_, uint8_t v___x_471_, lean_object* v_as_472_, size_t v_i_473_, size_t v_stop_474_){
_start:
{
uint8_t v___x_479_; 
v___x_479_ = lean_usize_dec_eq(v_i_473_, v_stop_474_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; lean_object* v_snd_481_; uint8_t v___x_482_; uint8_t v___y_484_; lean_object* v___x_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
v___x_480_ = lean_array_uget_borrowed(v_as_472_, v_i_473_);
v_snd_481_ = lean_ctor_get(v___x_480_, 1);
v___x_482_ = 1;
v___x_485_ = lean_array_get_size(v_snd_481_);
v___x_486_ = lean_array_get_size(v_snd_470_);
v___x_487_ = lean_nat_dec_eq(v___x_485_, v___x_486_);
if (v___x_487_ == 0)
{
v___y_484_ = v___x_471_;
goto v___jp_483_;
}
else
{
uint8_t v___x_488_; 
v___x_488_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_snd_481_, v_snd_470_, v___x_485_);
if (v___x_488_ == 0)
{
v___y_484_ = v___x_471_;
goto v___jp_483_;
}
else
{
goto v___jp_475_;
}
}
v___jp_483_:
{
if (v___y_484_ == 0)
{
goto v___jp_475_;
}
else
{
return v___x_482_;
}
}
}
else
{
uint8_t v___x_489_; 
v___x_489_ = 0;
return v___x_489_;
}
v___jp_475_:
{
size_t v___x_476_; size_t v___x_477_; 
v___x_476_ = ((size_t)1ULL);
v___x_477_ = lean_usize_add(v_i_473_, v___x_476_);
v_i_473_ = v___x_477_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7___boxed(lean_object* v_snd_490_, lean_object* v___x_491_, lean_object* v_as_492_, lean_object* v_i_493_, lean_object* v_stop_494_){
_start:
{
uint8_t v___x_16767__boxed_495_; size_t v_i_boxed_496_; size_t v_stop_boxed_497_; uint8_t v_res_498_; lean_object* v_r_499_; 
v___x_16767__boxed_495_ = lean_unbox(v___x_491_);
v_i_boxed_496_ = lean_unbox_usize(v_i_493_);
lean_dec(v_i_493_);
v_stop_boxed_497_ = lean_unbox_usize(v_stop_494_);
lean_dec(v_stop_494_);
v_res_498_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(v_snd_490_, v___x_16767__boxed_495_, v_as_492_, v_i_boxed_496_, v_stop_boxed_497_);
lean_dec_ref(v_as_492_);
lean_dec_ref(v_snd_490_);
v_r_499_ = lean_box(v_res_498_);
return v_r_499_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4(void){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Array_mkArray0___redArg();
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(lean_object* v_baseId_516_, uint8_t v___y_517_, lean_object* v___x_518_, lean_object* v___x_519_, lean_object* v___x_520_, lean_object* v___x_521_, lean_object* v_args_522_, uint8_t v_inQuot_523_, uint8_t v_inBinder_524_, lean_object* v_____r_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
lean_object* v_act_535_; lean_object* v___y_536_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_584_ = lean_unsigned_to_nat(1u);
v___x_585_ = lean_array_get_borrowed(v___x_521_, v_args_522_, v___x_584_);
lean_inc(v___x_585_);
lean_inc(v_baseId_516_);
v___x_586_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_516_, v_inQuot_523_, v_inBinder_524_, v___x_585_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_);
if (lean_ptr_tag(v___x_586_) == 0)
{
lean_object* v_a_587_; lean_object* v_fst_588_; lean_object* v_snd_589_; lean_object* v___x_590_; uint8_t v___y_592_; lean_object* v_env_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_a_587_ = lean_ctor_get(v___x_586_, 0);
lean_inc(v_a_587_);
lean_dec_ref_known(v___x_586_, 1);
v_fst_588_ = lean_ctor_get(v_a_587_, 0);
lean_inc(v_fst_588_);
v_snd_589_ = lean_ctor_get(v_a_587_, 1);
lean_inc(v_snd_589_);
lean_dec(v_a_587_);
v___x_590_ = lean_st_ref_get(v___y_532_);
v_env_598_ = lean_ctor_get(v___x_590_, 0);
lean_inc_ref(v_env_598_);
lean_dec(v___x_590_);
v___x_599_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__10));
v___x_600_ = l_Lean_Parser_getParserCategory_x3f(v_env_598_, v___x_599_);
lean_dec_ref(v_env_598_);
if (!lean_is_scalar(v___x_600_))
{
lean_object* v_val_601_; lean_object* v_kinds_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v_val_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v___x_600_, 1);
v_kinds_602_ = lean_ctor_get(v_val_601_, 1);
lean_inc_ref(v_kinds_602_);
lean_dec(v_val_601_);
lean_inc(v_fst_588_);
v___x_603_ = l_Lean_Syntax_getKind(v_fst_588_);
v___x_604_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_kinds_602_, v___x_603_);
lean_dec(v___x_603_);
lean_dec_ref(v_kinds_602_);
v___y_592_ = v___x_604_;
goto v___jp_591_;
}
else
{
v___y_592_ = v___y_517_;
goto v___jp_591_;
}
v___jp_591_:
{
if (v___y_592_ == 0)
{
lean_object* v_ref_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v_ref_593_ = lean_ctor_get(v___y_531_, 2);
v___x_594_ = l_Lean_SourceInfo_fromRef(v_ref_593_, v___y_592_);
v___x_595_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__8));
lean_inc_ref(v___x_520_);
lean_inc_ref(v___x_519_);
lean_inc_ref(v___x_518_);
v___x_596_ = l_Lean_Name_mkStr4(v___x_518_, v___x_519_, v___x_520_, v___x_595_);
v___x_597_ = l_Lean_Syntax_node1(v___x_594_, v___x_596_, v_fst_588_);
v_act_535_ = v___x_597_;
v___y_536_ = v_snd_589_;
goto v___jp_534_;
}
else
{
v_act_535_ = v_fst_588_;
v___y_536_ = v_snd_589_;
goto v___jp_534_;
}
}
}
else
{
lean_dec_ref(v___x_520_);
lean_dec_ref(v___x_519_);
lean_dec_ref(v___x_518_);
lean_dec(v_baseId_516_);
return v___x_586_;
}
v___jp_534_:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_537_ = lean_array_get_size(v___y_536_);
v___x_538_ = l_Lean_Name_num___override(v_baseId_516_, v___x_537_);
v___x_539_ = l_Lean_mkIdentFromRef___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__1___redArg(v___x_538_, v___y_517_, v___y_536_, v___y_531_);
if (lean_ptr_tag(v___x_539_) == 0)
{
lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_575_; 
v_a_540_ = lean_ctor_get(v___x_539_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v___x_539_);
if (v_isSharedCheck_575_ == 0)
{
v___x_542_ = v___x_539_;
v_isShared_543_ = v_isSharedCheck_575_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_dec(v___x_539_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_575_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v_fst_544_; lean_object* v_snd_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_574_; 
v_fst_544_ = lean_ctor_get(v_a_540_, 0);
v_snd_545_ = lean_ctor_get(v_a_540_, 1);
v_isSharedCheck_574_ = !lean_is_exclusive(v_a_540_);
if (v_isSharedCheck_574_ == 0)
{
v___x_547_ = v_a_540_;
v_isShared_548_ = v_isSharedCheck_574_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_snd_545_);
lean_inc(v_fst_544_);
lean_dec(v_a_540_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_574_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v_ref_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
v_ref_549_ = lean_ctor_get(v___y_531_, 2);
v___x_550_ = l_Lean_SourceInfo_fromRef(v_ref_549_, v___y_517_);
v___x_551_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__0));
lean_inc_ref_n(v___x_520_, 2);
lean_inc_ref_n(v___x_519_, 2);
lean_inc_ref_n(v___x_518_, 2);
v___x_552_ = l_Lean_Name_mkStr4(v___x_518_, v___x_519_, v___x_520_, v___x_551_);
v___x_553_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__1));
lean_inc_n(v___x_550_, 5);
v___x_554_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_550_);
lean_ctor_set(v___x_554_, 1, v___x_553_);
v___x_555_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__3));
v___x_556_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__4);
v___x_557_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_557_, 0, v___x_550_);
lean_ctor_set(v___x_557_, 1, v___x_555_);
lean_ctor_set(v___x_557_, 2, v___x_556_);
v___x_558_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__5));
v___x_559_ = l_Lean_Name_mkStr4(v___x_518_, v___x_519_, v___x_520_, v___x_558_);
lean_inc_ref_n(v___x_557_, 2);
v___x_560_ = l_Lean_Syntax_node1(v___x_550_, v___x_559_, v___x_557_);
v___x_561_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__6));
v___x_562_ = l_Lean_Name_mkStr4(v___x_518_, v___x_519_, v___x_520_, v___x_561_);
v___x_563_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___closed__7));
v___x_564_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_550_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
lean_inc(v_fst_544_);
v___x_565_ = l_Lean_Syntax_node4(v___x_550_, v___x_562_, v_fst_544_, v___x_557_, v___x_564_, v_act_535_);
v___x_566_ = l_Lean_Syntax_node4(v___x_550_, v___x_552_, v___x_554_, v___x_557_, v___x_560_, v___x_565_);
v___x_567_ = lean_array_push(v_snd_545_, v___x_566_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 1, v___x_567_);
v___x_569_ = v___x_547_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_fst_544_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v___x_567_);
v___x_569_ = v_reuseFailAlloc_573_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_571_; 
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 0, v___x_569_);
v___x_571_ = v___x_542_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_569_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
}
}
else
{
lean_object* v_a_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_583_; 
lean_dec(v_act_535_);
lean_dec_ref(v___x_520_);
lean_dec_ref(v___x_519_);
lean_dec_ref(v___x_518_);
v_a_576_ = lean_ctor_get(v___x_539_, 0);
v_isSharedCheck_583_ = !lean_is_exclusive(v___x_539_);
if (v_isSharedCheck_583_ == 0)
{
v___x_578_ = v___x_539_;
v_isShared_579_ = v_isSharedCheck_583_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_a_576_);
lean_dec(v___x_539_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_583_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_581_; 
if (v_isShared_579_ == 0)
{
v___x_581_ = v___x_578_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_a_576_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed(lean_object** _args){
lean_object* v_baseId_605_ = _args[0];
lean_object* v___y_606_ = _args[1];
lean_object* v___x_607_ = _args[2];
lean_object* v___x_608_ = _args[3];
lean_object* v___x_609_ = _args[4];
lean_object* v___x_610_ = _args[5];
lean_object* v_args_611_ = _args[6];
lean_object* v_inQuot_612_ = _args[7];
lean_object* v_inBinder_613_ = _args[8];
lean_object* v_____r_614_ = _args[9];
lean_object* v___y_615_ = _args[10];
lean_object* v___y_616_ = _args[11];
lean_object* v___y_617_ = _args[12];
lean_object* v___y_618_ = _args[13];
lean_object* v___y_619_ = _args[14];
lean_object* v___y_620_ = _args[15];
lean_object* v___y_621_ = _args[16];
lean_object* v___y_622_ = _args[17];
_start:
{
uint8_t v___y_16903__boxed_623_; uint8_t v_inQuot_boxed_624_; uint8_t v_inBinder_boxed_625_; lean_object* v_res_626_; 
v___y_16903__boxed_623_ = lean_unbox(v___y_606_);
v_inQuot_boxed_624_ = lean_unbox(v_inQuot_612_);
v_inBinder_boxed_625_ = lean_unbox(v_inBinder_613_);
v_res_626_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0(v_baseId_605_, v___y_16903__boxed_623_, v___x_607_, v___x_608_, v___x_609_, v___x_610_, v_args_611_, v_inQuot_boxed_624_, v_inBinder_boxed_625_, v_____r_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec_ref(v_args_611_);
lean_dec(v___x_610_);
return v_res_626_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2(void){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Array_instInhabited___redArg();
return v___x_627_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_628_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__2);
v___x_629_ = lean_box(0);
v___x_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
lean_ctor_set(v___x_630_, 1, v___x_628_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(lean_object* v_baseId_633_, uint8_t v_inQuot_634_, uint8_t v_inBinder_635_, size_t v_sz_636_, size_t v_i_637_, lean_object* v_bs_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
uint8_t v___x_647_; 
v___x_647_ = lean_usize_dec_lt(v_i_637_, v_sz_636_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___x_649_; 
lean_dec(v_baseId_633_);
v___x_648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_648_, 0, v_bs_638_);
lean_ctor_set(v___x_648_, 1, v___y_639_);
v___x_649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_649_, 0, v___x_648_);
return v___x_649_;
}
else
{
lean_object* v_v_650_; lean_object* v___x_651_; lean_object* v_bs_x27_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v_v_650_ = lean_array_uget(v_bs_638_, v_i_637_);
v___x_651_ = lean_unsigned_to_nat(0u);
v_bs_x27_652_ = lean_array_uset(v_bs_638_, v_i_637_, v___x_651_);
v___x_653_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
lean_inc(v_baseId_633_);
v___x_654_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_633_, v_inQuot_634_, v_inBinder_635_, v_v_650_, v___x_653_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
if (lean_ptr_tag(v___x_654_) == 0)
{
lean_object* v_a_655_; size_t v___x_656_; size_t v___x_657_; lean_object* v___x_658_; 
v_a_655_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_a_655_);
lean_dec_ref_known(v___x_654_, 1);
v___x_656_ = ((size_t)1ULL);
v___x_657_ = lean_usize_add(v_i_637_, v___x_656_);
v___x_658_ = lean_array_uset(v_bs_x27_652_, v_i_637_, v_a_655_);
v_i_637_ = v___x_657_;
v_bs_638_ = v___x_658_;
goto _start;
}
else
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_667_; 
lean_dec_ref(v_bs_x27_652_);
lean_dec_ref(v___y_639_);
lean_dec(v_baseId_633_);
v_a_660_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_667_ == 0)
{
v___x_662_ = v___x_654_;
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_654_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_665_; 
if (v_isShared_663_ == 0)
{
v___x_665_ = v___x_662_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_a_660_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5(void){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_669_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__4));
v___x_670_ = l_Lean_stringToMessageData(v___x_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(lean_object* v_baseId_671_, uint8_t v_inQuot_672_, uint8_t v_inBinder_673_, lean_object* v_x_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_){
_start:
{
if (lean_obj_tag(v_x_674_) == 1)
{
lean_object* v_info_683_; lean_object* v_kind_684_; lean_object* v_args_685_; uint8_t v___y_687_; uint8_t v___y_688_; uint8_t v___y_719_; uint8_t v___y_722_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v_info_683_ = lean_ctor_get(v_x_674_, 0);
v_kind_684_ = lean_ctor_get(v_x_674_, 1);
v_args_685_ = lean_ctor_get(v_x_674_, 2);
v___x_747_ = lean_box(0);
v___x_748_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__1));
v___x_749_ = lean_name_eq(v_kind_684_, v___x_748_);
if (v___x_749_ == 0)
{
uint8_t v___x_750_; 
v___x_750_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter(v_kind_684_);
if (v___x_750_ == 0)
{
uint8_t v___x_751_; uint8_t v___y_753_; uint8_t v___y_754_; uint8_t v___y_756_; uint8_t v___y_760_; uint8_t v___y_761_; uint8_t v___y_762_; uint8_t v___y_764_; uint8_t v___y_765_; uint8_t v___y_768_; uint8_t v___y_772_; lean_object* v___x_786_; lean_object* v___x_787_; uint8_t v___x_788_; 
lean_inc_ref(v_args_685_);
lean_inc(v_kind_684_);
lean_inc(v_info_683_);
v___x_751_ = 1;
v___x_786_ = lean_unsigned_to_nat(2u);
v___x_787_ = lean_array_get_size(v_args_685_);
v___x_788_ = lean_nat_dec_le(v___x_786_, v___x_787_);
if (v___x_788_ == 0)
{
v___y_772_ = v___x_750_;
goto v___jp_771_;
}
else
{
lean_object* v___x_789_; uint8_t v___x_790_; 
v___x_789_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__3));
v___x_790_ = lean_name_eq(v_kind_684_, v___x_789_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_791_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__5));
v___x_792_ = lean_name_eq(v_kind_684_, v___x_791_);
if (v___x_792_ == 0)
{
v___y_772_ = v___x_792_;
goto v___jp_771_;
}
else
{
v___y_756_ = v___x_792_;
goto v___jp_755_;
}
}
else
{
v___y_756_ = v___x_751_;
goto v___jp_755_;
}
}
v___jp_752_:
{
if (v_inQuot_672_ == 0)
{
goto v___jp_745_;
}
else
{
if (v___y_754_ == 0)
{
if (v___y_753_ == 0)
{
goto v___jp_745_;
}
else
{
lean_dec_ref_known(v_x_674_, 3);
v___y_722_ = v___x_751_;
goto v___jp_721_;
}
}
else
{
goto v___jp_745_;
}
}
}
v___jp_755_:
{
uint8_t v___x_757_; 
v___x_757_ = l_Lean_Syntax_isAntiquot(v_x_674_);
if (v___x_757_ == 0)
{
v___y_753_ = v___y_756_;
v___y_754_ = v___x_750_;
goto v___jp_752_;
}
else
{
uint8_t v___x_758_; 
v___x_758_ = l_Lean_Syntax_isEscapedAntiquot(v_x_674_);
if (v___x_758_ == 0)
{
v___y_753_ = v___y_756_;
v___y_754_ = v___y_756_;
goto v___jp_752_;
}
else
{
v___y_753_ = v___y_756_;
v___y_754_ = v___x_750_;
goto v___jp_752_;
}
}
}
v___jp_759_:
{
if (v_inQuot_672_ == 0)
{
v___y_719_ = v___y_762_;
goto v___jp_718_;
}
else
{
if (v___y_760_ == 0)
{
lean_dec_ref_known(v_x_674_, 3);
v___y_687_ = v___y_762_;
v___y_688_ = v___x_751_;
goto v___jp_686_;
}
else
{
if (v___y_761_ == 0)
{
v___y_719_ = v___y_762_;
goto v___jp_718_;
}
else
{
lean_dec_ref_known(v_x_674_, 3);
v___y_687_ = v___y_762_;
v___y_688_ = v___x_751_;
goto v___jp_686_;
}
}
}
}
v___jp_763_:
{
if (v_inBinder_673_ == 0)
{
if (v_inQuot_672_ == 0)
{
uint8_t v___x_766_; 
lean_inc_ref(v_x_674_);
v___x_766_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_nestedActionForbiddenBinder(v_x_674_);
v___y_760_ = v___y_765_;
v___y_761_ = v___y_764_;
v___y_762_ = v___x_766_;
goto v___jp_759_;
}
else
{
v___y_760_ = v___y_765_;
v___y_761_ = v___y_764_;
v___y_762_ = v___x_750_;
goto v___jp_759_;
}
}
else
{
v___y_760_ = v___y_765_;
v___y_761_ = v___y_764_;
v___y_762_ = v___x_751_;
goto v___jp_759_;
}
}
v___jp_767_:
{
uint8_t v___x_769_; 
v___x_769_ = l_Lean_Syntax_isAntiquot(v_x_674_);
if (v___x_769_ == 0)
{
v___y_764_ = v___y_768_;
v___y_765_ = v___x_750_;
goto v___jp_763_;
}
else
{
uint8_t v___x_770_; 
v___x_770_ = l_Lean_Syntax_isEscapedAntiquot(v_x_674_);
if (v___x_770_ == 0)
{
v___y_764_ = v___y_768_;
v___y_765_ = v___x_769_;
goto v___jp_763_;
}
else
{
v___y_764_ = v___y_768_;
v___y_765_ = v___y_768_;
goto v___jp_763_;
}
}
}
v___jp_771_:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_773_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__0));
v___x_774_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__1));
v___x_775_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_liftNestedActionDelimiter___closed__2));
v___x_776_ = ((lean_object*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift___closed__1));
v___x_777_ = lean_name_eq(v_kind_684_, v___x_776_);
if (v___x_777_ == 0)
{
v___y_768_ = v___x_750_;
goto v___jp_767_;
}
else
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___f_781_; lean_object* v___x_782_; lean_object* v___f_783_; 
v___x_778_ = lean_box(v___y_772_);
v___x_779_ = lean_box(v_inQuot_672_);
v___x_780_ = lean_box(v_inBinder_673_);
lean_inc_ref(v_args_685_);
lean_inc(v_baseId_671_);
v___f_781_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__0___boxed), 18, 9);
lean_closure_set(v___f_781_, 0, v_baseId_671_);
lean_closure_set(v___f_781_, 1, v___x_778_);
lean_closure_set(v___f_781_, 2, v___x_773_);
lean_closure_set(v___f_781_, 3, v___x_774_);
lean_closure_set(v___f_781_, 4, v___x_775_);
lean_closure_set(v___f_781_, 5, v___x_747_);
lean_closure_set(v___f_781_, 6, v_args_685_);
lean_closure_set(v___f_781_, 7, v___x_779_);
lean_closure_set(v___f_781_, 8, v___x_780_);
v___x_782_ = lean_box(v_inBinder_673_);
lean_inc_ref(v_x_674_);
lean_inc(v_a_679_);
lean_inc_ref(v_a_678_);
lean_inc(v_a_677_);
lean_inc_ref(v_a_676_);
lean_inc_ref(v_a_675_);
v___f_783_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___boxed), 11, 8);
lean_closure_set(v___f_783_, 0, v___x_782_);
lean_closure_set(v___f_783_, 1, v___f_781_);
lean_closure_set(v___f_783_, 2, v_a_675_);
lean_closure_set(v___f_783_, 3, v_a_676_);
lean_closure_set(v___f_783_, 4, v_a_677_);
lean_closure_set(v___f_783_, 5, v_a_678_);
lean_closure_set(v___f_783_, 6, v_a_679_);
lean_closure_set(v___f_783_, 7, v_x_674_);
if (v_inQuot_672_ == 0)
{
lean_object* v___x_784_; 
lean_dec_ref(v_args_685_);
lean_dec(v_kind_684_);
lean_dec_ref_known(v_x_674_, 3);
lean_dec(v_info_683_);
lean_dec_ref(v_a_675_);
lean_dec(v_baseId_671_);
v___x_784_ = l_Lean_Core_withFreshMacroScope___redArg(v___f_783_, v_a_680_, v_a_681_);
return v___x_784_;
}
else
{
if (v___y_772_ == 0)
{
lean_dec_ref(v___f_783_);
v___y_768_ = v___y_772_;
goto v___jp_767_;
}
else
{
lean_object* v___x_785_; 
lean_dec_ref(v_args_685_);
lean_dec(v_kind_684_);
lean_dec_ref_known(v_x_674_, 3);
lean_dec(v_info_683_);
lean_dec_ref(v_a_675_);
lean_dec(v_baseId_671_);
v___x_785_ = l_Lean_Core_withFreshMacroScope___redArg(v___f_783_, v_a_680_, v_a_681_);
return v___x_785_;
}
}
}
}
}
else
{
lean_object* v___x_793_; lean_object* v___x_794_; 
lean_dec(v_baseId_671_);
v___x_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_793_, 0, v_x_674_);
lean_ctor_set(v___x_793_, 1, v_a_675_);
v___x_794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_794_, 0, v___x_793_);
return v___x_794_;
}
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; size_t v_sz_797_; size_t v___x_798_; lean_object* v___x_799_; 
lean_inc(v_kind_684_);
lean_inc(v_info_683_);
v___x_795_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__3);
v___x_796_ = l_Lean_Syntax_getArgs(v_x_674_);
v_sz_797_ = lean_array_size(v___x_796_);
v___x_798_ = ((size_t)0ULL);
v___x_799_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(v_baseId_671_, v_inQuot_672_, v_inBinder_673_, v_sz_797_, v___x_798_, v___x_796_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
if (lean_ptr_tag(v___x_799_) == 0)
{
lean_object* v_a_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_852_; 
v_a_800_ = lean_ctor_get(v___x_799_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_852_ == 0)
{
v___x_802_ = v___x_799_;
v_isShared_803_ = v_isSharedCheck_852_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_a_800_);
lean_dec(v___x_799_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_852_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v_fst_804_; lean_object* v_snd_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_851_; 
v_fst_804_ = lean_ctor_get(v_a_800_, 0);
v_snd_805_ = lean_ctor_get(v_a_800_, 1);
v_isSharedCheck_851_ = !lean_is_exclusive(v_a_800_);
if (v_isSharedCheck_851_ == 0)
{
v___x_807_ = v_a_800_;
v_isShared_808_ = v_isSharedCheck_851_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_snd_805_);
lean_inc(v_fst_804_);
lean_dec(v_a_800_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_851_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v_snd_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_849_; 
v___x_809_ = lean_unsigned_to_nat(0u);
v___x_810_ = lean_array_get(v___x_795_, v_fst_804_, v___x_809_);
v_snd_811_ = lean_ctor_get(v___x_810_, 1);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_849_ == 0)
{
lean_object* v_unused_850_; 
v_unused_850_ = lean_ctor_get(v___x_810_, 0);
lean_dec(v_unused_850_);
v___x_813_ = v___x_810_;
v_isShared_814_ = v_isSharedCheck_849_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_snd_811_);
lean_dec(v___x_810_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_849_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___y_816_; lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_827_ = lean_array_get_size(v_fst_804_);
v___x_828_ = lean_nat_dec_lt(v___x_809_, v___x_827_);
if (v___x_828_ == 0)
{
lean_del_object(v___x_807_);
lean_dec_ref_known(v_x_674_, 3);
v___y_816_ = v_snd_805_;
goto v___jp_815_;
}
else
{
if (v___x_828_ == 0)
{
lean_del_object(v___x_807_);
lean_dec_ref_known(v_x_674_, 3);
v___y_816_ = v_snd_805_;
goto v___jp_815_;
}
else
{
size_t v___x_829_; uint8_t v___x_830_; 
v___x_829_ = lean_usize_of_nat(v___x_827_);
v___x_830_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__7(v_snd_811_, v___x_749_, v_fst_804_, v___x_798_, v___x_829_);
if (v___x_830_ == 0)
{
lean_del_object(v___x_807_);
lean_dec_ref_known(v_x_674_, 3);
v___y_816_ = v_snd_805_;
goto v___jp_815_;
}
else
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_834_; 
v___x_831_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___lam__1___closed__1);
lean_inc_ref(v_x_674_);
v___x_832_ = l_Lean_MessageData_ofSyntax(v_x_674_);
if (v_isShared_808_ == 0)
{
lean_ctor_set_tag(v___x_807_, 7);
lean_ctor_set(v___x_807_, 1, v___x_832_);
lean_ctor_set(v___x_807_, 0, v___x_831_);
v___x_834_ = v___x_807_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_831_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v___x_832_);
v___x_834_ = v_reuseFailAlloc_848_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_835_ = lean_obj_once(&l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5, &l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5_once, _init_l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___closed__5);
v___x_836_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_834_);
lean_ctor_set(v___x_836_, 1, v___x_835_);
v___x_837_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_x_674_, v___x_836_, v_snd_805_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
lean_dec(v_snd_805_);
lean_dec_ref_known(v_x_674_, 3);
if (lean_ptr_tag(v___x_837_) == 0)
{
lean_object* v_a_838_; lean_object* v_snd_839_; 
v_a_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_a_838_);
lean_dec_ref_known(v___x_837_, 1);
v_snd_839_ = lean_ctor_get(v_a_838_, 1);
lean_inc(v_snd_839_);
lean_dec(v_a_838_);
v___y_816_ = v_snd_839_;
goto v___jp_815_;
}
else
{
lean_object* v_a_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_847_; 
lean_del_object(v___x_813_);
lean_dec(v_snd_811_);
lean_dec(v_fst_804_);
lean_del_object(v___x_802_);
lean_dec(v_kind_684_);
lean_dec(v_info_683_);
v_a_840_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_847_ == 0)
{
v___x_842_ = v___x_837_;
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_a_840_);
lean_dec(v___x_837_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_845_; 
if (v_isShared_843_ == 0)
{
v___x_845_ = v___x_842_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_a_840_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
}
}
}
}
v___jp_815_:
{
lean_object* v___x_817_; size_t v_sz_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_822_; 
v___x_817_ = l_Array_append___redArg(v___y_816_, v_snd_811_);
lean_dec(v_snd_811_);
v_sz_818_ = lean_array_size(v_fst_804_);
v___x_819_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__5(v_sz_818_, v___x_798_, v_fst_804_);
v___x_820_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_820_, 0, v_info_683_);
lean_ctor_set(v___x_820_, 1, v_kind_684_);
lean_ctor_set(v___x_820_, 2, v___x_819_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 1, v___x_817_);
lean_ctor_set(v___x_813_, 0, v___x_820_);
v___x_822_ = v___x_813_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_820_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v___x_817_);
v___x_822_ = v_reuseFailAlloc_826_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_object* v___x_824_; 
if (v_isShared_803_ == 0)
{
lean_ctor_set(v___x_802_, 0, v___x_822_);
v___x_824_ = v___x_802_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_860_; 
lean_dec(v_kind_684_);
lean_dec_ref_known(v_x_674_, 3);
lean_dec(v_info_683_);
v_a_853_ = lean_ctor_get(v___x_799_, 0);
v_isSharedCheck_860_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_860_ == 0)
{
v___x_855_ = v___x_799_;
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_799_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v___x_858_; 
if (v_isShared_856_ == 0)
{
v___x_858_ = v___x_855_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v_a_853_);
v___x_858_ = v_reuseFailAlloc_859_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
return v___x_858_;
}
}
}
}
v___jp_686_:
{
size_t v_sz_689_; size_t v___x_690_; lean_object* v___x_691_; 
v_sz_689_ = lean_array_size(v_args_685_);
v___x_690_ = ((size_t)0ULL);
v___x_691_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(v_baseId_671_, v___y_688_, v___y_687_, v_sz_689_, v___x_690_, v_args_685_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
if (lean_ptr_tag(v___x_691_) == 0)
{
lean_object* v_a_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_709_; 
v_a_692_ = lean_ctor_get(v___x_691_, 0);
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_709_ == 0)
{
v___x_694_ = v___x_691_;
v_isShared_695_ = v_isSharedCheck_709_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_a_692_);
lean_dec(v___x_691_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_709_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v_fst_696_; lean_object* v_snd_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_708_; 
v_fst_696_ = lean_ctor_get(v_a_692_, 0);
v_snd_697_ = lean_ctor_get(v_a_692_, 1);
v_isSharedCheck_708_ = !lean_is_exclusive(v_a_692_);
if (v_isSharedCheck_708_ == 0)
{
v___x_699_ = v_a_692_;
v_isShared_700_ = v_isSharedCheck_708_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_snd_697_);
lean_inc(v_fst_696_);
lean_dec(v_a_692_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_708_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_701_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_701_, 0, v_info_683_);
lean_ctor_set(v___x_701_, 1, v_kind_684_);
lean_ctor_set(v___x_701_, 2, v_fst_696_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 0, v___x_701_);
v___x_703_ = v___x_699_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_snd_697_);
v___x_703_ = v_reuseFailAlloc_707_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_705_; 
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 0, v___x_703_);
v___x_705_ = v___x_694_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_703_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
}
}
else
{
lean_object* v_a_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_717_; 
lean_dec(v_kind_684_);
lean_dec(v_info_683_);
v_a_710_ = lean_ctor_get(v___x_691_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_717_ == 0)
{
v___x_712_ = v___x_691_;
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_a_710_);
lean_dec(v___x_691_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_715_; 
if (v_isShared_713_ == 0)
{
v___x_715_ = v___x_712_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_a_710_);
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
v___jp_718_:
{
uint8_t v___x_720_; 
v___x_720_ = l_Lean_Syntax_isQuot(v_x_674_);
lean_dec_ref_known(v_x_674_, 3);
v___y_687_ = v___y_719_;
v___y_688_ = v___x_720_;
goto v___jp_686_;
}
v___jp_721_:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = lean_unsigned_to_nat(1u);
v___x_724_ = lean_array_fget_borrowed(v_args_685_, v___x_723_);
lean_inc(v___x_724_);
v___x_725_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_671_, v___y_722_, v_inBinder_673_, v___x_724_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
if (lean_ptr_tag(v___x_725_) == 0)
{
lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_744_; 
v_a_726_ = lean_ctor_get(v___x_725_, 0);
v_isSharedCheck_744_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_744_ == 0)
{
v___x_728_ = v___x_725_;
v_isShared_729_ = v_isSharedCheck_744_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_dec(v___x_725_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_744_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v_fst_730_; lean_object* v_snd_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_743_; 
v_fst_730_ = lean_ctor_get(v_a_726_, 0);
v_snd_731_ = lean_ctor_get(v_a_726_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v_a_726_);
if (v_isSharedCheck_743_ == 0)
{
v___x_733_ = v_a_726_;
v_isShared_734_ = v_isSharedCheck_743_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_snd_731_);
lean_inc(v_fst_730_);
lean_dec(v_a_726_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_743_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
v___x_735_ = lean_array_set(v_args_685_, v___x_723_, v_fst_730_);
v___x_736_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_736_, 0, v_info_683_);
lean_ctor_set(v___x_736_, 1, v_kind_684_);
lean_ctor_set(v___x_736_, 2, v___x_735_);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 0, v___x_736_);
v___x_738_ = v___x_733_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_snd_731_);
v___x_738_ = v_reuseFailAlloc_742_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
lean_object* v___x_740_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_738_);
v___x_740_ = v___x_728_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_738_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
}
}
}
else
{
lean_dec_ref(v_args_685_);
lean_dec(v_kind_684_);
lean_dec(v_info_683_);
return v___x_725_;
}
}
v___jp_745_:
{
uint8_t v___x_746_; 
v___x_746_ = l_Lean_Syntax_isQuot(v_x_674_);
lean_dec_ref_known(v_x_674_, 3);
v___y_722_ = v___x_746_;
goto v___jp_721_;
}
}
else
{
lean_object* v___x_861_; lean_object* v___x_862_; 
lean_dec(v_baseId_671_);
v___x_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_861_, 0, v_x_674_);
lean_ctor_set(v___x_861_, 1, v_a_675_);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(lean_object* v_baseId_863_, uint8_t v___y_864_, uint8_t v___y_865_, size_t v_sz_866_, size_t v_i_867_, lean_object* v_bs_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
uint8_t v___x_877_; 
v___x_877_ = lean_usize_dec_lt(v_i_867_, v_sz_866_);
if (v___x_877_ == 0)
{
lean_object* v___x_878_; lean_object* v___x_879_; 
lean_dec(v_baseId_863_);
v___x_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_878_, 0, v_bs_868_);
lean_ctor_set(v___x_878_, 1, v___y_869_);
v___x_879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
return v___x_879_;
}
else
{
lean_object* v_v_880_; lean_object* v___x_881_; lean_object* v_bs_x27_882_; lean_object* v___x_883_; 
v_v_880_ = lean_array_uget(v_bs_868_, v_i_867_);
v___x_881_ = lean_unsigned_to_nat(0u);
v_bs_x27_882_ = lean_array_uset(v_bs_868_, v_i_867_, v___x_881_);
lean_inc(v_baseId_863_);
v___x_883_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_863_, v___y_864_, v___y_865_, v_v_880_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; lean_object* v_fst_885_; lean_object* v_snd_886_; size_t v___x_887_; size_t v___x_888_; lean_object* v___x_889_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_883_, 1);
v_fst_885_ = lean_ctor_get(v_a_884_, 0);
lean_inc(v_fst_885_);
v_snd_886_ = lean_ctor_get(v_a_884_, 1);
lean_inc(v_snd_886_);
lean_dec(v_a_884_);
v___x_887_ = ((size_t)1ULL);
v___x_888_ = lean_usize_add(v_i_867_, v___x_887_);
v___x_889_ = lean_array_uset(v_bs_x27_882_, v_i_867_, v_fst_885_);
v_i_867_ = v___x_888_;
v_bs_868_ = v___x_889_;
v___y_869_ = v_snd_886_;
goto _start;
}
else
{
lean_object* v_a_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_898_; 
lean_dec_ref(v_bs_x27_882_);
lean_dec(v_baseId_863_);
v_a_891_ = lean_ctor_get(v___x_883_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_898_ == 0)
{
v___x_893_ = v___x_883_;
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_a_891_);
lean_dec(v___x_883_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_896_; 
if (v_isShared_894_ == 0)
{
v___x_896_ = v___x_893_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_a_891_);
v___x_896_ = v_reuseFailAlloc_897_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
return v___x_896_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0___boxed(lean_object* v_baseId_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v_sz_902_, lean_object* v_i_903_, lean_object* v_bs_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
uint8_t v___y_16843__boxed_913_; uint8_t v___y_16844__boxed_914_; size_t v_sz_boxed_915_; size_t v_i_boxed_916_; lean_object* v_res_917_; 
v___y_16843__boxed_913_ = lean_unbox(v___y_900_);
v___y_16844__boxed_914_ = lean_unbox(v___y_901_);
v_sz_boxed_915_ = lean_unbox_usize(v_sz_902_);
lean_dec(v_sz_902_);
v_i_boxed_916_ = lean_unbox_usize(v_i_903_);
lean_dec(v_i_903_);
v_res_917_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__0(v_baseId_899_, v___y_16843__boxed_913_, v___y_16844__boxed_914_, v_sz_boxed_915_, v_i_boxed_916_, v_bs_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___boxed(lean_object* v_baseId_918_, lean_object* v_inQuot_919_, lean_object* v_inBinder_920_, lean_object* v_sz_921_, lean_object* v_i_922_, lean_object* v_bs_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
uint8_t v_inQuot_boxed_932_; uint8_t v_inBinder_boxed_933_; size_t v_sz_boxed_934_; size_t v_i_boxed_935_; lean_object* v_res_936_; 
v_inQuot_boxed_932_ = lean_unbox(v_inQuot_919_);
v_inBinder_boxed_933_ = lean_unbox(v_inBinder_920_);
v_sz_boxed_934_ = lean_unbox_usize(v_sz_921_);
lean_dec(v_sz_921_);
v_i_boxed_935_ = lean_unbox_usize(v_i_922_);
lean_dec(v_i_922_);
v_res_936_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4(v_baseId_918_, v_inQuot_boxed_932_, v_inBinder_boxed_933_, v_sz_boxed_934_, v_i_boxed_935_, v_bs_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux___boxed(lean_object* v_baseId_937_, lean_object* v_inQuot_938_, lean_object* v_inBinder_939_, lean_object* v_x_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_){
_start:
{
uint8_t v_inQuot_boxed_949_; uint8_t v_inBinder_boxed_950_; lean_object* v_res_951_; 
v_inQuot_boxed_949_ = lean_unbox(v_inQuot_938_);
v_inBinder_boxed_950_ = lean_unbox(v_inBinder_939_);
v_res_951_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_baseId_937_, v_inQuot_boxed_949_, v_inBinder_boxed_950_, v_x_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
lean_dec(v_a_945_);
lean_dec_ref(v_a_944_);
lean_dec(v_a_943_);
lean_dec_ref(v_a_942_);
return v_res_951_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(lean_object* v_00_u03b2_952_, lean_object* v_x_953_, lean_object* v_x_954_){
_start:
{
uint8_t v___x_955_; 
v___x_955_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___redArg(v_x_953_, v_x_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2___boxed(lean_object* v_00_u03b2_956_, lean_object* v_x_957_, lean_object* v_x_958_){
_start:
{
uint8_t v_res_959_; lean_object* v_r_960_; 
v_res_959_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2(v_00_u03b2_956_, v_x_957_, v_x_958_);
lean_dec(v_x_958_);
lean_dec_ref(v_x_957_);
v_r_960_ = lean_box(v_res_959_);
return v_r_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(lean_object* v_00_u03b1_961_, lean_object* v_ref_962_, lean_object* v_msg_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___redArg(v_ref_962_, v_msg_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3___boxed(lean_object* v_00_u03b1_973_, lean_object* v_ref_974_, lean_object* v_msg_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3(v_00_u03b1_973_, v_ref_974_, v_msg_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec_ref(v___y_976_);
lean_dec(v_ref_974_);
return v_res_984_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(lean_object* v_xs_985_, lean_object* v_ys_986_, lean_object* v_hsz_987_, lean_object* v_x_988_, lean_object* v_x_989_){
_start:
{
uint8_t v___x_990_; 
v___x_990_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___redArg(v_xs_985_, v_ys_986_, v_x_988_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6___boxed(lean_object* v_xs_991_, lean_object* v_ys_992_, lean_object* v_hsz_993_, lean_object* v_x_994_, lean_object* v_x_995_){
_start:
{
uint8_t v_res_996_; lean_object* v_r_997_; 
v_res_996_ = l_Array_isEqvAux___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__6(v_xs_991_, v_ys_992_, v_hsz_993_, v_x_994_, v_x_995_);
lean_dec_ref(v_ys_992_);
lean_dec_ref(v_xs_991_);
v_r_997_ = lean_box(v_res_996_);
return v_r_997_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(lean_object* v_00_u03b2_998_, lean_object* v_x_999_, size_t v_x_1000_, lean_object* v_x_1001_){
_start:
{
uint8_t v___x_1002_; 
v___x_1002_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___redArg(v_x_999_, v_x_1000_, v_x_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2___boxed(lean_object* v_00_u03b2_1003_, lean_object* v_x_1004_, lean_object* v_x_1005_, lean_object* v_x_1006_){
_start:
{
size_t v_x_17612__boxed_1007_; uint8_t v_res_1008_; lean_object* v_r_1009_; 
v_x_17612__boxed_1007_ = lean_unbox_usize(v_x_1005_);
lean_dec(v_x_1005_);
v_res_1008_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2(v_00_u03b2_1003_, v_x_1004_, v_x_17612__boxed_1007_, v_x_1006_);
lean_dec(v_x_1006_);
lean_dec_ref(v_x_1004_);
v_r_1009_ = lean_box(v_res_1008_);
return v_r_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(lean_object* v_00_u03b1_1010_, lean_object* v_msg_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v___x_1020_; 
v___x_1020_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___redArg(v_msg_1011_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1021_, lean_object* v_msg_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__3_spec__4(v_00_u03b1_1021_, v_msg_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec_ref(v___y_1023_);
return v_res_1031_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(lean_object* v_00_u03b2_1032_, lean_object* v_keys_1033_, lean_object* v_vals_1034_, lean_object* v_heq_1035_, lean_object* v_k_1036_, uint8_t v_miss_1037_, size_t v_i_1038_){
_start:
{
uint8_t v___x_1039_; 
v___x_1039_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___redArg(v_keys_1033_, v_k_1036_, v_miss_1037_, v_i_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1040_, lean_object* v_keys_1041_, lean_object* v_vals_1042_, lean_object* v_heq_1043_, lean_object* v_k_1044_, lean_object* v_miss_1045_, lean_object* v_i_1046_){
_start:
{
uint8_t v_miss_boxed_1047_; size_t v_i_boxed_1048_; uint8_t v_res_1049_; lean_object* v_r_1050_; 
v_miss_boxed_1047_ = lean_unbox(v_miss_1045_);
v_i_boxed_1048_ = lean_unbox_usize(v_i_1046_);
lean_dec(v_i_1046_);
v_res_1049_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__2_spec__2_spec__3(v_00_u03b2_1040_, v_keys_1041_, v_vals_1042_, v_heq_1043_, v_k_1044_, v_miss_boxed_1047_, v_i_boxed_1048_);
lean_dec(v_k_1044_);
lean_dec_ref(v_vals_1042_);
lean_dec_ref(v_keys_1041_);
v_r_1050_ = lean_box(v_res_1049_);
return v_r_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(lean_object* v___x_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v_toCold_1055_; lean_object* v_quotContext_1056_; lean_object* v_currMacroScope_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v_toCold_1055_ = lean_ctor_get(v___y_1052_, 0);
lean_inc_ref(v_toCold_1055_);
lean_dec_ref(v___y_1052_);
v_quotContext_1056_ = lean_ctor_get(v_toCold_1055_, 8);
lean_inc(v_quotContext_1056_);
v_currMacroScope_1057_ = lean_ctor_get(v_toCold_1055_, 9);
lean_inc(v_currMacroScope_1057_);
lean_dec_ref(v_toCold_1055_);
v___x_1058_ = l_Lean_addMacroScope(v_quotContext_1056_, v___x_1051_, v_currMacroScope_1057_);
v___x_1059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___lam__0___boxed(lean_object* v___x_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Lean_Elab_Do_expandNestedActions___redArg___lam__0(v___x_1060_, v___y_1061_, v___y_1062_);
lean_dec(v___y_1062_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg(lean_object* v_stx_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
uint8_t v___x_1078_; 
v___x_1078_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_hasNestedActionsToLift(v_stx_1070_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1079_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
v___x_1080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1079_);
lean_ctor_set(v___x_1080_, 1, v_stx_1070_);
v___x_1081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
return v___x_1081_;
}
else
{
uint8_t v___x_1082_; lean_object* v___f_1083_; lean_object* v___x_1084_; 
v___x_1082_ = 0;
v___f_1083_ = ((lean_object*)(l_Lean_Elab_Do_expandNestedActions___redArg___closed__2));
v___x_1084_ = l_Lean_Core_withFreshMacroScope___redArg(v___f_1083_, v_a_1075_, v_a_1076_);
if (lean_ptr_tag(v___x_1084_) == 0)
{
lean_object* v_a_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_a_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1084_, 1);
v___x_1086_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux_spec__4___closed__0));
v___x_1087_ = l___private_Lean_Elab_Do_NestedActions_0__Lean_Elab_Do_expandNestedActionsAux(v_a_1085_, v___x_1082_, v___x_1082_, v_stx_1070_, v___x_1086_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1104_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1090_ = v___x_1087_;
v_isShared_1091_ = v_isSharedCheck_1104_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_a_1088_);
lean_dec(v___x_1087_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1104_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v_fst_1092_; lean_object* v_snd_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1103_; 
v_fst_1092_ = lean_ctor_get(v_a_1088_, 0);
v_snd_1093_ = lean_ctor_get(v_a_1088_, 1);
v_isSharedCheck_1103_ = !lean_is_exclusive(v_a_1088_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1095_ = v_a_1088_;
v_isShared_1096_ = v_isSharedCheck_1103_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_snd_1093_);
lean_inc(v_fst_1092_);
lean_dec(v_a_1088_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1103_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
lean_object* v___x_1098_; 
if (v_isShared_1096_ == 0)
{
lean_ctor_set(v___x_1095_, 1, v_fst_1092_);
lean_ctor_set(v___x_1095_, 0, v_snd_1093_);
v___x_1098_ = v___x_1095_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v_snd_1093_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_fst_1092_);
v___x_1098_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_object* v___x_1100_; 
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 0, v___x_1098_);
v___x_1100_ = v___x_1090_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v___x_1098_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
return v___x_1100_;
}
}
}
}
}
else
{
lean_object* v_a_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1112_; 
v_a_1105_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1107_ = v___x_1087_;
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_a_1105_);
lean_dec(v___x_1087_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1110_; 
if (v_isShared_1108_ == 0)
{
v___x_1110_ = v___x_1107_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v_a_1105_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
else
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
lean_dec(v_stx_1070_);
v_a_1113_ = lean_ctor_get(v___x_1084_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1084_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1084_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1084_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___redArg___boxed(lean_object* v_stx_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_);
lean_dec(v_a_1127_);
lean_dec_ref(v_a_1126_);
lean_dec(v_a_1125_);
lean_dec_ref(v_a_1124_);
lean_dec(v_a_1123_);
lean_dec_ref(v_a_1122_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions(lean_object* v_kind_1130_, lean_object* v_stx_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandNestedActions___boxed(lean_object* v_kind_1140_, lean_object* v_stx_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_Lean_Elab_Do_expandNestedActions(v_kind_1140_, v_stx_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
lean_dec(v_a_1147_);
lean_dec_ref(v_a_1146_);
lean_dec(v_a_1145_);
lean_dec_ref(v_a_1144_);
lean_dec(v_a_1143_);
lean_dec_ref(v_a_1142_);
lean_dec(v_kind_1140_);
return v_res_1149_;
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
