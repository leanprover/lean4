// Lean compiler output
// Module: Std.Http.Data.Headers.Name
// Imports: public import Init.Data.ToString public import Init.Data.LawfulHashable public import Std.Http.Internal public import Std.Http.Data.Headers.Bytes import Init.Data.String.Search import Init.Data.String.Iter import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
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
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
size_t lean_usize_add(size_t, size_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_Pattern_Char_instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq___redArg___lam__0___boxed(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
uint8_t l_Std_Http_Internal_isTokenImpl(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_splitToSubslice___redArg(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_uint8_add(uint8_t, uint8_t);
lean_object* lean_byte_array_set(lean_object*, lean_object*, uint8_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint8_t lean_bool_to_uint8(uint8_t);
uint8_t lean_uint8_shift_left(uint8_t, uint8_t);
lean_object* l_String_decEq___boxed(lean_object*, lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_byte_array_data(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_String_hash___boxed(lean_object*);
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1_value;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2_value;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__3 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__3_value;
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value_aux_0),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value_aux_1),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value_aux_2),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4_value;
static const lean_array_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5_value;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__6 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__6_value;
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value_aux_0),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value_aux_1),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value_aux_2),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7_value;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__8 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__8_value;
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__9 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__9_value;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__10 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__10_value;
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value_aux_0),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value_aux_1),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value_aux_2),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(53, 158, 1, 232, 101, 200, 191, 197)}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11_value;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__12;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__13;
static const lean_string_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__14 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__14_value;
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value_aux_0),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value_aux_1),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value_aux_2),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15_value;
static const lean_ctor_object l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__9_value),((lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5_value)}};
static const lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__16 = (const lean_object*)&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__16_value;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__17;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__18;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__19;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__20;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__21;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__22;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__23;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__24;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__25;
static lean_once_cell_t l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26;
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_isValidHeaderValue___autoParam;
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_isLowerCase___autoParam;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Http_Header_instReprName_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__4 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__3_value),((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__6 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Http_Header_instReprName_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__7;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__8_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__9 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__9_value;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "isValidHeaderValue"};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__10 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__10_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__10_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__11 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__11_value;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__12 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__12_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__12_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__13 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__13_value;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "isLowerCase"};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__14 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__14_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__14_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__15 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__15_value;
static const lean_string_object l_Std_Http_Header_instReprName_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__16 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__16_value;
static lean_once_cell_t l_Std_Http_Header_instReprName_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__17;
static lean_once_cell_t l_Std_Http_Header_instReprName_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__18;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__19 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__19_value;
static const lean_ctor_object l_Std_Http_Header_instReprName_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__16_value)}};
static const lean_object* l_Std_Http_Header_instReprName_repr___redArg___closed__20 = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__20_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprName_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprName_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprName_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instReprName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instReprName_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instReprName___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprName___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instReprName = (const lean_object*)&l_Std_Http_Header_instReprName___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Header_instDecidableEqName_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instDecidableEqName_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Header_instDecidableEqName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instDecidableEqName___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_Name_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Name_instBEq___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_instBEq = (const lean_object*)&l_Std_Http_Header_Name_instBEq___closed__0_value;
static const lean_closure_object l_Std_Http_Header_Name_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Name_instHashable___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_instHashable = (const lean_object*)&l_Std_Http_Header_Name_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_instInhabited = (const lean_object*)&l_Std_Http_Header_instReprName_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_Header_Name_ofString_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Header_Name_ofString_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Header_Name_ofString_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Name_0__Std_Http_Header_Name_ofAsciiBytes_x3f_lower(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Name_0__Std_Http_Header_Name_ofAsciiBytes_x3f_lower___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Name_ofAsciiBytes_x3f_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Name_ofAsciiBytes_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_ofAsciiBytes_x3f(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_Header_Name_ofString_x21_spec__0(lean_object*);
static const lean_string_object l_Std_Http_Header_Name_ofString_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Std.Http.Data.Headers.Name"};
static const lean_object* l_Std_Http_Header_Name_ofString_x21___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_ofString_x21___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_ofString_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Std.Http.Header.Name.ofString!"};
static const lean_object* l_Std_Http_Header_Name_ofString_x21___closed__1 = (const lean_object*)&l_Std_Http_Header_Name_ofString_x21___closed__1_value;
static const lean_string_object l_Std_Http_Header_Name_ofString_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "invalid header name: "};
static const lean_object* l_Std_Http_Header_Name_ofString_x21___closed__2 = (const lean_object*)&l_Std_Http_Header_Name_ofString_x21___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_ofString_x21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_toCanonical___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_toCanonical___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_Name_toCanonical___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Slice_Pattern_Char_instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Name_toCanonical___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_toCanonical___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_toCanonical___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Std_Http_Header_Name_toCanonical___closed__1 = (const lean_object*)&l_Std_Http_Header_Name_toCanonical___closed__1_value;
static const lean_string_object l_Std_Http_Header_Name_toCanonical___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_Header_Name_toCanonical___closed__2 = (const lean_object*)&l_Std_Http_Header_Name_toCanonical___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_toCanonical(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Header_Name_is(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_is___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instToString___lam__1(lean_object*);
static const lean_closure_object l_Std_Http_Header_Name_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Name_instToString___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Name_instToString___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_instToString = (const lean_object*)&l_Std_Http_Header_Name_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11_go(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_Name_instEncodeV11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Name_instEncodeV11___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Name_instEncodeV11___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_instEncodeV11___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_instEncodeV11 = (const lean_object*)&l_Std_Http_Header_Name_instEncodeV11___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_contentType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "content-type"};
static const lean_object* l_Std_Http_Header_Name_contentType___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_contentType___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_contentType = (const lean_object*)&l_Std_Http_Header_Name_contentType___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_contentLength___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "content-length"};
static const lean_object* l_Std_Http_Header_Name_contentLength___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_contentLength___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_contentLength = (const lean_object*)&l_Std_Http_Header_Name_contentLength___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_host___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "host"};
static const lean_object* l_Std_Http_Header_Name_host___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_host___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_host = (const lean_object*)&l_Std_Http_Header_Name_host___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_authorization___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "authorization"};
static const lean_object* l_Std_Http_Header_Name_authorization___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_authorization___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_authorization = (const lean_object*)&l_Std_Http_Header_Name_authorization___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_userAgent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "user-agent"};
static const lean_object* l_Std_Http_Header_Name_userAgent___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_userAgent___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_userAgent = (const lean_object*)&l_Std_Http_Header_Name_userAgent___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_accept___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "accept"};
static const lean_object* l_Std_Http_Header_Name_accept___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_accept___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_accept = (const lean_object*)&l_Std_Http_Header_Name_accept___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_connection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "connection"};
static const lean_object* l_Std_Http_Header_Name_connection___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_connection___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_connection = (const lean_object*)&l_Std_Http_Header_Name_connection___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_transferEncoding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "transfer-encoding"};
static const lean_object* l_Std_Http_Header_Name_transferEncoding___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_transferEncoding___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_transferEncoding = (const lean_object*)&l_Std_Http_Header_Name_transferEncoding___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_server___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "server"};
static const lean_object* l_Std_Http_Header_Name_server___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_server___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_server = (const lean_object*)&l_Std_Http_Header_Name_server___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_date___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "date"};
static const lean_object* l_Std_Http_Header_Name_date___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_date___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_date = (const lean_object*)&l_Std_Http_Header_Name_date___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_expect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "expect"};
static const lean_object* l_Std_Http_Header_Name_expect___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_expect___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_expect = (const lean_object*)&l_Std_Http_Header_Name_expect___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_cookie___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cookie"};
static const lean_object* l_Std_Http_Header_Name_cookie___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_cookie___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_cookie = (const lean_object*)&l_Std_Http_Header_Name_cookie___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_setCookie___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "set-cookie"};
static const lean_object* l_Std_Http_Header_Name_setCookie___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_setCookie___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_setCookie = (const lean_object*)&l_Std_Http_Header_Name_setCookie___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_location___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Std_Http_Header_Name_location___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_location___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_location = (const lean_object*)&l_Std_Http_Header_Name_location___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_proxyAuthorization___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "proxy-authorization"};
static const lean_object* l_Std_Http_Header_Name_proxyAuthorization___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_proxyAuthorization___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_proxyAuthorization = (const lean_object*)&l_Std_Http_Header_Name_proxyAuthorization___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_wwwAuthenticate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "www-authenticate"};
static const lean_object* l_Std_Http_Header_Name_wwwAuthenticate___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_wwwAuthenticate___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_wwwAuthenticate = (const lean_object*)&l_Std_Http_Header_Name_wwwAuthenticate___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_proxyAuthenticate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "proxy-authenticate"};
static const lean_object* l_Std_Http_Header_Name_proxyAuthenticate___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_proxyAuthenticate___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_proxyAuthenticate = (const lean_object*)&l_Std_Http_Header_Name_proxyAuthenticate___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_contentEncoding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "content-encoding"};
static const lean_object* l_Std_Http_Header_Name_contentEncoding___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_contentEncoding___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_contentEncoding = (const lean_object*)&l_Std_Http_Header_Name_contentEncoding___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_contentLanguage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "content-language"};
static const lean_object* l_Std_Http_Header_Name_contentLanguage___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_contentLanguage___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_contentLanguage = (const lean_object*)&l_Std_Http_Header_Name_contentLanguage___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_contentLocation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "content-location"};
static const lean_object* l_Std_Http_Header_Name_contentLocation___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_contentLocation___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_contentLocation = (const lean_object*)&l_Std_Http_Header_Name_contentLocation___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_lastModified___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "last-modified"};
static const lean_object* l_Std_Http_Header_Name_lastModified___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_lastModified___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_lastModified = (const lean_object*)&l_Std_Http_Header_Name_lastModified___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_digest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "digest"};
static const lean_object* l_Std_Http_Header_Name_digest___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_digest___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_digest = (const lean_object*)&l_Std_Http_Header_Name_digest___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_referer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "referer"};
static const lean_object* l_Std_Http_Header_Name_referer___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_referer___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_referer = (const lean_object*)&l_Std_Http_Header_Name_referer___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_origin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "origin"};
static const lean_object* l_Std_Http_Header_Name_origin___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_origin___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_origin = (const lean_object*)&l_Std_Http_Header_Name_origin___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_keepAlive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "keep-alive"};
static const lean_object* l_Std_Http_Header_Name_keepAlive___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_keepAlive___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_keepAlive = (const lean_object*)&l_Std_Http_Header_Name_keepAlive___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_ifNoneMatch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "if-none-match"};
static const lean_object* l_Std_Http_Header_Name_ifNoneMatch___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_ifNoneMatch___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_ifNoneMatch = (const lean_object*)&l_Std_Http_Header_Name_ifNoneMatch___closed__0_value;
static const lean_string_object l_Std_Http_Header_Name_ifModifiedSince___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "if-modified-since"};
static const lean_object* l_Std_Http_Header_Name_ifModifiedSince___closed__0 = (const lean_object*)&l_Std_Http_Header_Name_ifModifiedSince___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Name_ifModifiedSince = (const lean_object*)&l_Std_Http_Header_Name_ifModifiedSince___closed__0_value;
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__12(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__10));
v___x_28_ = l_Lean_mkAtom(v___x_27_);
return v___x_28_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__13(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_29_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__12, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__12_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__12);
v___x_30_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5));
v___x_31_ = lean_array_push(v___x_30_, v___x_29_);
return v___x_31_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__17(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__16));
v___x_43_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5));
v___x_44_ = lean_array_push(v___x_43_, v___x_42_);
return v___x_44_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__18(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_45_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__17, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__17_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__17);
v___x_46_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__15));
v___x_47_ = lean_box(2);
v___x_48_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
lean_ctor_set(v___x_48_, 1, v___x_46_);
lean_ctor_set(v___x_48_, 2, v___x_45_);
return v___x_48_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__19(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__18, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__18_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__18);
v___x_50_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__13, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__13_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__13);
v___x_51_ = lean_array_push(v___x_50_, v___x_49_);
return v___x_51_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__20(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_52_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__19, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__19_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__19);
v___x_53_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__11));
v___x_54_ = lean_box(2);
v___x_55_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
lean_ctor_set(v___x_55_, 1, v___x_53_);
lean_ctor_set(v___x_55_, 2, v___x_52_);
return v___x_55_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__21(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__20, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__20_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__20);
v___x_57_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5));
v___x_58_ = lean_array_push(v___x_57_, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__22(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_59_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__21, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__21_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__21);
v___x_60_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__9));
v___x_61_ = lean_box(2);
v___x_62_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_62_, 0, v___x_61_);
lean_ctor_set(v___x_62_, 1, v___x_60_);
lean_ctor_set(v___x_62_, 2, v___x_59_);
return v___x_62_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__23(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_63_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__22, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__22_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__22);
v___x_64_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5));
v___x_65_ = lean_array_push(v___x_64_, v___x_63_);
return v___x_65_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__24(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_66_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__23, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__23_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__23);
v___x_67_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__7));
v___x_68_ = lean_box(2);
v___x_69_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_67_);
lean_ctor_set(v___x_69_, 2, v___x_66_);
return v___x_69_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__25(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__24, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__24_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__24);
v___x_71_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__5));
v___x_72_ = lean_array_push(v___x_71_, v___x_70_);
return v___x_72_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_73_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__25, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__25_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__25);
v___x_74_ = ((lean_object*)(l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__4));
v___x_75_ = lean_box(2);
v___x_76_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_74_);
lean_ctor_set(v___x_76_, 2, v___x_73_);
return v___x_76_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam(void){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26);
return v___x_77_;
}
}
static lean_object* _init_l_Std_Http_Header_Name_isLowerCase___autoParam(void){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = lean_obj_once(&l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26, &l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26_once, _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam___closed__26);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Http_Header_instReprName_repr_spec__0(lean_object* v_a_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lean_nat_to_int(v_a_79_);
return v___x_80_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprName_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = lean_unsigned_to_nat(9u);
v___x_95_ = lean_nat_to_int(v___x_94_);
return v___x_95_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprName_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__0));
v___x_110_ = lean_string_length(v___x_109_);
return v___x_110_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprName_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = lean_obj_once(&l_Std_Http_Header_instReprName_repr___redArg___closed__17, &l_Std_Http_Header_instReprName_repr___redArg___closed__17_once, _init_l_Std_Http_Header_instReprName_repr___redArg___closed__17);
v___x_112_ = lean_nat_to_int(v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprName_repr___redArg(lean_object* v_x_117_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_118_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__5));
v___x_119_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__6));
v___x_120_ = lean_obj_once(&l_Std_Http_Header_instReprName_repr___redArg___closed__7, &l_Std_Http_Header_instReprName_repr___redArg___closed__7_once, _init_l_Std_Http_Header_instReprName_repr___redArg___closed__7);
v___x_121_ = l_String_quote(v_x_117_);
v___x_122_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_122_, 0, v___x_121_);
v___x_123_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_120_);
lean_ctor_set(v___x_123_, 1, v___x_122_);
v___x_124_ = 0;
v___x_125_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_125_, 0, v___x_123_);
lean_ctor_set_uint8(v___x_125_, sizeof(void*)*1, v___x_124_);
v___x_126_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_126_, 0, v___x_119_);
lean_ctor_set(v___x_126_, 1, v___x_125_);
v___x_127_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__9));
v___x_128_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_126_);
lean_ctor_set(v___x_128_, 1, v___x_127_);
v___x_129_ = lean_box(1);
v___x_130_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_128_);
lean_ctor_set(v___x_130_, 1, v___x_129_);
v___x_131_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__11));
v___x_132_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_130_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
v___x_133_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
lean_ctor_set(v___x_133_, 1, v___x_118_);
v___x_134_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__13));
v___x_135_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_133_);
lean_ctor_set(v___x_135_, 1, v___x_134_);
v___x_136_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_135_);
lean_ctor_set(v___x_136_, 1, v___x_127_);
v___x_137_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v___x_129_);
v___x_138_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__15));
v___x_139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_137_);
lean_ctor_set(v___x_139_, 1, v___x_138_);
v___x_140_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v___x_118_);
v___x_141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
lean_ctor_set(v___x_141_, 1, v___x_134_);
v___x_142_ = lean_obj_once(&l_Std_Http_Header_instReprName_repr___redArg___closed__18, &l_Std_Http_Header_instReprName_repr___redArg___closed__18_once, _init_l_Std_Http_Header_instReprName_repr___redArg___closed__18);
v___x_143_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__19));
v___x_144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v___x_141_);
v___x_145_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__20));
v___x_146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_144_);
lean_ctor_set(v___x_146_, 1, v___x_145_);
v___x_147_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_142_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_148_, 0, v___x_147_);
lean_ctor_set_uint8(v___x_148_, sizeof(void*)*1, v___x_124_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprName_repr(lean_object* v_x_149_, lean_object* v_prec_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Std_Http_Header_instReprName_repr___redArg(v_x_149_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprName_repr___boxed(lean_object* v_x_152_, lean_object* v_prec_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_Std_Http_Header_instReprName_repr(v_x_152_, v_prec_153_);
lean_dec(v_prec_153_);
return v_res_154_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instDecidableEqName_decEq(lean_object* v_x_157_, lean_object* v_x_158_){
_start:
{
uint8_t v___x_159_; 
v___x_159_ = lean_string_dec_eq(v_x_157_, v_x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instDecidableEqName_decEq___boxed(lean_object* v_x_160_, lean_object* v_x_161_){
_start:
{
uint8_t v_res_162_; lean_object* v_r_163_; 
v_res_162_ = l_Std_Http_Header_instDecidableEqName_decEq(v_x_160_, v_x_161_);
lean_dec_ref(v_x_161_);
lean_dec_ref(v_x_160_);
v_r_163_ = lean_box(v_res_162_);
return v_r_163_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instDecidableEqName(lean_object* v_x_164_, lean_object* v_x_165_){
_start:
{
uint8_t v___x_166_; 
v___x_166_ = lean_string_dec_eq(v_x_164_, v_x_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instDecidableEqName___boxed(lean_object* v_x_167_, lean_object* v_x_168_){
_start:
{
uint8_t v_res_169_; lean_object* v_r_170_; 
v_res_169_ = l_Std_Http_Header_instDecidableEqName(v_x_167_, v_x_168_);
lean_dec_ref(v_x_168_);
lean_dec_ref(v_x_167_);
v_r_170_ = lean_box(v_res_169_);
return v_r_170_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_Header_Name_ofString_x3f_spec__1(lean_object* v_s_176_, lean_object* v_p_177_){
_start:
{
lean_object* v___y_179_; lean_object* v___y_180_; uint32_t v___y_184_; lean_object* v___x_196_; uint8_t v_decide_197_; 
v___x_196_ = lean_string_utf8_byte_size(v_s_176_);
v_decide_197_ = lean_nat_dec_eq(v_p_177_, v___x_196_);
if (v_decide_197_ == 0)
{
uint32_t v___x_198_; uint32_t v___x_199_; uint8_t v___x_200_; 
v___x_198_ = lean_string_utf8_get_fast(v_s_176_, v_p_177_);
v___x_199_ = 65;
v___x_200_ = lean_uint32_dec_le(v___x_199_, v___x_198_);
if (v___x_200_ == 0)
{
v___y_184_ = v___x_198_;
goto v___jp_183_;
}
else
{
uint32_t v___x_201_; uint8_t v___x_202_; 
v___x_201_ = 90;
v___x_202_ = lean_uint32_dec_le(v___x_198_, v___x_201_);
if (v___x_202_ == 0)
{
v___y_184_ = v___x_198_;
goto v___jp_183_;
}
else
{
uint32_t v___x_203_; uint32_t v___x_204_; 
v___x_203_ = 32;
v___x_204_ = lean_uint32_add(v___x_198_, v___x_203_);
v___y_184_ = v___x_204_;
goto v___jp_183_;
}
}
}
else
{
lean_dec(v_p_177_);
return v_s_176_;
}
v___jp_178_:
{
lean_object* v___x_181_; 
v___x_181_ = lean_nat_add(v_p_177_, v___y_180_);
lean_dec(v_p_177_);
v_s_176_ = v___y_179_;
v_p_177_ = v___x_181_;
goto _start;
}
v___jp_183_:
{
lean_object* v___x_185_; uint32_t v___x_186_; uint8_t v___x_187_; 
lean_inc(v_p_177_);
v___x_185_ = lean_string_utf8_set(v_s_176_, v_p_177_, v___y_184_);
v___x_186_ = 127;
v___x_187_ = lean_uint32_dec_le(v___y_184_, v___x_186_);
if (v___x_187_ == 0)
{
uint32_t v___x_188_; uint8_t v___x_189_; 
v___x_188_ = 2047;
v___x_189_ = lean_uint32_dec_le(v___y_184_, v___x_188_);
if (v___x_189_ == 0)
{
uint32_t v___x_190_; uint8_t v___x_191_; 
v___x_190_ = 65535;
v___x_191_ = lean_uint32_dec_le(v___y_184_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; 
v___x_192_ = lean_unsigned_to_nat(4u);
v___y_179_ = v___x_185_;
v___y_180_ = v___x_192_;
goto v___jp_178_;
}
else
{
lean_object* v___x_193_; 
v___x_193_ = lean_unsigned_to_nat(3u);
v___y_179_ = v___x_185_;
v___y_180_ = v___x_193_;
goto v___jp_178_;
}
}
else
{
lean_object* v___x_194_; 
v___x_194_ = lean_unsigned_to_nat(2u);
v___y_179_ = v___x_185_;
v___y_180_ = v___x_194_;
goto v___jp_178_;
}
}
else
{
lean_object* v___x_195_; 
v___x_195_ = lean_unsigned_to_nat(1u);
v___y_179_ = v___x_185_;
v___y_180_ = v___x_195_;
goto v___jp_178_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Header_Name_ofString_x3f_spec__0(lean_object* v_s_205_, lean_object* v_pos_206_){
_start:
{
lean_object* v_str_207_; lean_object* v_startInclusive_208_; lean_object* v_endExclusive_209_; lean_object* v___x_210_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v_decide_219_; 
v_str_207_ = lean_ctor_get(v_s_205_, 0);
v_startInclusive_208_ = lean_ctor_get(v_s_205_, 1);
v_endExclusive_209_ = lean_ctor_get(v_s_205_, 2);
v___x_210_ = lean_nat_add(v_startInclusive_208_, v_pos_206_);
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = lean_nat_sub(v_endExclusive_209_, v___x_210_);
v_decide_219_ = lean_nat_dec_eq(v___x_217_, v___x_218_);
lean_dec(v___x_218_);
if (v_decide_219_ == 0)
{
uint32_t v___x_220_; uint32_t v___x_221_; uint8_t v___x_222_; 
v___x_220_ = lean_string_utf8_get_fast(v_str_207_, v___x_210_);
v___x_221_ = 65;
v___x_222_ = lean_uint32_dec_le(v___x_221_, v___x_220_);
if (v___x_222_ == 0)
{
goto v___jp_211_;
}
else
{
uint32_t v___x_223_; uint8_t v___x_224_; 
v___x_223_ = 90;
v___x_224_ = lean_uint32_dec_le(v___x_220_, v___x_223_);
if (v___x_224_ == 0)
{
goto v___jp_211_;
}
else
{
lean_dec(v___x_210_);
return v_pos_206_;
}
}
}
else
{
lean_dec(v___x_210_);
return v_pos_206_;
}
v___jp_211_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_212_ = lean_string_utf8_next_fast(v_str_207_, v___x_210_);
v___x_213_ = lean_nat_sub(v___x_212_, v___x_210_);
lean_dec(v___x_210_);
v___x_214_ = lean_nat_add(v_pos_206_, v___x_213_);
lean_dec(v___x_213_);
v___x_215_ = lean_nat_dec_lt(v_pos_206_, v___x_214_);
if (v___x_215_ == 0)
{
lean_dec(v___x_214_);
return v_pos_206_;
}
else
{
lean_dec(v_pos_206_);
v_pos_206_ = v___x_214_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Header_Name_ofString_x3f_spec__0___boxed(lean_object* v_s_225_, lean_object* v_pos_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Header_Name_ofString_x3f_spec__0(v_s_225_, v_pos_226_);
lean_dec_ref(v_s_225_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_ofString_x3f(lean_object* v_s_228_){
_start:
{
lean_object* v___y_230_; lean_object* v___y_235_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v_decide_266_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = lean_string_utf8_byte_size(v_s_228_);
v_decide_266_ = lean_nat_dec_eq(v___x_264_, v___x_265_);
if (v_decide_266_ == 0)
{
uint32_t v___x_267_; uint32_t v___x_268_; uint8_t v___x_269_; 
v___x_267_ = lean_string_utf8_get_fast(v_s_228_, v___x_264_);
v___x_268_ = 32;
v___x_269_ = lean_uint32_dec_eq(v___x_267_, v___x_268_);
if (v___x_269_ == 0)
{
uint32_t v___x_270_; uint8_t v___x_271_; 
v___x_270_ = 9;
v___x_271_ = lean_uint32_dec_eq(v___x_267_, v___x_270_);
if (v___x_271_ == 0)
{
uint32_t v___x_272_; uint8_t v___x_273_; 
v___x_272_ = 13;
v___x_273_ = lean_uint32_dec_eq(v___x_267_, v___x_272_);
if (v___x_273_ == 0)
{
uint32_t v___x_274_; uint8_t v___x_275_; 
v___x_274_ = 10;
v___x_275_ = lean_uint32_dec_eq(v___x_267_, v___x_274_);
if (v___x_275_ == 0)
{
goto v___jp_248_;
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_248_;
}
v___jp_229_:
{
uint8_t v___x_231_; 
lean_inc_ref(v___y_230_);
v___x_231_ = l_Std_Http_Internal_isTokenImpl(v___y_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; 
lean_dec_ref(v___y_230_);
v___x_232_ = lean_box(0);
return v___x_232_;
}
else
{
lean_object* v___x_233_; 
v___x_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_233_, 0, v___y_230_);
return v___x_233_;
}
}
v___jp_234_:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v_decide_240_; 
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = lean_string_utf8_byte_size(v___y_235_);
lean_inc_ref(v___y_235_);
v___x_238_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_238_, 0, v___y_235_);
lean_ctor_set(v___x_238_, 1, v___x_236_);
lean_ctor_set(v___x_238_, 2, v___x_237_);
v___x_239_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Header_Name_ofString_x3f_spec__0(v___x_238_, v___x_236_);
lean_dec_ref_known(v___x_238_, 3);
v_decide_240_ = lean_nat_dec_eq(v___x_239_, v___x_237_);
lean_dec(v___x_239_);
if (v_decide_240_ == 0)
{
lean_object* v___x_241_; 
v___x_241_ = l_String_mapAux___at___00Std_Http_Header_Name_ofString_x3f_spec__1(v___y_235_, v___x_236_);
v___y_230_ = v___x_241_;
goto v___jp_229_;
}
else
{
v___y_230_ = v___y_235_;
goto v___jp_229_;
}
}
v___jp_242_:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_243_ = lean_unsigned_to_nat(0u);
v___x_244_ = lean_string_utf8_byte_size(v_s_228_);
v___x_245_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_245_, 0, v_s_228_);
lean_ctor_set(v___x_245_, 1, v___x_243_);
lean_ctor_set(v___x_245_, 2, v___x_244_);
v___x_246_ = l_String_Slice_trimAscii(v___x_245_);
v___x_247_ = l_String_Slice_toString(v___x_246_);
lean_dec_ref(v___x_246_);
v___y_235_ = v___x_247_;
goto v___jp_234_;
}
v___jp_248_:
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_string_utf8_byte_size(v_s_228_);
lean_inc_ref(v_s_228_);
v___x_251_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_251_, 0, v_s_228_);
lean_ctor_set(v___x_251_, 1, v___x_249_);
lean_ctor_set(v___x_251_, 2, v___x_250_);
v___x_252_ = l_String_Slice_Pos_prev_x3f(v___x_251_, v___x_250_);
lean_dec_ref_known(v___x_251_, 3);
if (!lean_is_scalar(v___x_252_))
{
lean_object* v_val_253_; uint8_t v_decide_254_; 
v_val_253_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_val_253_);
lean_dec_ref_known(v___x_252_, 1);
v_decide_254_ = lean_nat_dec_eq(v_val_253_, v___x_250_);
if (v_decide_254_ == 0)
{
uint32_t v___x_255_; uint32_t v___x_256_; uint8_t v___x_257_; 
v___x_255_ = lean_string_utf8_get_fast(v_s_228_, v_val_253_);
lean_dec(v_val_253_);
v___x_256_ = 32;
v___x_257_ = lean_uint32_dec_eq(v___x_255_, v___x_256_);
if (v___x_257_ == 0)
{
uint32_t v___x_258_; uint8_t v___x_259_; 
v___x_258_ = 9;
v___x_259_ = lean_uint32_dec_eq(v___x_255_, v___x_258_);
if (v___x_259_ == 0)
{
uint32_t v___x_260_; uint8_t v___x_261_; 
v___x_260_ = 13;
v___x_261_ = lean_uint32_dec_eq(v___x_255_, v___x_260_);
if (v___x_261_ == 0)
{
uint32_t v___x_262_; uint8_t v___x_263_; 
v___x_262_ = 10;
v___x_263_ = lean_uint32_dec_eq(v___x_255_, v___x_262_);
if (v___x_263_ == 0)
{
v___y_235_ = v_s_228_;
goto v___jp_234_;
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_242_;
}
}
else
{
goto v___jp_242_;
}
}
else
{
lean_dec(v_val_253_);
v___y_235_ = v_s_228_;
goto v___jp_234_;
}
}
else
{
v___y_235_ = v_s_228_;
goto v___jp_234_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Name_0__Std_Http_Header_Name_ofAsciiBytes_x3f_lower(lean_object* v_b_276_, lean_object* v_i_277_, lean_object* v_n_278_){
_start:
{
lean_object* v___y_280_; uint8_t v___y_285_; uint8_t v___x_293_; 
v___x_293_ = lean_nat_dec_lt(v_i_277_, v_n_278_);
if (v___x_293_ == 0)
{
lean_dec(v_i_277_);
return v_b_276_;
}
else
{
lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_294_ = lean_byte_array_size(v_b_276_);
v___x_295_ = lean_nat_dec_lt(v_i_277_, v___x_294_);
if (v___x_295_ == 0)
{
uint8_t v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_296_ = 0;
v___x_297_ = lean_box(v___x_296_);
v___x_298_ = l_outOfBounds___redArg(v___x_297_);
lean_dec(v___x_297_);
v___x_299_ = lean_unbox(v___x_298_);
lean_dec(v___x_298_);
v___y_285_ = v___x_299_;
goto v___jp_284_;
}
else
{
uint8_t v___x_300_; 
v___x_300_ = lean_byte_array_fget(v_b_276_, v_i_277_);
v___y_285_ = v___x_300_;
goto v___jp_284_;
}
}
v___jp_279_:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = lean_unsigned_to_nat(1u);
v___x_282_ = lean_nat_add(v_i_277_, v___x_281_);
lean_dec(v_i_277_);
v_b_276_ = v___y_280_;
v_i_277_ = v___x_282_;
goto _start;
}
v___jp_284_:
{
uint8_t v___x_286_; uint8_t v___x_287_; 
v___x_286_ = 65;
v___x_287_ = lean_uint8_dec_le(v___x_286_, v___y_285_);
if (v___x_287_ == 0)
{
v___y_280_ = v_b_276_;
goto v___jp_279_;
}
else
{
uint8_t v___x_288_; uint8_t v___x_289_; 
v___x_288_ = 90;
v___x_289_ = lean_uint8_dec_le(v___y_285_, v___x_288_);
if (v___x_289_ == 0)
{
v___y_280_ = v_b_276_;
goto v___jp_279_;
}
else
{
uint8_t v___x_290_; uint8_t v___x_291_; lean_object* v___x_292_; 
v___x_290_ = 32;
v___x_291_ = lean_uint8_add(v___y_285_, v___x_290_);
v___x_292_ = lean_byte_array_set(v_b_276_, v_i_277_, v___x_291_);
v___y_280_ = v___x_292_;
goto v___jp_279_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Name_0__Std_Http_Header_Name_ofAsciiBytes_x3f_lower___boxed(lean_object* v_b_301_, lean_object* v_i_302_, lean_object* v_n_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l___private_Std_Http_Data_Headers_Name_0__Std_Http_Header_Name_ofAsciiBytes_x3f_lower(v_b_301_, v_i_302_, v_n_303_);
lean_dec(v_n_303_);
return v_res_304_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Name_ofAsciiBytes_x3f_spec__0(lean_object* v___x_305_, lean_object* v_as_306_, size_t v_i_307_, size_t v_stop_308_){
_start:
{
uint8_t v___y_314_; uint8_t v___y_315_; uint8_t v___y_317_; uint8_t v___y_318_; uint8_t v___y_319_; uint8_t v___y_326_; uint8_t v___y_327_; uint8_t v___y_328_; uint32_t v___y_329_; uint8_t v___y_335_; uint8_t v___y_336_; uint8_t v___y_337_; uint32_t v___y_338_; uint8_t v___y_344_; lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_406_ = lean_unsigned_to_nat(0u);
v___x_407_ = lean_nat_dec_eq(v___x_305_, v___x_406_);
if (v___x_407_ == 0)
{
uint8_t v___x_408_; 
v___x_408_ = 1;
v___y_344_ = v___x_408_;
goto v___jp_343_;
}
else
{
uint8_t v___x_409_; 
v___x_409_ = 0;
v___y_344_ = v___x_409_;
goto v___jp_343_;
}
v___jp_309_:
{
size_t v___x_310_; size_t v___x_311_; 
v___x_310_ = ((size_t)1ULL);
v___x_311_ = lean_usize_add(v_i_307_, v___x_310_);
v_i_307_ = v___x_311_;
goto _start;
}
v___jp_313_:
{
if (v___y_315_ == 0)
{
goto v___jp_309_;
}
else
{
return v___y_314_;
}
}
v___jp_316_:
{
uint32_t v___x_320_; uint32_t v___x_321_; uint8_t v___x_322_; 
v___x_320_ = lean_uint8_to_uint32(v___y_318_);
v___x_321_ = 65;
v___x_322_ = lean_uint32_dec_le(v___x_321_, v___x_320_);
if (v___x_322_ == 0)
{
goto v___jp_309_;
}
else
{
uint32_t v___x_323_; uint8_t v___x_324_; 
v___x_323_ = 90;
v___x_324_ = lean_uint32_dec_le(v___x_320_, v___x_323_);
if (v___x_324_ == 0)
{
goto v___jp_309_;
}
else
{
v___y_314_ = v___y_319_;
v___y_315_ = v___y_317_;
goto v___jp_313_;
}
}
}
v___jp_325_:
{
uint32_t v___x_330_; uint8_t v___x_331_; 
v___x_330_ = 97;
v___x_331_ = lean_uint32_dec_le(v___x_330_, v___y_329_);
if (v___x_331_ == 0)
{
v___y_314_ = v___y_328_;
v___y_315_ = v___y_326_;
goto v___jp_313_;
}
else
{
uint32_t v___x_332_; uint8_t v___x_333_; 
v___x_332_ = 122;
v___x_333_ = lean_uint32_dec_le(v___y_329_, v___x_332_);
if (v___x_333_ == 0)
{
v___y_314_ = v___y_328_;
v___y_315_ = v___y_326_;
goto v___jp_313_;
}
else
{
v___y_317_ = v___y_326_;
v___y_318_ = v___y_327_;
v___y_319_ = v___y_328_;
goto v___jp_316_;
}
}
}
v___jp_334_:
{
uint32_t v___x_339_; uint8_t v___x_340_; 
v___x_339_ = 65;
v___x_340_ = lean_uint32_dec_le(v___x_339_, v___y_338_);
if (v___x_340_ == 0)
{
v___y_326_ = v___y_335_;
v___y_327_ = v___y_336_;
v___y_328_ = v___y_337_;
v___y_329_ = v___y_338_;
goto v___jp_325_;
}
else
{
uint32_t v___x_341_; uint8_t v___x_342_; 
v___x_341_ = 90;
v___x_342_ = lean_uint32_dec_le(v___y_338_, v___x_341_);
if (v___x_342_ == 0)
{
v___y_326_ = v___y_335_;
v___y_327_ = v___y_336_;
v___y_328_ = v___y_337_;
v___y_329_ = v___y_338_;
goto v___jp_325_;
}
else
{
v___y_317_ = v___y_335_;
v___y_318_ = v___y_336_;
v___y_319_ = v___y_337_;
goto v___jp_316_;
}
}
}
v___jp_343_:
{
uint8_t v___x_345_; 
v___x_345_ = lean_usize_dec_eq(v_i_307_, v_stop_308_);
if (v___x_345_ == 0)
{
uint8_t v___x_346_; lean_object* v___x_347_; uint8_t v___x_348_; uint8_t v___x_349_; uint8_t v___x_350_; 
v___x_346_ = 1;
v___x_347_ = lean_array_uget_borrowed(v_as_306_, v_i_307_);
v___x_348_ = 128;
v___x_349_ = lean_unbox(v___x_347_);
v___x_350_ = lean_uint8_dec_lt(v___x_349_, v___x_348_);
if (v___x_350_ == 0)
{
v___y_314_ = v___x_346_;
v___y_315_ = v___y_344_;
goto v___jp_313_;
}
else
{
uint8_t v___x_351_; uint32_t v___x_352_; uint32_t v___x_353_; uint8_t v___x_354_; 
v___x_351_ = lean_unbox(v___x_347_);
v___x_352_ = lean_uint8_to_uint32(v___x_351_);
v___x_353_ = 33;
v___x_354_ = lean_uint32_dec_eq(v___x_352_, v___x_353_);
if (v___x_354_ == 0)
{
uint32_t v___x_355_; uint8_t v___x_356_; 
v___x_355_ = 35;
v___x_356_ = lean_uint32_dec_eq(v___x_352_, v___x_355_);
if (v___x_356_ == 0)
{
uint32_t v___x_357_; uint8_t v___x_358_; 
v___x_357_ = 36;
v___x_358_ = lean_uint32_dec_eq(v___x_352_, v___x_357_);
if (v___x_358_ == 0)
{
uint32_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = 37;
v___x_360_ = lean_uint32_dec_eq(v___x_352_, v___x_359_);
if (v___x_360_ == 0)
{
uint32_t v___x_361_; uint8_t v___x_362_; 
v___x_361_ = 38;
v___x_362_ = lean_uint32_dec_eq(v___x_352_, v___x_361_);
if (v___x_362_ == 0)
{
uint32_t v___x_363_; uint8_t v___x_364_; 
v___x_363_ = 39;
v___x_364_ = lean_uint32_dec_eq(v___x_352_, v___x_363_);
if (v___x_364_ == 0)
{
uint32_t v___x_365_; uint8_t v___x_366_; 
v___x_365_ = 42;
v___x_366_ = lean_uint32_dec_eq(v___x_352_, v___x_365_);
if (v___x_366_ == 0)
{
uint32_t v___x_367_; uint8_t v___x_368_; 
v___x_367_ = 43;
v___x_368_ = lean_uint32_dec_eq(v___x_352_, v___x_367_);
if (v___x_368_ == 0)
{
uint32_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 45;
v___x_370_ = lean_uint32_dec_eq(v___x_352_, v___x_369_);
if (v___x_370_ == 0)
{
uint32_t v___x_371_; uint8_t v___x_372_; 
v___x_371_ = 46;
v___x_372_ = lean_uint32_dec_eq(v___x_352_, v___x_371_);
if (v___x_372_ == 0)
{
uint32_t v___x_373_; uint8_t v___x_374_; 
v___x_373_ = 94;
v___x_374_ = lean_uint32_dec_eq(v___x_352_, v___x_373_);
if (v___x_374_ == 0)
{
uint32_t v___x_375_; uint8_t v___x_376_; 
v___x_375_ = 95;
v___x_376_ = lean_uint32_dec_eq(v___x_352_, v___x_375_);
if (v___x_376_ == 0)
{
uint32_t v___x_377_; uint8_t v___x_378_; 
v___x_377_ = 96;
v___x_378_ = lean_uint32_dec_eq(v___x_352_, v___x_377_);
if (v___x_378_ == 0)
{
uint32_t v___x_379_; uint8_t v___x_380_; 
v___x_379_ = 124;
v___x_380_ = lean_uint32_dec_eq(v___x_352_, v___x_379_);
if (v___x_380_ == 0)
{
uint32_t v___x_381_; uint8_t v___x_382_; 
v___x_381_ = 126;
v___x_382_ = lean_uint32_dec_eq(v___x_352_, v___x_381_);
if (v___x_382_ == 0)
{
uint32_t v___x_383_; uint8_t v___x_384_; 
v___x_383_ = 48;
v___x_384_ = lean_uint32_dec_le(v___x_383_, v___x_352_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = lean_unbox(v___x_347_);
v___y_335_ = v___y_344_;
v___y_336_ = v___x_385_;
v___y_337_ = v___x_346_;
v___y_338_ = v___x_352_;
goto v___jp_334_;
}
else
{
uint32_t v___x_386_; uint8_t v___x_387_; 
v___x_386_ = 57;
v___x_387_ = lean_uint32_dec_le(v___x_352_, v___x_386_);
if (v___x_387_ == 0)
{
uint8_t v___x_388_; 
v___x_388_ = lean_unbox(v___x_347_);
v___y_335_ = v___y_344_;
v___y_336_ = v___x_388_;
v___y_337_ = v___x_346_;
v___y_338_ = v___x_352_;
goto v___jp_334_;
}
else
{
uint8_t v___x_389_; 
v___x_389_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_389_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
}
else
{
uint8_t v___x_390_; 
v___x_390_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_390_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_391_; 
v___x_391_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_391_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_392_; 
v___x_392_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_392_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_393_; 
v___x_393_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_393_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_394_; 
v___x_394_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_394_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_395_; 
v___x_395_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_395_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_396_; 
v___x_396_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_396_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_397_; 
v___x_397_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_397_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_398_; 
v___x_398_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_398_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_399_; 
v___x_399_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_399_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_400_; 
v___x_400_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_400_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_401_; 
v___x_401_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_401_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_402_; 
v___x_402_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_402_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_403_; 
v___x_403_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_403_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
else
{
uint8_t v___x_404_; 
v___x_404_ = lean_unbox(v___x_347_);
v___y_317_ = v___y_344_;
v___y_318_ = v___x_404_;
v___y_319_ = v___x_346_;
goto v___jp_316_;
}
}
}
else
{
uint8_t v___x_405_; 
v___x_405_ = 0;
return v___x_405_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Name_ofAsciiBytes_x3f_spec__0___boxed(lean_object* v___x_410_, lean_object* v_as_411_, lean_object* v_i_412_, lean_object* v_stop_413_){
_start:
{
size_t v_i_boxed_414_; size_t v_stop_boxed_415_; uint8_t v_res_416_; lean_object* v_r_417_; 
v_i_boxed_414_ = lean_unbox_usize(v_i_412_);
lean_dec(v_i_412_);
v_stop_boxed_415_ = lean_unbox_usize(v_stop_413_);
lean_dec(v_stop_413_);
v_res_416_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Name_ofAsciiBytes_x3f_spec__0(v___x_410_, v_as_411_, v_i_boxed_414_, v_stop_boxed_415_);
lean_dec_ref(v_as_411_);
lean_dec(v___x_410_);
v_r_417_ = lean_box(v_res_416_);
return v_r_417_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_ofAsciiBytes_x3f(lean_object* v_b_418_){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_b_421_; lean_object* v___x_425_; uint8_t v___x_426_; 
v___x_419_ = lean_unsigned_to_nat(0u);
v___x_420_ = lean_byte_array_size(v_b_418_);
v_b_421_ = l___private_Std_Http_Data_Headers_Name_0__Std_Http_Header_Name_ofAsciiBytes_x3f_lower(v_b_418_, v___x_419_, v___x_420_);
v___x_425_ = lean_byte_array_size(v_b_421_);
v___x_426_ = lean_nat_dec_eq(v___x_425_, v___x_419_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
lean_inc_ref(v_b_421_);
v___x_427_ = lean_byte_array_data(v_b_421_);
v___x_428_ = lean_array_get_size(v___x_427_);
v___x_429_ = lean_nat_dec_lt(v___x_419_, v___x_428_);
if (v___x_429_ == 0)
{
lean_dec_ref(v___x_427_);
goto v___jp_422_;
}
else
{
if (v___x_429_ == 0)
{
lean_dec_ref(v___x_427_);
goto v___jp_422_;
}
else
{
size_t v___x_430_; size_t v___x_431_; uint8_t v___x_432_; 
v___x_430_ = ((size_t)0ULL);
v___x_431_ = lean_usize_of_nat(v___x_428_);
v___x_432_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Name_ofAsciiBytes_x3f_spec__0(v___x_425_, v___x_427_, v___x_430_, v___x_431_);
lean_dec_ref(v___x_427_);
if (v___x_432_ == 0)
{
goto v___jp_422_;
}
else
{
lean_object* v___x_433_; 
lean_dec_ref(v_b_421_);
v___x_433_ = lean_box(0);
return v___x_433_;
}
}
}
}
else
{
lean_object* v___x_434_; 
lean_dec_ref(v_b_421_);
v___x_434_ = lean_box(0);
return v___x_434_;
}
v___jp_422_:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = lean_string_from_utf8_unchecked(v_b_421_);
v___x_424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_Header_Name_ofString_x21_spec__0(lean_object* v_msg_435_){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = ((lean_object*)(l_Std_Http_Header_instReprName_repr___redArg___closed__12));
v___x_437_ = lean_panic_fn_borrowed(v___x_436_, v_msg_435_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_ofString_x21(lean_object* v_s_441_){
_start:
{
lean_object* v___x_442_; 
lean_inc_ref(v_s_441_);
v___x_442_ = l_Std_Http_Header_Name_ofString_x3f(v_s_441_);
if (!lean_is_scalar(v___x_442_))
{
lean_object* v_val_452_; 
lean_dec_ref(v_s_441_);
v_val_452_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_val_452_);
lean_dec_ref_known(v___x_442_, 1);
return v_val_452_;
}
else
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_443_ = ((lean_object*)(l_Std_Http_Header_Name_ofString_x21___closed__0));
v___x_444_ = ((lean_object*)(l_Std_Http_Header_Name_ofString_x21___closed__1));
v___x_445_ = lean_unsigned_to_nat(156u);
v___x_446_ = lean_unsigned_to_nat(12u);
v___x_447_ = ((lean_object*)(l_Std_Http_Header_Name_ofString_x21___closed__2));
v___x_448_ = l_String_quote(v_s_441_);
v___x_449_ = lean_string_append(v___x_447_, v___x_448_);
lean_dec_ref(v___x_448_);
v___x_450_ = l_mkPanicMessageWithDecl(v___x_443_, v___x_444_, v___x_445_, v___x_446_, v___x_449_);
lean_dec_ref(v___x_449_);
v___x_451_ = l_panic___at___00Std_Http_Header_Name_ofString_x21_spec__0(v___x_450_);
return v___x_451_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_toCanonical___lam__0(lean_object* v___x_453_, lean_object* v___x_454_, lean_object* v___x_455_, lean_object* v_name_456_, lean_object* v___x_457_, lean_object* v___x_458_, lean_object* v_it_459_, lean_object* v_acc_460_, lean_object* v_hP_461_, lean_object* v_recur_462_){
_start:
{
lean_object* v_it_464_; lean_object* v_out_465_; lean_object* v_it_481_; lean_object* v_startInclusive_482_; lean_object* v_endExclusive_483_; 
if (!lean_is_scalar(v_it_459_))
{
lean_object* v_currPos_496_; lean_object* v_searcher_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_520_; 
v_currPos_496_ = lean_ctor_get(v_it_459_, 0);
v_searcher_497_ = lean_ctor_get(v_it_459_, 1);
v_isSharedCheck_520_ = !lean_is_exclusive(v_it_459_);
if (v_isSharedCheck_520_ == 0)
{
v___x_499_ = v_it_459_;
v_isShared_500_ = v_isSharedCheck_520_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_searcher_497_);
lean_inc(v_currPos_496_);
lean_dec(v_it_459_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_520_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
uint8_t v_decide_501_; 
v_decide_501_ = lean_nat_dec_eq(v_searcher_497_, v___x_457_);
if (v_decide_501_ == 0)
{
uint32_t v___x_502_; uint32_t v___x_503_; uint8_t v___x_504_; 
lean_dec(v___x_457_);
v___x_502_ = lean_string_utf8_get_fast(v_name_456_, v_searcher_497_);
v___x_503_ = 45;
v___x_504_ = lean_uint32_dec_eq(v___x_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_507_; 
v___x_505_ = lean_string_utf8_next_fast(v_name_456_, v_searcher_497_);
lean_dec(v_searcher_497_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 1, v___x_505_);
v___x_507_ = v___x_499_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_currPos_496_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v___x_505_);
v___x_507_ = v_reuseFailAlloc_509_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
lean_object* v___x_508_; 
v___x_508_ = lean_apply_4(v_recur_462_, v___x_507_, v_acc_460_, lean_box(0), lean_box(0));
return v___x_508_;
}
}
else
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_slice_513_; lean_object* v_nextIt_515_; 
v___x_510_ = lean_string_utf8_next_fast(v_name_456_, v_searcher_497_);
v___x_511_ = lean_nat_sub(v___x_510_, v_searcher_497_);
v___x_512_ = lean_nat_add(v_searcher_497_, v___x_511_);
lean_dec(v___x_511_);
v_slice_513_ = l_String_Slice_subslice_x21(v___x_458_, v_currPos_496_, v_searcher_497_);
lean_inc(v___x_512_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 1, v___x_512_);
lean_ctor_set(v___x_499_, 0, v___x_512_);
v_nextIt_515_ = v___x_499_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v___x_512_);
v_nextIt_515_ = v_reuseFailAlloc_518_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v_startInclusive_516_; lean_object* v_endExclusive_517_; 
v_startInclusive_516_ = lean_ctor_get(v_slice_513_, 0);
lean_inc(v_startInclusive_516_);
v_endExclusive_517_ = lean_ctor_get(v_slice_513_, 1);
lean_inc(v_endExclusive_517_);
lean_dec_ref(v_slice_513_);
v_it_481_ = v_nextIt_515_;
v_startInclusive_482_ = v_startInclusive_516_;
v_endExclusive_483_ = v_endExclusive_517_;
goto v___jp_480_;
}
}
}
else
{
lean_object* v___x_519_; 
lean_del_object(v___x_499_);
lean_dec(v_searcher_497_);
v___x_519_ = lean_box(1);
v_it_481_ = v___x_519_;
v_startInclusive_482_ = v_currPos_496_;
v_endExclusive_483_ = v___x_457_;
goto v___jp_480_;
}
}
}
else
{
lean_dec_ref(v_recur_462_);
lean_dec(v___x_457_);
return v_acc_460_;
}
v___jp_463_:
{
if (!lean_is_scalar(v_acc_460_))
{
lean_object* v_val_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_479_; 
v_val_468_ = lean_ctor_get(v_acc_460_, 0);
v_isSharedCheck_479_ = !lean_is_exclusive(v_acc_460_);
if (v_isSharedCheck_479_ == 0)
{
v___x_470_ = v_acc_460_;
v_isShared_471_ = v_isSharedCheck_479_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_val_468_);
lean_dec(v_acc_460_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_479_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_476_; 
v___x_472_ = lean_string_utf8_extract_fast(v___x_453_, v___x_454_, v___x_455_);
v___x_473_ = lean_string_append(v_val_468_, v___x_472_);
lean_dec_ref(v___x_472_);
v___x_474_ = lean_string_append(v___x_473_, v_out_465_);
lean_dec_ref(v_out_465_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 0, v___x_474_);
v___x_476_ = v___x_470_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___x_474_);
v___x_476_ = v_reuseFailAlloc_478_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
lean_object* v___x_477_; 
v___x_477_ = lean_apply_4(v_recur_462_, v_it_464_, v___x_476_, lean_box(0), lean_box(0));
return v___x_477_;
}
}
}
else
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_466_, 0, v_out_465_);
v___x_467_ = lean_apply_4(v_recur_462_, v_it_464_, v___x_466_, lean_box(0), lean_box(0));
return v___x_467_;
}
}
v___jp_480_:
{
lean_object* v___x_484_; lean_object* v___x_485_; uint32_t v___x_486_; uint32_t v___x_487_; uint8_t v___x_488_; 
v___x_484_ = lean_string_utf8_extract_fast(v_name_456_, v_startInclusive_482_, v_endExclusive_483_);
lean_dec(v_endExclusive_483_);
lean_dec(v_startInclusive_482_);
v___x_485_ = lean_unsigned_to_nat(0u);
v___x_486_ = lean_string_utf8_get(v___x_484_, v___x_485_);
v___x_487_ = 97;
v___x_488_ = lean_uint32_dec_le(v___x_487_, v___x_486_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; 
v___x_489_ = lean_string_utf8_set(v___x_484_, v___x_485_, v___x_486_);
v_it_464_ = v_it_481_;
v_out_465_ = v___x_489_;
goto v___jp_463_;
}
else
{
uint32_t v___x_490_; uint8_t v___x_491_; 
v___x_490_ = 122;
v___x_491_ = lean_uint32_dec_le(v___x_486_, v___x_490_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; 
v___x_492_ = lean_string_utf8_set(v___x_484_, v___x_485_, v___x_486_);
v_it_464_ = v_it_481_;
v_out_465_ = v___x_492_;
goto v___jp_463_;
}
else
{
uint32_t v___x_493_; uint32_t v___x_494_; lean_object* v___x_495_; 
v___x_493_ = 4294967264;
v___x_494_ = lean_uint32_add(v___x_486_, v___x_493_);
v___x_495_ = lean_string_utf8_set(v___x_484_, v___x_485_, v___x_494_);
v_it_464_ = v_it_481_;
v_out_465_ = v___x_495_;
goto v___jp_463_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_toCanonical___lam__0___boxed(lean_object* v___x_521_, lean_object* v___x_522_, lean_object* v___x_523_, lean_object* v_name_524_, lean_object* v___x_525_, lean_object* v___x_526_, lean_object* v_it_527_, lean_object* v_acc_528_, lean_object* v_hP_529_, lean_object* v_recur_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l_Std_Http_Header_Name_toCanonical___lam__0(v___x_521_, v___x_522_, v___x_523_, v_name_524_, v___x_525_, v___x_526_, v_it_527_, v_acc_528_, v_hP_529_, v_recur_530_);
lean_dec_ref(v___x_526_);
lean_dec_ref(v_name_524_);
lean_dec(v___x_523_);
lean_dec(v___x_522_);
lean_dec_ref(v___x_521_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_toCanonical(lean_object* v_name_535_){
_start:
{
lean_object* v___f_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v_it_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___f_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___f_536_ = ((lean_object*)(l_Std_Http_Header_Name_toCanonical___closed__0));
v___x_537_ = lean_unsigned_to_nat(0u);
v___x_538_ = lean_string_utf8_byte_size(v_name_535_);
lean_inc_ref(v_name_535_);
v___x_539_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_539_, 0, v_name_535_);
lean_ctor_set(v___x_539_, 1, v___x_537_);
lean_ctor_set(v___x_539_, 2, v___x_538_);
lean_inc_ref(v___x_539_);
v_it_540_ = l_String_Slice_splitToSubslice___redArg(v___x_539_, v___f_536_);
v___x_541_ = ((lean_object*)(l_Std_Http_Header_Name_toCanonical___closed__1));
v___x_542_ = lean_unsigned_to_nat(1u);
v___f_543_ = lean_alloc_closure((void*)(l_Std_Http_Header_Name_toCanonical___lam__0___boxed), 10, 6);
lean_closure_set(v___f_543_, 0, v___x_541_);
lean_closure_set(v___f_543_, 1, v___x_537_);
lean_closure_set(v___f_543_, 2, v___x_542_);
lean_closure_set(v___f_543_, 3, v_name_535_);
lean_closure_set(v___f_543_, 4, v___x_538_);
lean_closure_set(v___f_543_, 5, v___x_539_);
v___x_544_ = lean_box(0);
v___x_545_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_543_, v_it_540_, v___x_544_, lean_box(0));
if (!lean_is_scalar(v___x_545_))
{
lean_object* v_val_547_; 
v_val_547_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_val_547_);
lean_dec_ref_known(v___x_545_, 1);
return v_val_547_;
}
else
{
lean_object* v___x_546_; 
v___x_546_ = ((lean_object*)(l_Std_Http_Header_Name_toCanonical___closed__2));
return v___x_546_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_Name_is(lean_object* v_name_548_, lean_object* v_s_549_){
_start:
{
lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = l_String_mapAux___at___00Std_Http_Header_Name_ofString_x3f_spec__1(v_s_549_, v___x_550_);
v___x_552_ = lean_string_dec_eq(v_name_548_, v___x_551_);
lean_dec_ref(v___x_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_is___boxed(lean_object* v_name_553_, lean_object* v_s_554_){
_start:
{
uint8_t v_res_555_; lean_object* v_r_556_; 
v_res_555_ = l_Std_Http_Header_Name_is(v_name_553_, v_s_554_);
lean_dec_ref(v_name_553_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instToString___lam__1(lean_object* v_name_557_){
_start:
{
lean_object* v___f_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_it_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___f_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___f_558_ = ((lean_object*)(l_Std_Http_Header_Name_toCanonical___closed__0));
v___x_559_ = lean_unsigned_to_nat(0u);
v___x_560_ = lean_string_utf8_byte_size(v_name_557_);
lean_inc_ref(v_name_557_);
v___x_561_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_561_, 0, v_name_557_);
lean_ctor_set(v___x_561_, 1, v___x_559_);
lean_ctor_set(v___x_561_, 2, v___x_560_);
lean_inc_ref(v___x_561_);
v_it_562_ = l_String_Slice_splitToSubslice___redArg(v___x_561_, v___f_558_);
v___x_563_ = ((lean_object*)(l_Std_Http_Header_Name_toCanonical___closed__1));
v___x_564_ = lean_unsigned_to_nat(1u);
v___f_565_ = lean_alloc_closure((void*)(l_Std_Http_Header_Name_toCanonical___lam__0___boxed), 10, 6);
lean_closure_set(v___f_565_, 0, v___x_563_);
lean_closure_set(v___f_565_, 1, v___x_559_);
lean_closure_set(v___f_565_, 2, v___x_564_);
lean_closure_set(v___f_565_, 3, v_name_557_);
lean_closure_set(v___f_565_, 4, v___x_560_);
lean_closure_set(v___f_565_, 5, v___x_561_);
v___x_566_ = lean_box(0);
v___x_567_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_565_, v_it_562_, v___x_566_, lean_box(0));
if (!lean_is_scalar(v___x_567_))
{
lean_object* v_val_569_; 
v_val_569_ = lean_ctor_get(v___x_567_, 0);
lean_inc(v_val_569_);
lean_dec_ref_known(v___x_567_, 1);
return v_val_569_;
}
else
{
lean_object* v___x_568_; 
v___x_568_ = ((lean_object*)(l_Std_Http_Header_Name_toCanonical___closed__2));
return v___x_568_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11_go(lean_object* v_name_572_, lean_object* v_i_573_, uint8_t v_upper_574_, lean_object* v_out_575_){
_start:
{
lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_576_ = lean_string_utf8_byte_size(v_name_572_);
v___x_577_ = lean_nat_dec_lt(v_i_573_, v___x_576_);
if (v___x_577_ == 0)
{
lean_dec(v_i_573_);
return v_out_575_;
}
else
{
uint8_t v_b_578_; lean_object* v___x_579_; lean_object* v___x_580_; uint8_t v___x_581_; uint8_t v___x_582_; uint8_t v___y_584_; 
lean_inc(v_i_573_);
v_b_578_ = lean_string_get_byte_fast(v_name_572_, v_i_573_);
v___x_579_ = lean_unsigned_to_nat(1u);
v___x_580_ = lean_nat_add(v_i_573_, v___x_579_);
lean_dec(v_i_573_);
v___x_581_ = 45;
v___x_582_ = lean_uint8_dec_eq(v_b_578_, v___x_581_);
if (v_upper_574_ == 0)
{
v___y_584_ = v_b_578_;
goto v___jp_583_;
}
else
{
uint8_t v___x_587_; uint8_t v___x_588_; uint8_t v___x_589_; uint8_t v___x_590_; uint8_t v___x_591_; uint8_t v___x_592_; uint8_t v___x_593_; uint8_t v___x_594_; 
v___x_587_ = 97;
v___x_588_ = lean_uint8_sub(v_b_578_, v___x_587_);
v___x_589_ = 26;
v___x_590_ = lean_uint8_dec_lt(v___x_588_, v___x_589_);
v___x_591_ = lean_bool_to_uint8(v___x_590_);
v___x_592_ = 5;
v___x_593_ = lean_uint8_shift_left(v___x_591_, v___x_592_);
v___x_594_ = lean_uint8_sub(v_b_578_, v___x_593_);
v___y_584_ = v___x_594_;
goto v___jp_583_;
}
v___jp_583_:
{
lean_object* v___x_585_; 
v___x_585_ = lean_byte_array_push(v_out_575_, v___y_584_);
v_i_573_ = v___x_580_;
v_upper_574_ = v___x_582_;
v_out_575_ = v___x_585_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11_go___boxed(lean_object* v_name_595_, lean_object* v_i_596_, lean_object* v_upper_597_, lean_object* v_out_598_){
_start:
{
uint8_t v_upper_boxed_599_; lean_object* v_res_600_; 
v_upper_boxed_599_ = lean_unbox(v_upper_597_);
v_res_600_ = l_Std_Http_Header_Name_instEncodeV11_go(v_name_595_, v_i_596_, v_upper_boxed_599_, v_out_598_);
lean_dec_ref(v_name_595_);
return v_res_600_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11___lam__0(lean_object* v_out_601_, lean_object* v_name_602_){
_start:
{
lean_object* v___x_603_; uint8_t v___x_604_; lean_object* v___x_605_; 
v___x_603_ = lean_unsigned_to_nat(0u);
v___x_604_ = 1;
v___x_605_ = l_Std_Http_Header_Name_instEncodeV11_go(v_name_602_, v___x_603_, v___x_604_, v_out_601_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Name_instEncodeV11___lam__0___boxed(lean_object* v_out_606_, lean_object* v_name_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Std_Http_Header_Name_instEncodeV11___lam__0(v_out_606_, v_name_607_);
lean_dec_ref(v_name_607_);
return v_res_608_;
}
}
lean_object* runtime_initialize_Init_Data_ToString(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_LawfulHashable(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Headers_Bytes(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iter(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_Headers_Name(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_LawfulHashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers_Bytes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_Headers_Name(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Std_Http_Header_Name_isValidHeaderValue___autoParam = _init_l_Std_Http_Header_Name_isValidHeaderValue___autoParam();
lean_mark_persistent(l_Std_Http_Header_Name_isValidHeaderValue___autoParam);
l_Std_Http_Header_Name_isLowerCase___autoParam = _init_l_Std_Http_Header_Name_isLowerCase___autoParam();
lean_mark_persistent(l_Std_Http_Header_Name_isLowerCase___autoParam);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ToString(uint8_t builtin);
lean_object* initialize_Init_Data_LawfulHashable(uint8_t builtin);
lean_object* initialize_Std_Http_Internal(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Headers_Bytes(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iter(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_Headers_Name(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_LawfulHashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Headers_Bytes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_Headers_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_Headers_Name(builtin);
}
#ifdef __cplusplus
}
#endif
