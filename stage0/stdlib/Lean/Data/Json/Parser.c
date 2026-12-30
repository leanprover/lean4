// Lean compiler output
// Module: Lean.Data.Json.Parser
// Imports: public import Lean.Data.Json.Basic public import Std.Internal.Parsec import Init.Data.String.Bootstrap import Init.While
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
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_string_uget_byte_fast(lean_object*, size_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint16_t lean_uint32_to_uint16(uint32_t);
uint16_t lean_uint16_shift_left(uint16_t, uint16_t);
uint16_t lean_uint16_lor(uint16_t, uint16_t);
uint8_t lean_uint16_dec_lt(uint16_t, uint16_t);
uint32_t lean_uint16_to_uint32(uint16_t);
uint32_t lean_uint32_land(uint32_t, uint32_t);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_shiftl(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
extern lean_object* l_System_Platform_numBits;
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(lean_object*, lean_object*);
lean_object* l_Std_Internal_Parsec_String_pstring(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run___redArg(lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_Parser_hexChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "invalid hex character"};
static const lean_object* l_Lean_Json_Parser_hexChar___closed__0 = (const lean_object*)&l_Lean_Json_Parser_hexChar___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_hexChar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_hexChar___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_hexChar___closed__1 = (const lean_object*)&l_Lean_Json_Parser_hexChar___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_hexChar(lean_object*);
static const lean_string_object l_Lean_Json_Parser_finishSurrogatePair___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Json_Parser_finishSurrogatePair___closed__0 = (const lean_object*)&l_Lean_Json_Parser_finishSurrogatePair___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_finishSurrogatePair___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_finishSurrogatePair___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_finishSurrogatePair___closed__1 = (const lean_object*)&l_Lean_Json_Parser_finishSurrogatePair___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_finishSurrogatePair(uint16_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_finishSurrogatePair___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_Parser_escapedChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "illegal \\u escape"};
static const lean_object* l_Lean_Json_Parser_escapedChar___closed__0 = (const lean_object*)&l_Lean_Json_Parser_escapedChar___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_escapedChar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_escapedChar___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_escapedChar___closed__1 = (const lean_object*)&l_Lean_Json_Parser_escapedChar___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__1;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__2;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__3;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__4;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__5;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__6;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__7;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__8;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar___boxed__const__9;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar(lean_object*);
static const lean_string_object l_Lean_Json_Parser_strCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unexpected character in string"};
static const lean_object* l_Lean_Json_Parser_strCore___closed__0 = (const lean_object*)&l_Lean_Json_Parser_strCore___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_strCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_strCore___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_strCore___closed__1 = (const lean_object*)&l_Lean_Json_Parser_strCore___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_strCore(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg(size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0(size_t, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_str(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natCoreNumDigits(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_Parser_lookahead___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "expected "};
static const lean_object* l_Lean_Json_Parser_lookahead___redArg___closed__0 = (const lean_object*)&l_Lean_Json_Parser_lookahead___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_Parser_natNonZero___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "expected 1-9"};
static const lean_object* l_Lean_Json_Parser_natNonZero___closed__0 = (const lean_object*)&l_Lean_Json_Parser_natNonZero___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_natNonZero___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_natNonZero___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_natNonZero___closed__1 = (const lean_object*)&l_Lean_Json_Parser_natNonZero___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natNonZero(lean_object*);
static const lean_string_object l_Lean_Json_Parser_natNumDigits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected digit"};
static const lean_object* l_Lean_Json_Parser_natNumDigits___closed__0 = (const lean_object*)&l_Lean_Json_Parser_natNumDigits___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_natNumDigits___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_natNumDigits___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_natNumDigits___closed__1 = (const lean_object*)&l_Lean_Json_Parser_natNumDigits___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natNumDigits(lean_object*);
static const lean_string_object l_Lean_Json_Parser_natMaybeZero___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "expected 0-9"};
static const lean_object* l_Lean_Json_Parser_natMaybeZero___closed__0 = (const lean_object*)&l_Lean_Json_Parser_natMaybeZero___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_natMaybeZero___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_natMaybeZero___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_natMaybeZero___closed__1 = (const lean_object*)&l_Lean_Json_Parser_natMaybeZero___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natMaybeZero(lean_object*);
static lean_once_cell_t l_Lean_Json_Parser_numSign___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Json_Parser_numSign___closed__0;
static lean_once_cell_t l_Lean_Json_Parser_numSign___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Json_Parser_numSign___closed__1;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_numSign(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_nat(lean_object*);
static lean_once_cell_t l_Lean_Json_Parser_numWithDecimals___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Json_Parser_numWithDecimals___closed__0;
static const lean_string_object l_Lean_Json_Parser_numWithDecimals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "too many decimals"};
static const lean_object* l_Lean_Json_Parser_numWithDecimals___closed__1 = (const lean_object*)&l_Lean_Json_Parser_numWithDecimals___closed__1_value;
static const lean_ctor_object l_Lean_Json_Parser_numWithDecimals___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_numWithDecimals___closed__1_value)}};
static const lean_object* l_Lean_Json_Parser_numWithDecimals___closed__2 = (const lean_object*)&l_Lean_Json_Parser_numWithDecimals___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_numWithDecimals(lean_object*);
static const lean_string_object l_Lean_Json_Parser_exponent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "exponent too large"};
static const lean_object* l_Lean_Json_Parser_exponent___closed__0 = (const lean_object*)&l_Lean_Json_Parser_exponent___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_exponent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_exponent___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_exponent___closed__1 = (const lean_object*)&l_Lean_Json_Parser_exponent___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_exponent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Json_Parser_num_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_num(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_maxDepth;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_Parser_arrayCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "unexpected character in array"};
static const lean_object* l_Lean_Json_Parser_arrayCore___closed__0 = (const lean_object*)&l_Lean_Json_Parser_arrayCore___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_arrayCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_arrayCore___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_arrayCore___closed__1 = (const lean_object*)&l_Lean_Json_Parser_arrayCore___closed__1_value;
static const lean_string_object l_Lean_Json_Parser_anyCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "unexpected input"};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__0 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_anyCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_anyCore___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__1 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__1_value;
static const lean_string_object l_Lean_Json_Parser_anyCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__2 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__2_value;
static const lean_string_object l_Lean_Json_Parser_anyCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__3 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__3_value;
static const lean_ctor_object l_Lean_Json_Parser_anyCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__4 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__4_value;
static const lean_string_object l_Lean_Json_Parser_anyCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__5 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__5_value;
static const lean_string_object l_Lean_Json_Parser_objectCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "expected :"};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__0 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_objectCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_objectCore___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__1 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__1_value;
static const lean_string_object l_Lean_Json_Parser_objectCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unexpected character in object"};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__2 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__2_value;
static const lean_ctor_object l_Lean_Json_Parser_objectCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_objectCore___closed__2_value)}};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__3 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__3_value;
static const lean_string_object l_Lean_Json_Parser_objectCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "duplicate object key "};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__4 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__4_value;
static const lean_string_object l_Lean_Json_Parser_objectCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "expected \""};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__5 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__5_value;
static const lean_ctor_object l_Lean_Json_Parser_objectCore___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_objectCore___closed__5_value)}};
static const lean_object* l_Lean_Json_Parser_objectCore___closed__6 = (const lean_object*)&l_Lean_Json_Parser_objectCore___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_objectCore(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Json_Parser_anyCore___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__6 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__6_value;
static const lean_array_object l_Lean_Json_Parser_anyCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__7 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__7_value;
static const lean_ctor_object l_Lean_Json_Parser_anyCore___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_anyCore___closed__7_value)}};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__8 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__8_value;
static const lean_string_object l_Lean_Json_Parser_anyCore___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "nesting deeper than 10000 levels"};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__9 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__9_value;
static const lean_ctor_object l_Lean_Json_Parser_anyCore___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_anyCore___closed__9_value)}};
static const lean_object* l_Lean_Json_Parser_anyCore___closed__10 = (const lean_object*)&l_Lean_Json_Parser_anyCore___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_anyCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_arrayCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_arrayCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_objectCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_anyCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_Parser_any___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expected end of input"};
static const lean_object* l_Lean_Json_Parser_any___closed__0 = (const lean_object*)&l_Lean_Json_Parser_any___closed__0_value;
static const lean_ctor_object l_Lean_Json_Parser_any___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_Parser_any___closed__0_value)}};
static const lean_object* l_Lean_Json_Parser_any___closed__1 = (const lean_object*)&l_Lean_Json_Parser_any___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_Parser_any(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_parse___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Parser_hexChar(lean_object* v_a_4_){
_start:
{
lean_object* v_fst_5_; lean_object* v_snd_6_; lean_object* v___x_7_; uint8_t v_decide_8_; 
v_fst_5_ = lean_ctor_get(v_a_4_, 0);
v_snd_6_ = lean_ctor_get(v_a_4_, 1);
v___x_7_ = lean_string_utf8_byte_size(v_fst_5_);
v_decide_8_ = lean_nat_dec_eq(v_snd_6_, v___x_7_);
if (v_decide_8_ == 0)
{
lean_object* v___x_10_; uint8_t v_isShared_11_; uint8_t v_isSharedCheck_50_; 
lean_inc(v_snd_6_);
lean_inc(v_fst_5_);
v_isSharedCheck_50_ = !lean_is_exclusive(v_a_4_);
if (v_isSharedCheck_50_ == 0)
{
lean_object* v_unused_51_; lean_object* v_unused_52_; 
v_unused_51_ = lean_ctor_get(v_a_4_, 1);
lean_dec(v_unused_51_);
v_unused_52_ = lean_ctor_get(v_a_4_, 0);
lean_dec(v_unused_52_);
v___x_10_ = v_a_4_;
v_isShared_11_ = v_isSharedCheck_50_;
goto v_resetjp_9_;
}
else
{
lean_dec(v_a_4_);
v___x_10_ = lean_box(0);
v_isShared_11_ = v_isSharedCheck_50_;
goto v_resetjp_9_;
}
v_resetjp_9_:
{
uint32_t v_c_12_; lean_object* v___x_13_; lean_object* v_it_x27_15_; 
v_c_12_ = lean_string_utf8_get_fast(v_fst_5_, v_snd_6_);
v___x_13_ = lean_string_utf8_next_fast(v_fst_5_, v_snd_6_);
lean_dec(v_snd_6_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 1, v___x_13_);
v_it_x27_15_ = v___x_10_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_fst_5_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v___x_13_);
v_it_x27_15_ = v_reuseFailAlloc_49_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
uint32_t v___x_41_; uint8_t v___x_42_; 
v___x_41_ = 48;
v___x_42_ = lean_uint32_dec_le(v___x_41_, v_c_12_);
if (v___x_42_ == 0)
{
goto v___jp_30_;
}
else
{
uint32_t v___x_43_; uint8_t v___x_44_; 
v___x_43_ = 57;
v___x_44_ = lean_uint32_dec_le(v_c_12_, v___x_43_);
if (v___x_44_ == 0)
{
goto v___jp_30_;
}
else
{
uint32_t v___x_45_; uint16_t v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_45_ = lean_uint32_sub(v_c_12_, v___x_41_);
v___x_46_ = lean_uint32_to_uint16(v___x_45_);
v___x_47_ = lean_box(v___x_46_);
v___x_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_48_, 0, v_it_x27_15_);
lean_ctor_set(v___x_48_, 1, v___x_47_);
return v___x_48_;
}
}
v___jp_16_:
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = ((lean_object*)(l_Lean_Json_Parser_hexChar___closed__1));
v___x_18_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_18_, 0, v_it_x27_15_);
lean_ctor_set(v___x_18_, 1, v___x_17_);
return v___x_18_;
}
v___jp_19_:
{
uint32_t v___x_20_; uint8_t v___x_21_; 
v___x_20_ = 65;
v___x_21_ = lean_uint32_dec_le(v___x_20_, v_c_12_);
if (v___x_21_ == 0)
{
goto v___jp_16_;
}
else
{
uint32_t v___x_22_; uint8_t v___x_23_; 
v___x_22_ = 70;
v___x_23_ = lean_uint32_dec_le(v_c_12_, v___x_22_);
if (v___x_23_ == 0)
{
goto v___jp_16_;
}
else
{
uint32_t v___x_24_; uint32_t v___x_25_; uint32_t v___x_26_; uint16_t v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_24_ = lean_uint32_sub(v_c_12_, v___x_20_);
v___x_25_ = 10;
v___x_26_ = lean_uint32_add(v___x_24_, v___x_25_);
v___x_27_ = lean_uint32_to_uint16(v___x_26_);
v___x_28_ = lean_box(v___x_27_);
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v_it_x27_15_);
lean_ctor_set(v___x_29_, 1, v___x_28_);
return v___x_29_;
}
}
}
v___jp_30_:
{
uint32_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 97;
v___x_32_ = lean_uint32_dec_le(v___x_31_, v_c_12_);
if (v___x_32_ == 0)
{
goto v___jp_19_;
}
else
{
uint32_t v___x_33_; uint8_t v___x_34_; 
v___x_33_ = 102;
v___x_34_ = lean_uint32_dec_le(v_c_12_, v___x_33_);
if (v___x_34_ == 0)
{
goto v___jp_19_;
}
else
{
uint32_t v___x_35_; uint32_t v___x_36_; uint32_t v___x_37_; uint16_t v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_35_ = lean_uint32_sub(v_c_12_, v___x_31_);
v___x_36_ = 10;
v___x_37_ = lean_uint32_add(v___x_35_, v___x_36_);
v___x_38_ = lean_uint32_to_uint16(v___x_37_);
v___x_39_ = lean_box(v___x_38_);
v___x_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_40_, 0, v_it_x27_15_);
lean_ctor_set(v___x_40_, 1, v___x_39_);
return v___x_40_;
}
}
}
}
}
}
else
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_box(0);
v___x_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_54_, 0, v_a_4_);
lean_ctor_set(v___x_54_, 1, v___x_53_);
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_finishSurrogatePair(uint16_t v_low_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___y_61_; lean_object* v_fst_64_; lean_object* v_snd_65_; lean_object* v___x_66_; uint8_t v_decide_67_; 
v_fst_64_ = lean_ctor_get(v_a_59_, 0);
v_snd_65_ = lean_ctor_get(v_a_59_, 1);
v___x_66_ = lean_string_utf8_byte_size(v_fst_64_);
v_decide_67_ = lean_nat_dec_eq(v_snd_65_, v___x_66_);
if (v_decide_67_ == 0)
{
lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_183_; 
lean_inc(v_snd_65_);
lean_inc(v_fst_64_);
v_isSharedCheck_183_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_183_ == 0)
{
lean_object* v_unused_184_; lean_object* v_unused_185_; 
v_unused_184_ = lean_ctor_get(v_a_59_, 1);
lean_dec(v_unused_184_);
v_unused_185_ = lean_ctor_get(v_a_59_, 0);
lean_dec(v_unused_185_);
v___x_69_ = v_a_59_;
v_isShared_70_ = v_isSharedCheck_183_;
goto v_resetjp_68_;
}
else
{
lean_dec(v_a_59_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_183_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
uint32_t v_c_71_; lean_object* v___x_72_; lean_object* v_it_x27_74_; 
v_c_71_ = lean_string_utf8_get_fast(v_fst_64_, v_snd_65_);
v___x_72_ = lean_string_utf8_next_fast(v_fst_64_, v_snd_65_);
lean_dec(v_snd_65_);
lean_inc(v_fst_64_);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 1, v___x_72_);
v_it_x27_74_ = v___x_69_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_fst_64_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v___x_72_);
v_it_x27_74_ = v_reuseFailAlloc_182_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
uint32_t v___x_75_; uint8_t v___x_76_; 
v___x_75_ = 92;
v___x_76_ = lean_uint32_dec_eq(v_c_71_, v___x_75_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec(v_fst_64_);
v___x_77_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__1));
v___x_78_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_78_, 0, v_it_x27_74_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
return v___x_78_;
}
else
{
uint8_t v_decide_79_; 
v_decide_79_ = lean_nat_dec_eq(v___x_72_, v___x_66_);
if (v_decide_79_ == 0)
{
uint32_t v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; uint32_t v___x_83_; uint8_t v___x_84_; 
lean_dec_ref(v_it_x27_74_);
v___x_80_ = lean_string_utf8_get_fast(v_fst_64_, v___x_72_);
v___x_81_ = lean_string_utf8_next_fast(v_fst_64_, v___x_72_);
lean_inc(v_fst_64_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v_fst_64_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
v___x_83_ = 117;
v___x_84_ = lean_uint32_dec_eq(v___x_80_, v___x_83_);
if (v___x_84_ == 0)
{
lean_object* v___x_85_; lean_object* v___x_86_; 
lean_dec(v_fst_64_);
v___x_85_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__1));
v___x_86_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_82_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
return v___x_86_;
}
else
{
uint8_t v_decide_87_; 
v_decide_87_ = lean_nat_dec_eq(v___x_81_, v___x_66_);
if (v_decide_87_ == 0)
{
uint32_t v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint32_t v___x_172_; uint8_t v___x_173_; 
lean_dec_ref_known(v___x_82_, 2);
v___x_88_ = lean_string_utf8_get_fast(v_fst_64_, v___x_81_);
v___x_89_ = lean_string_utf8_next_fast(v_fst_64_, v___x_81_);
v___x_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_90_, 0, v_fst_64_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_172_ = 100;
v___x_173_ = lean_uint32_dec_eq(v___x_88_, v___x_172_);
if (v___x_173_ == 0)
{
uint32_t v___x_174_; uint8_t v___x_175_; 
v___x_174_ = 68;
v___x_175_ = lean_uint32_dec_eq(v___x_88_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_176_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__1));
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v___x_90_);
lean_ctor_set(v___x_177_, 1, v___x_176_);
return v___x_177_;
}
else
{
goto v___jp_91_;
}
}
else
{
goto v___jp_91_;
}
v___jp_91_:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Json_Parser_hexChar(v___x_90_);
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v_pos_93_; lean_object* v_res_94_; lean_object* v___x_95_; 
v_pos_93_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_pos_93_);
v_res_94_ = lean_ctor_get(v___x_92_, 1);
lean_inc(v_res_94_);
lean_dec_ref_known(v___x_92_, 2);
v___x_95_ = l_Lean_Json_Parser_hexChar(v_pos_93_);
if (lean_ptr_tag(v___x_95_) == 0)
{
lean_object* v_pos_96_; lean_object* v_res_97_; lean_object* v___x_98_; 
v_pos_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_pos_96_);
v_res_97_ = lean_ctor_get(v___x_95_, 1);
lean_inc(v_res_97_);
lean_dec_ref_known(v___x_95_, 2);
v___x_98_ = l_Lean_Json_Parser_hexChar(v_pos_96_);
if (lean_ptr_tag(v___x_98_) == 0)
{
lean_object* v_pos_99_; lean_object* v_res_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_144_; 
v_pos_99_ = lean_ctor_get(v___x_98_, 0);
v_res_100_ = lean_ctor_get(v___x_98_, 1);
v_isSharedCheck_144_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_144_ == 0)
{
v___x_102_ = v___x_98_;
v_isShared_103_ = v_isSharedCheck_144_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_res_100_);
lean_inc(v_pos_99_);
lean_dec(v___x_98_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_144_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
uint16_t v___x_104_; uint16_t v___x_105_; uint16_t v___x_106_; uint16_t v___x_107_; uint16_t v___x_108_; uint16_t v___x_109_; uint16_t v___x_110_; uint16_t v___x_111_; uint16_t v___x_112_; uint16_t v___x_113_; uint8_t v___x_114_; 
v___x_104_ = 8;
v___x_105_ = lean_unbox(v_res_94_);
lean_dec(v_res_94_);
v___x_106_ = lean_uint16_shift_left(v___x_105_, v___x_104_);
v___x_107_ = 4;
v___x_108_ = lean_unbox(v_res_97_);
lean_dec(v_res_97_);
v___x_109_ = lean_uint16_shift_left(v___x_108_, v___x_107_);
v___x_110_ = lean_uint16_lor(v___x_106_, v___x_109_);
v___x_111_ = lean_unbox(v_res_100_);
lean_dec(v_res_100_);
v___x_112_ = lean_uint16_lor(v___x_110_, v___x_111_);
v___x_113_ = 3072;
v___x_114_ = lean_uint16_dec_lt(v___x_112_, v___x_113_);
if (v___x_114_ == 0)
{
uint32_t v___x_115_; uint32_t v___x_116_; uint32_t v___x_117_; uint32_t v___x_118_; uint32_t v___x_119_; uint32_t v___x_120_; uint32_t v___x_121_; uint32_t v___x_122_; uint32_t v___x_123_; uint32_t v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; uint8_t v___x_127_; 
v___x_115_ = lean_uint16_to_uint32(v_low_58_);
v___x_116_ = 1023;
v___x_117_ = lean_uint32_land(v___x_115_, v___x_116_);
v___x_118_ = 10;
v___x_119_ = lean_uint32_shift_left(v___x_117_, v___x_118_);
v___x_120_ = lean_uint16_to_uint32(v___x_112_);
v___x_121_ = lean_uint32_land(v___x_120_, v___x_116_);
v___x_122_ = lean_uint32_lor(v___x_119_, v___x_121_);
v___x_123_ = 65536;
v___x_124_ = lean_uint32_add(v___x_122_, v___x_123_);
v___x_125_ = lean_uint32_to_nat(v___x_124_);
v___x_126_ = lean_unsigned_to_nat(55296u);
v___x_127_ = lean_nat_dec_lt(v___x_125_, v___x_126_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(57343u);
v___x_129_ = lean_nat_dec_lt(v___x_128_, v___x_125_);
if (v___x_129_ == 0)
{
lean_dec(v___x_125_);
lean_del_object(v___x_102_);
v___y_61_ = v_pos_99_;
goto v___jp_60_;
}
else
{
lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_130_ = lean_unsigned_to_nat(1114112u);
v___x_131_ = lean_nat_dec_lt(v___x_125_, v___x_130_);
lean_dec(v___x_125_);
if (v___x_131_ == 0)
{
lean_del_object(v___x_102_);
v___y_61_ = v_pos_99_;
goto v___jp_60_;
}
else
{
lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_132_ = lean_box_uint32(v___x_124_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_132_);
v___x_134_ = v___x_102_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v_pos_99_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v___x_132_);
v___x_134_ = v_reuseFailAlloc_135_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
return v___x_134_;
}
}
}
}
else
{
lean_object* v___x_136_; lean_object* v___x_138_; 
lean_dec(v___x_125_);
v___x_136_ = lean_box_uint32(v___x_124_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_136_);
v___x_138_ = v___x_102_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_pos_99_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_136_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
else
{
lean_object* v___x_140_; lean_object* v___x_142_; 
v___x_140_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__1));
if (v_isShared_103_ == 0)
{
lean_ctor_set_tag(v___x_102_, 1);
lean_ctor_set(v___x_102_, 1, v___x_140_);
v___x_142_ = v___x_102_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v_pos_99_);
lean_ctor_set(v_reuseFailAlloc_143_, 1, v___x_140_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
}
}
else
{
lean_object* v_pos_145_; lean_object* v_err_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_153_; 
lean_dec(v_res_97_);
lean_dec(v_res_94_);
v_pos_145_ = lean_ctor_get(v___x_98_, 0);
v_err_146_ = lean_ctor_get(v___x_98_, 1);
v_isSharedCheck_153_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_153_ == 0)
{
v___x_148_ = v___x_98_;
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_err_146_);
lean_inc(v_pos_145_);
lean_dec(v___x_98_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_149_ == 0)
{
v___x_151_ = v___x_148_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_pos_145_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_err_146_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
return v___x_151_;
}
}
}
}
else
{
lean_object* v_pos_154_; lean_object* v_err_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_162_; 
lean_dec(v_res_94_);
v_pos_154_ = lean_ctor_get(v___x_95_, 0);
v_err_155_ = lean_ctor_get(v___x_95_, 1);
v_isSharedCheck_162_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_162_ == 0)
{
v___x_157_ = v___x_95_;
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_err_155_);
lean_inc(v_pos_154_);
lean_dec(v___x_95_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_160_; 
if (v_isShared_158_ == 0)
{
v___x_160_ = v___x_157_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_pos_154_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_err_155_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
}
else
{
lean_object* v_pos_163_; lean_object* v_err_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
v_pos_163_ = lean_ctor_get(v___x_92_, 0);
v_err_164_ = lean_ctor_get(v___x_92_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_92_);
if (v_isSharedCheck_171_ == 0)
{
v___x_166_ = v___x_92_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_err_164_);
lean_inc(v_pos_163_);
lean_dec(v___x_92_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_pos_163_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_err_164_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
}
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; 
lean_dec(v_fst_64_);
v___x_178_ = lean_box(0);
v___x_179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_82_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
return v___x_179_;
}
}
}
else
{
lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v_fst_64_);
v___x_180_ = lean_box(0);
v___x_181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_181_, 0, v_it_x27_74_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
return v___x_181_;
}
}
}
}
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_box(0);
v___x_187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_187_, 0, v_a_59_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
return v___x_187_;
}
v___jp_60_:
{
lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_62_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__1));
v___x_63_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_63_, 0, v___y_61_);
lean_ctor_set(v___x_63_, 1, v___x_62_);
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_finishSurrogatePair___boxed(lean_object* v_low_188_, lean_object* v_a_189_){
_start:
{
uint16_t v_low_boxed_190_; lean_object* v_res_191_; 
v_low_boxed_190_ = lean_unbox(v_low_188_);
v_res_191_ = l_Lean_Json_Parser_finishSurrogatePair(v_low_boxed_190_, v_a_189_);
return v_res_191_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_195_; lean_object* v___x_196_; 
v___x_195_ = 65533;
v___x_196_ = lean_box_uint32(v___x_195_);
return v___x_196_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__2(void){
_start:
{
uint32_t v___x_197_; lean_object* v___x_198_; 
v___x_197_ = 9;
v___x_198_ = lean_box_uint32(v___x_197_);
return v___x_198_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__3(void){
_start:
{
uint32_t v___x_199_; lean_object* v___x_200_; 
v___x_199_ = 13;
v___x_200_ = lean_box_uint32(v___x_199_);
return v___x_200_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__4(void){
_start:
{
uint32_t v___x_201_; lean_object* v___x_202_; 
v___x_201_ = 10;
v___x_202_ = lean_box_uint32(v___x_201_);
return v___x_202_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__5(void){
_start:
{
uint32_t v___x_203_; lean_object* v___x_204_; 
v___x_203_ = 12;
v___x_204_ = lean_box_uint32(v___x_203_);
return v___x_204_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__6(void){
_start:
{
uint32_t v___x_205_; lean_object* v___x_206_; 
v___x_205_ = 8;
v___x_206_ = lean_box_uint32(v___x_205_);
return v___x_206_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__7(void){
_start:
{
uint32_t v___x_207_; lean_object* v___x_208_; 
v___x_207_ = 47;
v___x_208_ = lean_box_uint32(v___x_207_);
return v___x_208_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__8(void){
_start:
{
uint32_t v___x_209_; lean_object* v___x_210_; 
v___x_209_ = 34;
v___x_210_ = lean_box_uint32(v___x_209_);
return v___x_210_;
}
}
static lean_object* _init_l_Lean_Json_Parser_escapedChar___boxed__const__9(void){
_start:
{
uint32_t v___x_211_; lean_object* v___x_212_; 
v___x_211_ = 92;
v___x_212_ = lean_box_uint32(v___x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_escapedChar(lean_object* v_a_213_){
_start:
{
lean_object* v_fst_214_; lean_object* v_snd_215_; lean_object* v___x_216_; uint8_t v_decide_217_; 
v_fst_214_ = lean_ctor_get(v_a_213_, 0);
v_snd_215_ = lean_ctor_get(v_a_213_, 1);
v___x_216_ = lean_string_utf8_byte_size(v_fst_214_);
v_decide_217_ = lean_nat_dec_eq(v_snd_215_, v___x_216_);
if (v_decide_217_ == 0)
{
lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_363_; 
lean_inc(v_snd_215_);
lean_inc(v_fst_214_);
v_isSharedCheck_363_ = !lean_is_exclusive(v_a_213_);
if (v_isSharedCheck_363_ == 0)
{
lean_object* v_unused_364_; lean_object* v_unused_365_; 
v_unused_364_ = lean_ctor_get(v_a_213_, 1);
lean_dec(v_unused_364_);
v_unused_365_ = lean_ctor_get(v_a_213_, 0);
lean_dec(v_unused_365_);
v___x_219_ = v_a_213_;
v_isShared_220_ = v_isSharedCheck_363_;
goto v_resetjp_218_;
}
else
{
lean_dec(v_a_213_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_363_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
uint32_t v_c_221_; lean_object* v___x_222_; lean_object* v_it_x27_224_; 
v_c_221_ = lean_string_utf8_get_fast(v_fst_214_, v_snd_215_);
v___x_222_ = lean_string_utf8_next_fast(v_fst_214_, v_snd_215_);
lean_dec(v_snd_215_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 1, v___x_222_);
v_it_x27_224_ = v___x_219_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_fst_214_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v___x_222_);
v_it_x27_224_ = v_reuseFailAlloc_362_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
uint32_t v___x_225_; uint8_t v___x_226_; 
v___x_225_ = 92;
v___x_226_ = lean_uint32_dec_eq(v_c_221_, v___x_225_);
if (v___x_226_ == 0)
{
uint32_t v___x_227_; uint8_t v___x_228_; 
v___x_227_ = 34;
v___x_228_ = lean_uint32_dec_eq(v_c_221_, v___x_227_);
if (v___x_228_ == 0)
{
uint32_t v___x_229_; uint8_t v___x_230_; 
v___x_229_ = 47;
v___x_230_ = lean_uint32_dec_eq(v_c_221_, v___x_229_);
if (v___x_230_ == 0)
{
uint32_t v___x_231_; uint8_t v___x_232_; 
v___x_231_ = 98;
v___x_232_ = lean_uint32_dec_eq(v_c_221_, v___x_231_);
if (v___x_232_ == 0)
{
uint32_t v___x_233_; uint8_t v___x_234_; 
v___x_233_ = 102;
v___x_234_ = lean_uint32_dec_eq(v_c_221_, v___x_233_);
if (v___x_234_ == 0)
{
uint32_t v___x_235_; uint8_t v___x_236_; 
v___x_235_ = 110;
v___x_236_ = lean_uint32_dec_eq(v_c_221_, v___x_235_);
if (v___x_236_ == 0)
{
uint32_t v___x_237_; uint8_t v___x_238_; 
v___x_237_ = 114;
v___x_238_ = lean_uint32_dec_eq(v_c_221_, v___x_237_);
if (v___x_238_ == 0)
{
uint32_t v___x_239_; uint8_t v___x_240_; 
v___x_239_ = 116;
v___x_240_ = lean_uint32_dec_eq(v_c_221_, v___x_239_);
if (v___x_240_ == 0)
{
uint32_t v___x_241_; uint8_t v___x_242_; 
v___x_241_ = 117;
v___x_242_ = lean_uint32_dec_eq(v_c_221_, v___x_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = ((lean_object*)(l_Lean_Json_Parser_escapedChar___closed__1));
v___x_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_244_, 0, v_it_x27_224_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
return v___x_244_;
}
else
{
lean_object* v___x_245_; 
v___x_245_ = l_Lean_Json_Parser_hexChar(v_it_x27_224_);
if (lean_ptr_tag(v___x_245_) == 0)
{
lean_object* v_pos_246_; lean_object* v_res_247_; lean_object* v___x_248_; 
v_pos_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_pos_246_);
v_res_247_ = lean_ctor_get(v___x_245_, 1);
lean_inc(v_res_247_);
lean_dec_ref_known(v___x_245_, 2);
v___x_248_ = l_Lean_Json_Parser_hexChar(v_pos_246_);
if (lean_ptr_tag(v___x_248_) == 0)
{
lean_object* v_pos_249_; lean_object* v_res_250_; lean_object* v___x_251_; 
v_pos_249_ = lean_ctor_get(v___x_248_, 0);
lean_inc(v_pos_249_);
v_res_250_ = lean_ctor_get(v___x_248_, 1);
lean_inc(v_res_250_);
lean_dec_ref_known(v___x_248_, 2);
v___x_251_ = l_Lean_Json_Parser_hexChar(v_pos_249_);
if (lean_ptr_tag(v___x_251_) == 0)
{
lean_object* v_pos_252_; lean_object* v_res_253_; lean_object* v___x_254_; 
v_pos_252_ = lean_ctor_get(v___x_251_, 0);
lean_inc(v_pos_252_);
v_res_253_ = lean_ctor_get(v___x_251_, 1);
lean_inc(v_res_253_);
lean_dec_ref_known(v___x_251_, 2);
v___x_254_ = l_Lean_Json_Parser_hexChar(v_pos_252_);
if (lean_ptr_tag(v___x_254_) == 0)
{
lean_object* v_pos_255_; lean_object* v_res_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_309_; 
v_pos_255_ = lean_ctor_get(v___x_254_, 0);
v_res_256_ = lean_ctor_get(v___x_254_, 1);
v_isSharedCheck_309_ = !lean_is_exclusive(v___x_254_);
if (v_isSharedCheck_309_ == 0)
{
v___x_258_ = v___x_254_;
v_isShared_259_ = v_isSharedCheck_309_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_res_256_);
lean_inc(v_pos_255_);
lean_dec(v___x_254_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_309_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
uint16_t v___x_260_; uint16_t v___x_261_; uint16_t v___x_262_; uint16_t v___x_263_; uint16_t v___x_264_; uint16_t v___x_265_; uint16_t v___x_266_; uint16_t v___x_267_; uint16_t v___x_268_; uint16_t v___x_269_; uint16_t v___x_270_; uint16_t v___x_271_; uint16_t v___x_272_; uint16_t v___x_273_; uint8_t v___x_274_; 
v___x_260_ = 12;
v___x_261_ = lean_unbox(v_res_247_);
lean_dec(v_res_247_);
v___x_262_ = lean_uint16_shift_left(v___x_261_, v___x_260_);
v___x_263_ = 8;
v___x_264_ = lean_unbox(v_res_250_);
lean_dec(v_res_250_);
v___x_265_ = lean_uint16_shift_left(v___x_264_, v___x_263_);
v___x_266_ = lean_uint16_lor(v___x_262_, v___x_265_);
v___x_267_ = 4;
v___x_268_ = lean_unbox(v_res_253_);
lean_dec(v_res_253_);
v___x_269_ = lean_uint16_shift_left(v___x_268_, v___x_267_);
v___x_270_ = lean_uint16_lor(v___x_266_, v___x_269_);
v___x_271_ = lean_unbox(v_res_256_);
lean_dec(v_res_256_);
v___x_272_ = lean_uint16_lor(v___x_270_, v___x_271_);
v___x_273_ = 55296;
v___x_274_ = lean_uint16_dec_lt(v___x_272_, v___x_273_);
if (v___x_274_ == 0)
{
uint16_t v___x_275_; uint8_t v___x_276_; 
v___x_275_ = 57344;
v___x_276_ = lean_uint16_dec_lt(v___x_272_, v___x_275_);
if (v___x_276_ == 0)
{
uint32_t v___x_277_; lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_277_ = lean_uint16_to_uint32(v___x_272_);
v___x_278_ = lean_box_uint32(v___x_277_);
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 1, v___x_278_);
v___x_280_ = v___x_258_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_pos_255_);
lean_ctor_set(v_reuseFailAlloc_281_, 1, v___x_278_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
else
{
uint16_t v___x_282_; uint8_t v___x_283_; 
v___x_282_ = 56320;
v___x_283_ = lean_uint16_dec_lt(v___x_272_, v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_286_; 
v___x_284_ = l_Lean_Json_Parser_escapedChar___boxed__const__1;
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 1, v___x_284_);
v___x_286_ = v___x_258_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_pos_255_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v___x_284_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
else
{
lean_object* v___x_288_; 
lean_del_object(v___x_258_);
lean_inc(v_pos_255_);
v___x_288_ = l_Lean_Json_Parser_finishSurrogatePair(v___x_272_, v_pos_255_);
if (lean_ptr_tag(v___x_288_) == 0)
{
lean_dec(v_pos_255_);
return v___x_288_;
}
else
{
lean_object* v_err_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_302_; 
v_err_289_ = lean_ctor_get(v___x_288_, 1);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_288_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; 
v_unused_303_ = lean_ctor_get(v___x_288_, 0);
lean_dec(v_unused_303_);
v___x_291_ = v___x_288_;
v_isShared_292_ = v_isSharedCheck_302_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_err_289_);
lean_dec(v___x_288_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_302_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v_snd_293_; uint8_t v_decide_294_; 
v_snd_293_ = lean_ctor_get(v_pos_255_, 1);
v_decide_294_ = lean_nat_dec_eq(v_snd_293_, v_snd_293_);
if (v_decide_294_ == 0)
{
lean_object* v___x_296_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 0, v_pos_255_);
v___x_296_ = v___x_291_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_pos_255_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_err_289_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_300_; 
lean_dec(v_err_289_);
v___x_298_ = l_Lean_Json_Parser_escapedChar___boxed__const__1;
if (v_isShared_292_ == 0)
{
lean_ctor_set_tag(v___x_291_, 0);
lean_ctor_set(v___x_291_, 1, v___x_298_);
lean_ctor_set(v___x_291_, 0, v_pos_255_);
v___x_300_ = v___x_291_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_pos_255_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
}
}
}
}
else
{
uint32_t v___x_304_; lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_304_ = lean_uint16_to_uint32(v___x_272_);
v___x_305_ = lean_box_uint32(v___x_304_);
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 1, v___x_305_);
v___x_307_ = v___x_258_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_pos_255_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v___x_305_);
v___x_307_ = v_reuseFailAlloc_308_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
return v___x_307_;
}
}
}
}
else
{
lean_object* v_pos_310_; lean_object* v_err_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_318_; 
lean_dec(v_res_253_);
lean_dec(v_res_250_);
lean_dec(v_res_247_);
v_pos_310_ = lean_ctor_get(v___x_254_, 0);
v_err_311_ = lean_ctor_get(v___x_254_, 1);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_254_);
if (v_isSharedCheck_318_ == 0)
{
v___x_313_ = v___x_254_;
v_isShared_314_ = v_isSharedCheck_318_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_err_311_);
lean_inc(v_pos_310_);
lean_dec(v___x_254_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_318_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_316_; 
if (v_isShared_314_ == 0)
{
v___x_316_ = v___x_313_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_pos_310_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_err_311_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
return v___x_316_;
}
}
}
}
else
{
lean_object* v_pos_319_; lean_object* v_err_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_327_; 
lean_dec(v_res_250_);
lean_dec(v_res_247_);
v_pos_319_ = lean_ctor_get(v___x_251_, 0);
v_err_320_ = lean_ctor_get(v___x_251_, 1);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_251_);
if (v_isSharedCheck_327_ == 0)
{
v___x_322_ = v___x_251_;
v_isShared_323_ = v_isSharedCheck_327_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_err_320_);
lean_inc(v_pos_319_);
lean_dec(v___x_251_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_327_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_323_ == 0)
{
v___x_325_ = v___x_322_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_pos_319_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_err_320_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
}
else
{
lean_object* v_pos_328_; lean_object* v_err_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_336_; 
lean_dec(v_res_247_);
v_pos_328_ = lean_ctor_get(v___x_248_, 0);
v_err_329_ = lean_ctor_get(v___x_248_, 1);
v_isSharedCheck_336_ = !lean_is_exclusive(v___x_248_);
if (v_isSharedCheck_336_ == 0)
{
v___x_331_ = v___x_248_;
v_isShared_332_ = v_isSharedCheck_336_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_err_329_);
lean_inc(v_pos_328_);
lean_dec(v___x_248_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_336_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_334_; 
if (v_isShared_332_ == 0)
{
v___x_334_ = v___x_331_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_pos_328_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_err_329_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
else
{
lean_object* v_pos_337_; lean_object* v_err_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_345_; 
v_pos_337_ = lean_ctor_get(v___x_245_, 0);
v_err_338_ = lean_ctor_get(v___x_245_, 1);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_345_ == 0)
{
v___x_340_ = v___x_245_;
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_err_338_);
lean_inc(v_pos_337_);
lean_dec(v___x_245_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_343_; 
if (v_isShared_341_ == 0)
{
v___x_343_ = v___x_340_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v_pos_337_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v_err_338_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
}
}
else
{
lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_346_ = l_Lean_Json_Parser_escapedChar___boxed__const__2;
v___x_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_347_, 0, v_it_x27_224_);
lean_ctor_set(v___x_347_, 1, v___x_346_);
return v___x_347_;
}
}
else
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = l_Lean_Json_Parser_escapedChar___boxed__const__3;
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v_it_x27_224_);
lean_ctor_set(v___x_349_, 1, v___x_348_);
return v___x_349_;
}
}
else
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = l_Lean_Json_Parser_escapedChar___boxed__const__4;
v___x_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_351_, 0, v_it_x27_224_);
lean_ctor_set(v___x_351_, 1, v___x_350_);
return v___x_351_;
}
}
else
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = l_Lean_Json_Parser_escapedChar___boxed__const__5;
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v_it_x27_224_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
return v___x_353_;
}
}
else
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = l_Lean_Json_Parser_escapedChar___boxed__const__6;
v___x_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_355_, 0, v_it_x27_224_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
return v___x_355_;
}
}
else
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = l_Lean_Json_Parser_escapedChar___boxed__const__7;
v___x_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_357_, 0, v_it_x27_224_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
return v___x_357_;
}
}
else
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = l_Lean_Json_Parser_escapedChar___boxed__const__8;
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v_it_x27_224_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
return v___x_359_;
}
}
else
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = l_Lean_Json_Parser_escapedChar___boxed__const__9;
v___x_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_361_, 0, v_it_x27_224_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
return v___x_361_;
}
}
}
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = lean_box(0);
v___x_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_367_, 0, v_a_213_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
return v___x_367_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_strCore(lean_object* v_acc_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_fst_373_; lean_object* v_snd_374_; lean_object* v___x_375_; uint8_t v_decide_376_; 
v_fst_373_ = lean_ctor_get(v_a_372_, 0);
v_snd_374_ = lean_ctor_get(v_a_372_, 1);
v___x_375_ = lean_string_utf8_byte_size(v_fst_373_);
v_decide_376_ = lean_nat_dec_eq(v_snd_374_, v___x_375_);
if (v_decide_376_ == 0)
{
lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_418_; 
lean_inc(v_snd_374_);
lean_inc(v_fst_373_);
v_isSharedCheck_418_ = !lean_is_exclusive(v_a_372_);
if (v_isSharedCheck_418_ == 0)
{
lean_object* v_unused_419_; lean_object* v_unused_420_; 
v_unused_419_ = lean_ctor_get(v_a_372_, 1);
lean_dec(v_unused_419_);
v_unused_420_ = lean_ctor_get(v_a_372_, 0);
lean_dec(v_unused_420_);
v___x_378_ = v_a_372_;
v_isShared_379_ = v_isSharedCheck_418_;
goto v_resetjp_377_;
}
else
{
lean_dec(v_a_372_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_418_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
uint32_t v___x_380_; uint32_t v___x_381_; uint8_t v___x_382_; 
v___x_380_ = lean_string_utf8_get_fast(v_fst_373_, v_snd_374_);
v___x_381_ = 34;
v___x_382_ = lean_uint32_dec_eq(v___x_380_, v___x_381_);
if (v___x_382_ == 0)
{
lean_object* v___x_383_; lean_object* v___x_385_; 
v___x_383_ = lean_string_utf8_next_fast(v_fst_373_, v_snd_374_);
lean_dec(v_snd_374_);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 1, v___x_383_);
v___x_385_ = v___x_378_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v_fst_373_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v___x_383_);
v___x_385_ = v_reuseFailAlloc_412_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
uint32_t v___x_389_; uint8_t v___x_390_; 
v___x_389_ = 92;
v___x_390_ = lean_uint32_dec_eq(v___x_380_, v___x_389_);
if (v___x_390_ == 0)
{
uint32_t v___x_391_; uint8_t v___x_392_; 
v___x_391_ = 32;
v___x_392_ = lean_uint32_dec_le(v___x_391_, v___x_380_);
if (v___x_392_ == 0)
{
lean_dec_ref(v_acc_371_);
goto v___jp_386_;
}
else
{
uint32_t v___x_393_; uint8_t v___x_394_; 
v___x_393_ = 1114111;
v___x_394_ = lean_uint32_dec_le(v___x_380_, v___x_393_);
if (v___x_394_ == 0)
{
lean_dec_ref(v_acc_371_);
goto v___jp_386_;
}
else
{
lean_object* v___x_395_; 
v___x_395_ = lean_string_push(v_acc_371_, v___x_380_);
v_acc_371_ = v___x_395_;
v_a_372_ = v___x_385_;
goto _start;
}
}
}
else
{
lean_object* v___x_397_; 
v___x_397_ = l_Lean_Json_Parser_escapedChar(v___x_385_);
if (lean_ptr_tag(v___x_397_) == 0)
{
lean_object* v_pos_398_; lean_object* v_res_399_; uint32_t v___x_400_; lean_object* v___x_401_; 
v_pos_398_ = lean_ctor_get(v___x_397_, 0);
lean_inc(v_pos_398_);
v_res_399_ = lean_ctor_get(v___x_397_, 1);
lean_inc(v_res_399_);
lean_dec_ref_known(v___x_397_, 2);
v___x_400_ = lean_unbox_uint32(v_res_399_);
lean_dec(v_res_399_);
v___x_401_ = lean_string_push(v_acc_371_, v___x_400_);
v_acc_371_ = v___x_401_;
v_a_372_ = v_pos_398_;
goto _start;
}
else
{
lean_object* v_pos_403_; lean_object* v_err_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_411_; 
lean_dec_ref(v_acc_371_);
v_pos_403_ = lean_ctor_get(v___x_397_, 0);
v_err_404_ = lean_ctor_get(v___x_397_, 1);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_397_);
if (v_isSharedCheck_411_ == 0)
{
v___x_406_ = v___x_397_;
v_isShared_407_ = v_isSharedCheck_411_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_err_404_);
lean_inc(v_pos_403_);
lean_dec(v___x_397_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_411_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v___x_409_; 
if (v_isShared_407_ == 0)
{
v___x_409_ = v___x_406_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_pos_403_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_err_404_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
}
v___jp_386_:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l_Lean_Json_Parser_strCore___closed__1));
v___x_388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_385_);
lean_ctor_set(v___x_388_, 1, v___x_387_);
return v___x_388_;
}
}
}
else
{
lean_object* v___x_413_; lean_object* v___x_415_; 
v___x_413_ = lean_string_utf8_next_fast(v_fst_373_, v_snd_374_);
lean_dec(v_snd_374_);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 1, v___x_413_);
v___x_415_ = v___x_378_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_fst_373_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v___x_413_);
v___x_415_ = v_reuseFailAlloc_417_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_416_; 
v___x_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
lean_ctor_set(v___x_416_, 1, v_acc_371_);
return v___x_416_;
}
}
}
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; 
lean_dec_ref(v_acc_371_);
v___x_421_ = lean_box(0);
v___x_422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_422_, 0, v_a_372_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
return v___x_422_;
}
}
}
LEAN_EXPORT size_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg(size_t v_size_423_, lean_object* v_s_424_, size_t v_a_425_){
_start:
{
uint8_t v___x_426_; 
v___x_426_ = lean_usize_dec_lt(v_a_425_, v_size_423_);
if (v___x_426_ == 0)
{
return v_a_425_;
}
else
{
uint8_t v___x_427_; uint8_t v___x_428_; uint8_t v___x_429_; 
v___x_427_ = lean_string_uget_byte_fast(v_s_424_, v_a_425_);
v___x_428_ = 34;
v___x_429_ = lean_uint8_dec_eq(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
uint8_t v___x_430_; uint8_t v___x_431_; 
v___x_430_ = 92;
v___x_431_ = lean_uint8_dec_eq(v___x_427_, v___x_430_);
if (v___x_431_ == 0)
{
uint8_t v___x_432_; uint8_t v___x_433_; 
v___x_432_ = 32;
v___x_433_ = lean_uint8_dec_lt(v___x_427_, v___x_432_);
if (v___x_433_ == 0)
{
size_t v___x_434_; size_t v___x_435_; 
v___x_434_ = ((size_t)1ULL);
v___x_435_ = lean_usize_add(v_a_425_, v___x_434_);
v_a_425_ = v___x_435_;
goto _start;
}
else
{
return v_a_425_;
}
}
else
{
return v_a_425_;
}
}
else
{
return v_a_425_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg___boxed(lean_object* v_size_437_, lean_object* v_s_438_, lean_object* v_a_439_){
_start:
{
size_t v_size_boxed_440_; size_t v_a_boxed_441_; size_t v_res_442_; lean_object* v_r_443_; 
v_size_boxed_440_ = lean_unbox_usize(v_size_437_);
lean_dec(v_size_437_);
v_a_boxed_441_ = lean_unbox_usize(v_a_439_);
lean_dec(v_a_439_);
v_res_442_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg(v_size_boxed_440_, v_s_438_, v_a_boxed_441_);
lean_dec_ref(v_s_438_);
v_r_443_ = lean_box_usize(v_res_442_);
return v_r_443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(lean_object* v_s_444_, lean_object* v_start_445_){
_start:
{
lean_object* v___x_446_; size_t v_size_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_446_ = lean_string_utf8_byte_size(v_s_444_);
v_size_447_ = lean_usize_of_nat(v___x_446_);
v___x_448_ = lean_usize_to_nat(v_size_447_);
v___x_449_ = lean_nat_dec_eq(v___x_448_, v___x_446_);
lean_dec(v___x_448_);
if (v___x_449_ == 0)
{
lean_inc(v_start_445_);
return v_start_445_;
}
else
{
size_t v_i_450_; size_t v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v_i_450_ = lean_usize_of_nat(v_start_445_);
v___x_451_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg(v_size_447_, v_s_444_, v_i_450_);
v___x_452_ = lean_usize_to_nat(v___x_451_);
v___x_453_ = lean_string_is_valid_pos(v_s_444_, v___x_452_);
if (v___x_453_ == 0)
{
lean_dec(v___x_452_);
lean_inc(v_start_445_);
return v_start_445_;
}
else
{
return v___x_452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd___boxed(lean_object* v_s_454_, lean_object* v_start_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(v_s_454_, v_start_455_);
lean_dec(v_start_455_);
lean_dec_ref(v_s_454_);
return v_res_456_;
}
}
LEAN_EXPORT size_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0(size_t v_size_457_, lean_object* v_s_458_, lean_object* v_inst_459_, size_t v_a_460_){
_start:
{
size_t v___x_461_; 
v___x_461_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___redArg(v_size_457_, v_s_458_, v_a_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0___boxed(lean_object* v_size_462_, lean_object* v_s_463_, lean_object* v_inst_464_, lean_object* v_a_465_){
_start:
{
size_t v_size_boxed_466_; size_t v_a_boxed_467_; size_t v_res_468_; lean_object* v_r_469_; 
v_size_boxed_466_ = lean_unbox_usize(v_size_462_);
lean_dec(v_size_462_);
v_a_boxed_467_ = lean_unbox_usize(v_a_465_);
lean_dec(v_a_465_);
v_res_468_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd_spec__0(v_size_boxed_466_, v_s_463_, v_inst_464_, v_a_boxed_467_);
lean_dec_ref(v_s_463_);
v_r_469_ = lean_box_usize(v_res_468_);
return v_r_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_str(lean_object* v_it_470_){
_start:
{
lean_object* v_fst_471_; lean_object* v_snd_472_; lean_object* v_stop_473_; uint8_t v_decide_474_; 
v_fst_471_ = lean_ctor_get(v_it_470_, 0);
v_snd_472_ = lean_ctor_get(v_it_470_, 1);
v_stop_473_ = l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(v_fst_471_, v_snd_472_);
v_decide_474_ = lean_nat_dec_eq(v_stop_473_, v_snd_472_);
if (v_decide_474_ == 0)
{
lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_483_; 
lean_inc(v_snd_472_);
lean_inc(v_fst_471_);
v_isSharedCheck_483_ = !lean_is_exclusive(v_it_470_);
if (v_isSharedCheck_483_ == 0)
{
lean_object* v_unused_484_; lean_object* v_unused_485_; 
v_unused_484_ = lean_ctor_get(v_it_470_, 1);
lean_dec(v_unused_484_);
v_unused_485_ = lean_ctor_get(v_it_470_, 0);
lean_dec(v_unused_485_);
v___x_476_ = v_it_470_;
v_isShared_477_ = v_isSharedCheck_483_;
goto v_resetjp_475_;
}
else
{
lean_dec(v_it_470_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_483_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_478_; lean_object* v___x_480_; 
v___x_478_ = lean_string_utf8_extract_fast(v_fst_471_, v_snd_472_, v_stop_473_);
lean_dec(v_snd_472_);
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 1, v_stop_473_);
v___x_480_ = v___x_476_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_fst_471_);
lean_ctor_set(v_reuseFailAlloc_482_, 1, v_stop_473_);
v___x_480_ = v_reuseFailAlloc_482_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
lean_object* v___x_481_; 
v___x_481_ = l_Lean_Json_Parser_strCore(v___x_478_, v___x_480_);
return v___x_481_;
}
}
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; 
lean_dec(v_stop_473_);
v___x_486_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__0));
v___x_487_ = l_Lean_Json_Parser_strCore(v___x_486_, v_it_470_);
return v___x_487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natCore(lean_object* v_acc_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_fst_490_; lean_object* v_snd_491_; lean_object* v___x_492_; uint8_t v_decide_493_; 
v_fst_490_ = lean_ctor_get(v_a_489_, 0);
v_snd_491_ = lean_ctor_get(v_a_489_, 1);
v___x_492_ = lean_string_utf8_byte_size(v_fst_490_);
v_decide_493_ = lean_nat_dec_eq(v_snd_491_, v___x_492_);
if (v_decide_493_ == 0)
{
uint32_t v___x_494_; uint32_t v___x_495_; uint8_t v___x_496_; 
v___x_494_ = lean_string_utf8_get_fast(v_fst_490_, v_snd_491_);
v___x_495_ = 48;
v___x_496_ = lean_uint32_dec_le(v___x_495_, v___x_494_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; 
v___x_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_497_, 0, v_a_489_);
lean_ctor_set(v___x_497_, 1, v_acc_488_);
return v___x_497_;
}
else
{
uint32_t v___x_498_; uint8_t v___x_499_; 
v___x_498_ = 57;
v___x_499_ = lean_uint32_dec_le(v___x_494_, v___x_498_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; 
v___x_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_500_, 0, v_a_489_);
lean_ctor_set(v___x_500_, 1, v_acc_488_);
return v___x_500_;
}
else
{
lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_514_; 
lean_inc(v_snd_491_);
lean_inc(v_fst_490_);
v_isSharedCheck_514_ = !lean_is_exclusive(v_a_489_);
if (v_isSharedCheck_514_ == 0)
{
lean_object* v_unused_515_; lean_object* v_unused_516_; 
v_unused_515_ = lean_ctor_get(v_a_489_, 1);
lean_dec(v_unused_515_);
v_unused_516_ = lean_ctor_get(v_a_489_, 0);
lean_dec(v_unused_516_);
v___x_502_ = v_a_489_;
v_isShared_503_ = v_isSharedCheck_514_;
goto v_resetjp_501_;
}
else
{
lean_dec(v_a_489_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_514_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_504_; lean_object* v___x_506_; 
v___x_504_ = lean_string_utf8_next_fast(v_fst_490_, v_snd_491_);
lean_dec(v_snd_491_);
if (v_isShared_503_ == 0)
{
lean_ctor_set(v___x_502_, 1, v___x_504_);
v___x_506_ = v___x_502_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_fst_490_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v___x_504_);
v___x_506_ = v_reuseFailAlloc_513_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
lean_object* v___x_507_; lean_object* v___x_508_; uint32_t v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_507_ = lean_unsigned_to_nat(10u);
v___x_508_ = lean_nat_mul(v___x_507_, v_acc_488_);
lean_dec(v_acc_488_);
v___x_509_ = lean_uint32_sub(v___x_494_, v___x_495_);
v___x_510_ = lean_uint32_to_nat(v___x_509_);
v___x_511_ = lean_nat_add(v___x_508_, v___x_510_);
lean_dec(v___x_510_);
lean_dec(v___x_508_);
v_acc_488_ = v___x_511_;
v_a_489_ = v___x_506_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_517_; 
v___x_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_517_, 0, v_a_489_);
lean_ctor_set(v___x_517_, 1, v_acc_488_);
return v___x_517_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natCoreNumDigits(lean_object* v_acc_518_, lean_object* v_digits_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_fst_524_; lean_object* v_snd_525_; lean_object* v___x_526_; uint8_t v_decide_527_; 
v_fst_524_ = lean_ctor_get(v_a_520_, 0);
v_snd_525_ = lean_ctor_get(v_a_520_, 1);
v___x_526_ = lean_string_utf8_byte_size(v_fst_524_);
v_decide_527_ = lean_nat_dec_eq(v_snd_525_, v___x_526_);
if (v_decide_527_ == 0)
{
uint32_t v___x_528_; uint32_t v___x_529_; uint8_t v___x_530_; 
v___x_528_ = lean_string_utf8_get_fast(v_fst_524_, v_snd_525_);
v___x_529_ = 48;
v___x_530_ = lean_uint32_dec_le(v___x_529_, v___x_528_);
if (v___x_530_ == 0)
{
goto v___jp_521_;
}
else
{
uint32_t v___x_531_; uint8_t v___x_532_; 
v___x_531_ = 57;
v___x_532_ = lean_uint32_dec_le(v___x_528_, v___x_531_);
if (v___x_532_ == 0)
{
goto v___jp_521_;
}
else
{
lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_548_; 
lean_inc(v_snd_525_);
lean_inc(v_fst_524_);
v_isSharedCheck_548_ = !lean_is_exclusive(v_a_520_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; lean_object* v_unused_550_; 
v_unused_549_ = lean_ctor_get(v_a_520_, 1);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_a_520_, 0);
lean_dec(v_unused_550_);
v___x_534_ = v_a_520_;
v_isShared_535_ = v_isSharedCheck_548_;
goto v_resetjp_533_;
}
else
{
lean_dec(v_a_520_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_548_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = lean_string_utf8_next_fast(v_fst_524_, v_snd_525_);
lean_dec(v_snd_525_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 1, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_fst_524_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v___x_536_);
v___x_538_ = v_reuseFailAlloc_547_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_539_; lean_object* v___x_540_; uint32_t v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_539_ = lean_unsigned_to_nat(10u);
v___x_540_ = lean_nat_mul(v___x_539_, v_acc_518_);
lean_dec(v_acc_518_);
v___x_541_ = lean_uint32_sub(v___x_528_, v___x_529_);
v___x_542_ = lean_uint32_to_nat(v___x_541_);
v___x_543_ = lean_nat_add(v___x_540_, v___x_542_);
lean_dec(v___x_542_);
lean_dec(v___x_540_);
v___x_544_ = lean_unsigned_to_nat(1u);
v___x_545_ = lean_nat_add(v_digits_519_, v___x_544_);
lean_dec(v_digits_519_);
v_acc_518_ = v___x_543_;
v_digits_519_ = v___x_545_;
v_a_520_ = v___x_538_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v_acc_518_);
lean_ctor_set(v___x_551_, 1, v_digits_519_);
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v_a_520_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
return v___x_552_;
}
v___jp_521_:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v_acc_518_);
lean_ctor_set(v___x_522_, 1, v_digits_519_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v_a_520_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
return v___x_523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead___redArg(lean_object* v_desc_554_, lean_object* v_inst_555_, lean_object* v_a_556_){
_start:
{
lean_object* v_fst_557_; lean_object* v_snd_558_; lean_object* v___x_559_; uint8_t v_decide_560_; 
v_fst_557_ = lean_ctor_get(v_a_556_, 0);
v_snd_558_ = lean_ctor_get(v_a_556_, 1);
v___x_559_ = lean_string_utf8_byte_size(v_fst_557_);
v_decide_560_ = lean_nat_dec_eq(v_snd_558_, v___x_559_);
if (v_decide_560_ == 0)
{
uint32_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_561_ = lean_string_utf8_get_fast(v_fst_557_, v_snd_558_);
v___x_562_ = lean_box_uint32(v___x_561_);
v___x_563_ = lean_apply_1(v_inst_555_, v___x_562_);
v___x_564_ = lean_unbox(v___x_563_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_565_ = ((lean_object*)(l_Lean_Json_Parser_lookahead___redArg___closed__0));
v___x_566_ = lean_string_append(v___x_565_, v_desc_554_);
v___x_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_567_, 0, v___x_566_);
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v_a_556_);
lean_ctor_set(v___x_568_, 1, v___x_567_);
return v___x_568_;
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_569_ = lean_box(0);
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v_a_556_);
lean_ctor_set(v___x_570_, 1, v___x_569_);
return v___x_570_;
}
}
else
{
lean_object* v___x_571_; lean_object* v___x_572_; 
lean_dec_ref(v_inst_555_);
v___x_571_ = lean_box(0);
v___x_572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_572_, 0, v_a_556_);
lean_ctor_set(v___x_572_, 1, v___x_571_);
return v___x_572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead___redArg___boxed(lean_object* v_desc_573_, lean_object* v_inst_574_, lean_object* v_a_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Lean_Json_Parser_lookahead___redArg(v_desc_573_, v_inst_574_, v_a_575_);
lean_dec_ref(v_desc_573_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead(lean_object* v_p_577_, lean_object* v_desc_578_, lean_object* v_inst_579_, lean_object* v_a_580_){
_start:
{
lean_object* v_fst_581_; lean_object* v_snd_582_; lean_object* v___x_583_; uint8_t v_decide_584_; 
v_fst_581_ = lean_ctor_get(v_a_580_, 0);
v_snd_582_ = lean_ctor_get(v_a_580_, 1);
v___x_583_ = lean_string_utf8_byte_size(v_fst_581_);
v_decide_584_ = lean_nat_dec_eq(v_snd_582_, v___x_583_);
if (v_decide_584_ == 0)
{
uint32_t v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_585_ = lean_string_utf8_get_fast(v_fst_581_, v_snd_582_);
v___x_586_ = lean_box_uint32(v___x_585_);
v___x_587_ = lean_apply_1(v_inst_579_, v___x_586_);
v___x_588_ = lean_unbox(v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_589_ = ((lean_object*)(l_Lean_Json_Parser_lookahead___redArg___closed__0));
v___x_590_ = lean_string_append(v___x_589_, v_desc_578_);
v___x_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
v___x_592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_592_, 0, v_a_580_);
lean_ctor_set(v___x_592_, 1, v___x_591_);
return v___x_592_;
}
else
{
lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_593_ = lean_box(0);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v_a_580_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
return v___x_594_;
}
}
else
{
lean_object* v___x_595_; lean_object* v___x_596_; 
lean_dec_ref(v_inst_579_);
v___x_595_ = lean_box(0);
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v_a_580_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
return v___x_596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_lookahead___boxed(lean_object* v_p_597_, lean_object* v_desc_598_, lean_object* v_inst_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lean_Json_Parser_lookahead(v_p_597_, v_desc_598_, v_inst_599_, v_a_600_);
lean_dec_ref(v_desc_598_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natNonZero(lean_object* v_a_605_){
_start:
{
lean_object* v_fst_609_; lean_object* v_snd_610_; lean_object* v___x_611_; uint8_t v_decide_612_; 
v_fst_609_ = lean_ctor_get(v_a_605_, 0);
v_snd_610_ = lean_ctor_get(v_a_605_, 1);
v___x_611_ = lean_string_utf8_byte_size(v_fst_609_);
v_decide_612_ = lean_nat_dec_eq(v_snd_610_, v___x_611_);
if (v_decide_612_ == 0)
{
uint32_t v___x_613_; uint32_t v___x_614_; uint8_t v___x_615_; 
v___x_613_ = lean_string_utf8_get_fast(v_fst_609_, v_snd_610_);
v___x_614_ = 49;
v___x_615_ = lean_uint32_dec_le(v___x_614_, v___x_613_);
if (v___x_615_ == 0)
{
goto v___jp_606_;
}
else
{
uint32_t v___x_616_; uint8_t v___x_617_; 
v___x_616_ = 57;
v___x_617_ = lean_uint32_dec_le(v___x_613_, v___x_616_);
if (v___x_617_ == 0)
{
goto v___jp_606_;
}
else
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = lean_unsigned_to_nat(0u);
v___x_619_ = l_Lean_Json_Parser_natCore(v___x_618_, v_a_605_);
return v___x_619_;
}
}
}
else
{
lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_620_ = lean_box(0);
v___x_621_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_621_, 0, v_a_605_);
lean_ctor_set(v___x_621_, 1, v___x_620_);
return v___x_621_;
}
v___jp_606_:
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = ((lean_object*)(l_Lean_Json_Parser_natNonZero___closed__1));
v___x_608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_608_, 0, v_a_605_);
lean_ctor_set(v___x_608_, 1, v___x_607_);
return v___x_608_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natNumDigits(lean_object* v_a_625_){
_start:
{
lean_object* v_fst_629_; lean_object* v_snd_630_; lean_object* v___x_631_; uint8_t v_decide_632_; 
v_fst_629_ = lean_ctor_get(v_a_625_, 0);
v_snd_630_ = lean_ctor_get(v_a_625_, 1);
v___x_631_ = lean_string_utf8_byte_size(v_fst_629_);
v_decide_632_ = lean_nat_dec_eq(v_snd_630_, v___x_631_);
if (v_decide_632_ == 0)
{
uint32_t v___x_633_; uint32_t v___x_634_; uint8_t v___x_635_; 
v___x_633_ = lean_string_utf8_get_fast(v_fst_629_, v_snd_630_);
v___x_634_ = 48;
v___x_635_ = lean_uint32_dec_le(v___x_634_, v___x_633_);
if (v___x_635_ == 0)
{
goto v___jp_626_;
}
else
{
uint32_t v___x_636_; uint8_t v___x_637_; 
v___x_636_ = 57;
v___x_637_ = lean_uint32_dec_le(v___x_633_, v___x_636_);
if (v___x_637_ == 0)
{
goto v___jp_626_;
}
else
{
lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_638_ = lean_unsigned_to_nat(0u);
v___x_639_ = l_Lean_Json_Parser_natCoreNumDigits(v___x_638_, v___x_638_, v_a_625_);
return v___x_639_;
}
}
}
else
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = lean_box(0);
v___x_641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_641_, 0, v_a_625_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
return v___x_641_;
}
v___jp_626_:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = ((lean_object*)(l_Lean_Json_Parser_natNumDigits___closed__1));
v___x_628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_628_, 0, v_a_625_);
lean_ctor_set(v___x_628_, 1, v___x_627_);
return v___x_628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_natMaybeZero(lean_object* v_a_645_){
_start:
{
lean_object* v_fst_649_; lean_object* v_snd_650_; lean_object* v___x_651_; uint8_t v_decide_652_; 
v_fst_649_ = lean_ctor_get(v_a_645_, 0);
v_snd_650_ = lean_ctor_get(v_a_645_, 1);
v___x_651_ = lean_string_utf8_byte_size(v_fst_649_);
v_decide_652_ = lean_nat_dec_eq(v_snd_650_, v___x_651_);
if (v_decide_652_ == 0)
{
uint32_t v___x_653_; uint32_t v___x_654_; uint8_t v___x_655_; 
v___x_653_ = lean_string_utf8_get_fast(v_fst_649_, v_snd_650_);
v___x_654_ = 48;
v___x_655_ = lean_uint32_dec_le(v___x_654_, v___x_653_);
if (v___x_655_ == 0)
{
goto v___jp_646_;
}
else
{
uint32_t v___x_656_; uint8_t v___x_657_; 
v___x_656_ = 57;
v___x_657_ = lean_uint32_dec_le(v___x_653_, v___x_656_);
if (v___x_657_ == 0)
{
goto v___jp_646_;
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_658_ = lean_unsigned_to_nat(0u);
v___x_659_ = l_Lean_Json_Parser_natCore(v___x_658_, v_a_645_);
return v___x_659_;
}
}
}
else
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = lean_box(0);
v___x_661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_661_, 0, v_a_645_);
lean_ctor_set(v___x_661_, 1, v___x_660_);
return v___x_661_;
}
v___jp_646_:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = ((lean_object*)(l_Lean_Json_Parser_natMaybeZero___closed__1));
v___x_648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_648_, 0, v_a_645_);
lean_ctor_set(v___x_648_, 1, v___x_647_);
return v___x_648_;
}
}
}
static lean_object* _init_l_Lean_Json_Parser_numSign___closed__0(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = lean_unsigned_to_nat(1u);
v___x_663_ = lean_nat_to_int(v___x_662_);
return v___x_663_;
}
}
static lean_object* _init_l_Lean_Json_Parser_numSign___closed__1(void){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__0, &l_Lean_Json_Parser_numSign___closed__0_once, _init_l_Lean_Json_Parser_numSign___closed__0);
v___x_665_ = lean_int_neg(v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_numSign(lean_object* v_a_666_){
_start:
{
lean_object* v_fst_667_; lean_object* v_snd_668_; lean_object* v___x_669_; uint8_t v_decide_670_; 
v_fst_667_ = lean_ctor_get(v_a_666_, 0);
v_snd_668_ = lean_ctor_get(v_a_666_, 1);
v___x_669_ = lean_string_utf8_byte_size(v_fst_667_);
v_decide_670_ = lean_nat_dec_eq(v_snd_668_, v___x_669_);
if (v_decide_670_ == 0)
{
uint32_t v___x_671_; uint32_t v___x_672_; uint8_t v___x_673_; 
v___x_671_ = lean_string_utf8_get_fast(v_fst_667_, v_snd_668_);
v___x_672_ = 45;
v___x_673_ = lean_uint32_dec_eq(v___x_671_, v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__0, &l_Lean_Json_Parser_numSign___closed__0_once, _init_l_Lean_Json_Parser_numSign___closed__0);
v___x_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_675_, 0, v_a_666_);
lean_ctor_set(v___x_675_, 1, v___x_674_);
return v___x_675_;
}
else
{
lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_685_; 
lean_inc(v_snd_668_);
lean_inc(v_fst_667_);
v_isSharedCheck_685_ = !lean_is_exclusive(v_a_666_);
if (v_isSharedCheck_685_ == 0)
{
lean_object* v_unused_686_; lean_object* v_unused_687_; 
v_unused_686_ = lean_ctor_get(v_a_666_, 1);
lean_dec(v_unused_686_);
v_unused_687_ = lean_ctor_get(v_a_666_, 0);
lean_dec(v_unused_687_);
v___x_677_ = v_a_666_;
v_isShared_678_ = v_isSharedCheck_685_;
goto v_resetjp_676_;
}
else
{
lean_dec(v_a_666_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_685_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_679_; lean_object* v___x_681_; 
v___x_679_ = lean_string_utf8_next_fast(v_fst_667_, v_snd_668_);
lean_dec(v_snd_668_);
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_679_);
v___x_681_ = v___x_677_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_fst_667_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v___x_679_);
v___x_681_ = v_reuseFailAlloc_684_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_682_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__1, &l_Lean_Json_Parser_numSign___closed__1_once, _init_l_Lean_Json_Parser_numSign___closed__1);
v___x_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_683_, 0, v___x_681_);
lean_ctor_set(v___x_683_, 1, v___x_682_);
return v___x_683_;
}
}
}
}
else
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = lean_box(0);
v___x_689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_689_, 0, v_a_666_);
lean_ctor_set(v___x_689_, 1, v___x_688_);
return v___x_689_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_nat(lean_object* v_a_690_){
_start:
{
lean_object* v_fst_694_; lean_object* v_snd_695_; lean_object* v___x_696_; uint8_t v_decide_697_; 
v_fst_694_ = lean_ctor_get(v_a_690_, 0);
v_snd_695_ = lean_ctor_get(v_a_690_, 1);
v___x_696_ = lean_string_utf8_byte_size(v_fst_694_);
v_decide_697_ = lean_nat_dec_eq(v_snd_695_, v___x_696_);
if (v_decide_697_ == 0)
{
uint32_t v___x_698_; uint32_t v___x_699_; uint8_t v___x_700_; 
v___x_698_ = lean_string_utf8_get_fast(v_fst_694_, v_snd_695_);
v___x_699_ = 48;
v___x_700_ = lean_uint32_dec_eq(v___x_698_, v___x_699_);
if (v___x_700_ == 0)
{
uint32_t v___x_701_; uint8_t v___x_702_; 
v___x_701_ = 49;
v___x_702_ = lean_uint32_dec_le(v___x_701_, v___x_698_);
if (v___x_702_ == 0)
{
goto v___jp_691_;
}
else
{
uint32_t v___x_703_; uint8_t v___x_704_; 
v___x_703_ = 57;
v___x_704_ = lean_uint32_dec_le(v___x_698_, v___x_703_);
if (v___x_704_ == 0)
{
goto v___jp_691_;
}
else
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = l_Lean_Json_Parser_natCore(v___x_705_, v_a_690_);
return v___x_706_;
}
}
}
else
{
lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_716_; 
lean_inc(v_snd_695_);
lean_inc(v_fst_694_);
v_isSharedCheck_716_ = !lean_is_exclusive(v_a_690_);
if (v_isSharedCheck_716_ == 0)
{
lean_object* v_unused_717_; lean_object* v_unused_718_; 
v_unused_717_ = lean_ctor_get(v_a_690_, 1);
lean_dec(v_unused_717_);
v_unused_718_ = lean_ctor_get(v_a_690_, 0);
lean_dec(v_unused_718_);
v___x_708_ = v_a_690_;
v_isShared_709_ = v_isSharedCheck_716_;
goto v_resetjp_707_;
}
else
{
lean_dec(v_a_690_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_716_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_710_; lean_object* v___x_712_; 
v___x_710_ = lean_string_utf8_next_fast(v_fst_694_, v_snd_695_);
lean_dec(v_snd_695_);
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 1, v___x_710_);
v___x_712_ = v___x_708_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_fst_694_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v___x_710_);
v___x_712_ = v_reuseFailAlloc_715_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_713_ = lean_unsigned_to_nat(0u);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_712_);
lean_ctor_set(v___x_714_, 1, v___x_713_);
return v___x_714_;
}
}
}
}
else
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_box(0);
v___x_720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_720_, 0, v_a_690_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
return v___x_720_;
}
v___jp_691_:
{
lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_692_ = ((lean_object*)(l_Lean_Json_Parser_natNonZero___closed__1));
v___x_693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_693_, 0, v_a_690_);
lean_ctor_set(v___x_693_, 1, v___x_692_);
return v___x_693_;
}
}
}
static lean_object* _init_l_Lean_Json_Parser_numWithDecimals___closed__0(void){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_721_ = l_System_Platform_numBits;
v___x_722_ = lean_unsigned_to_nat(2u);
v___x_723_ = lean_nat_pow(v___x_722_, v___x_721_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_numWithDecimals(lean_object* v_a_727_){
_start:
{
lean_object* v___y_729_; lean_object* v___y_733_; lean_object* v_pos_734_; lean_object* v_fst_735_; lean_object* v_snd_736_; lean_object* v_res_737_; lean_object* v___y_805_; lean_object* v_pos_809_; lean_object* v_fst_810_; lean_object* v_snd_811_; lean_object* v_res_812_; lean_object* v_fst_842_; lean_object* v_snd_843_; lean_object* v___x_844_; uint8_t v_decide_845_; 
v_fst_842_ = lean_ctor_get(v_a_727_, 0);
v_snd_843_ = lean_ctor_get(v_a_727_, 1);
v___x_844_ = lean_string_utf8_byte_size(v_fst_842_);
v_decide_845_ = lean_nat_dec_eq(v_snd_843_, v___x_844_);
if (v_decide_845_ == 0)
{
uint32_t v___x_846_; uint32_t v___x_847_; uint8_t v___x_848_; 
lean_inc(v_snd_843_);
lean_inc(v_fst_842_);
v___x_846_ = lean_string_utf8_get_fast(v_fst_842_, v_snd_843_);
v___x_847_ = 45;
v___x_848_ = lean_uint32_dec_eq(v___x_846_, v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; 
v___x_849_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__0, &l_Lean_Json_Parser_numSign___closed__0_once, _init_l_Lean_Json_Parser_numSign___closed__0);
v_pos_809_ = v_a_727_;
v_fst_810_ = v_fst_842_;
v_snd_811_ = v_snd_843_;
v_res_812_ = v___x_849_;
goto v___jp_808_;
}
else
{
lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_858_; 
v_isSharedCheck_858_ = !lean_is_exclusive(v_a_727_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; lean_object* v_unused_860_; 
v_unused_859_ = lean_ctor_get(v_a_727_, 1);
lean_dec(v_unused_859_);
v_unused_860_ = lean_ctor_get(v_a_727_, 0);
lean_dec(v_unused_860_);
v___x_851_ = v_a_727_;
v_isShared_852_ = v_isSharedCheck_858_;
goto v_resetjp_850_;
}
else
{
lean_dec(v_a_727_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_858_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_853_ = lean_string_utf8_next_fast(v_fst_842_, v_snd_843_);
lean_dec(v_snd_843_);
lean_inc(v_fst_842_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 1, v___x_853_);
v___x_855_ = v___x_851_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_fst_842_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_853_);
v___x_855_ = v_reuseFailAlloc_857_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; 
v___x_856_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__1, &l_Lean_Json_Parser_numSign___closed__1_once, _init_l_Lean_Json_Parser_numSign___closed__1);
v_pos_809_ = v___x_855_;
v_fst_810_ = v_fst_842_;
v_snd_811_ = v___x_853_;
v_res_812_ = v___x_856_;
goto v___jp_808_;
}
}
}
}
else
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_box(0);
v___x_862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_862_, 0, v_a_727_);
lean_ctor_set(v___x_862_, 1, v___x_861_);
return v___x_862_;
}
v___jp_728_:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = ((lean_object*)(l_Lean_Json_Parser_natNumDigits___closed__1));
v___x_731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_731_, 0, v___y_729_);
lean_ctor_set(v___x_731_, 1, v___x_730_);
return v___x_731_;
}
v___jp_732_:
{
lean_object* v___x_738_; uint8_t v_decide_739_; 
v___x_738_ = lean_string_utf8_byte_size(v_fst_735_);
v_decide_739_ = lean_nat_dec_eq(v_snd_736_, v___x_738_);
if (v_decide_739_ == 0)
{
uint32_t v___x_740_; uint32_t v___x_741_; uint8_t v___x_742_; 
v___x_740_ = lean_string_utf8_get_fast(v_fst_735_, v_snd_736_);
v___x_741_ = 46;
v___x_742_ = lean_uint32_dec_eq(v___x_740_, v___x_741_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
lean_dec(v_snd_736_);
lean_dec(v_fst_735_);
v___x_743_ = lean_nat_to_int(v_res_737_);
v___x_744_ = lean_int_mul(v___y_733_, v___x_743_);
lean_dec(v___x_743_);
v___x_745_ = l_Lean_JsonNumber_fromInt(v___x_744_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v_pos_734_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
return v___x_746_;
}
else
{
lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v_decide_749_; 
lean_dec_ref(v_pos_734_);
v___x_747_ = lean_string_utf8_next_fast(v_fst_735_, v_snd_736_);
lean_dec(v_snd_736_);
lean_inc(v_fst_735_);
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v_fst_735_);
lean_ctor_set(v___x_748_, 1, v___x_747_);
v_decide_749_ = lean_nat_dec_eq(v___x_747_, v___x_738_);
if (v_decide_749_ == 0)
{
uint32_t v___x_750_; uint32_t v___x_751_; uint8_t v___x_752_; 
v___x_750_ = lean_string_utf8_get_fast(v_fst_735_, v___x_747_);
lean_dec(v_fst_735_);
v___x_751_ = 48;
v___x_752_ = lean_uint32_dec_le(v___x_751_, v___x_750_);
if (v___x_752_ == 0)
{
lean_dec(v_res_737_);
v___y_729_ = v___x_748_;
goto v___jp_728_;
}
else
{
uint32_t v___x_753_; uint8_t v___x_754_; 
v___x_753_ = 57;
v___x_754_ = lean_uint32_dec_le(v___x_750_, v___x_753_);
if (v___x_754_ == 0)
{
lean_dec(v_res_737_);
v___y_729_ = v___x_748_;
goto v___jp_728_;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = lean_unsigned_to_nat(0u);
v___x_756_ = l_Lean_Json_Parser_natCoreNumDigits(v___x_755_, v___x_755_, v___x_748_);
if (lean_ptr_tag(v___x_756_) == 0)
{
lean_object* v_res_757_; lean_object* v_pos_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_788_; 
v_res_757_ = lean_ctor_get(v___x_756_, 1);
v_pos_758_ = lean_ctor_get(v___x_756_, 0);
v_isSharedCheck_788_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_788_ == 0)
{
v___x_760_ = v___x_756_;
v_isShared_761_ = v_isSharedCheck_788_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_res_757_);
lean_inc(v_pos_758_);
lean_dec(v___x_756_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_788_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v_fst_762_; lean_object* v_snd_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_787_; 
v_fst_762_ = lean_ctor_get(v_res_757_, 0);
v_snd_763_ = lean_ctor_get(v_res_757_, 1);
v_isSharedCheck_787_ = !lean_is_exclusive(v_res_757_);
if (v_isSharedCheck_787_ == 0)
{
v___x_765_ = v_res_757_;
v_isShared_766_ = v_isSharedCheck_787_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_snd_763_);
lean_inc(v_fst_762_);
lean_dec(v_res_757_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_787_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; uint8_t v___x_768_; 
v___x_767_ = lean_obj_once(&l_Lean_Json_Parser_numWithDecimals___closed__0, &l_Lean_Json_Parser_numWithDecimals___closed__0_once, _init_l_Lean_Json_Parser_numWithDecimals___closed__0);
v___x_768_ = lean_nat_dec_lt(v___x_767_, v_snd_763_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_778_; 
v___x_769_ = lean_nat_to_int(v_res_737_);
v___x_770_ = lean_unsigned_to_nat(10u);
v___x_771_ = lean_nat_pow(v___x_770_, v_snd_763_);
v___x_772_ = lean_nat_to_int(v___x_771_);
v___x_773_ = lean_int_mul(v___x_769_, v___x_772_);
lean_dec(v___x_772_);
lean_dec(v___x_769_);
v___x_774_ = lean_nat_to_int(v_fst_762_);
v___x_775_ = lean_int_add(v___x_773_, v___x_774_);
lean_dec(v___x_774_);
lean_dec(v___x_773_);
v___x_776_ = lean_int_mul(v___y_733_, v___x_775_);
lean_dec(v___x_775_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v___x_776_);
v___x_778_ = v___x_765_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_snd_763_);
v___x_778_ = v_reuseFailAlloc_782_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___x_780_; 
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 1, v___x_778_);
v___x_780_ = v___x_760_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_pos_758_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v___x_778_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
else
{
lean_object* v___x_783_; lean_object* v___x_785_; 
lean_del_object(v___x_765_);
lean_dec(v_snd_763_);
lean_dec(v_fst_762_);
lean_dec(v_res_737_);
v___x_783_ = ((lean_object*)(l_Lean_Json_Parser_numWithDecimals___closed__2));
if (v_isShared_761_ == 0)
{
lean_ctor_set_tag(v___x_760_, 1);
lean_ctor_set(v___x_760_, 1, v___x_783_);
v___x_785_ = v___x_760_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v_pos_758_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v___x_783_);
v___x_785_ = v_reuseFailAlloc_786_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
return v___x_785_;
}
}
}
}
}
else
{
lean_object* v_pos_789_; lean_object* v_err_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_797_; 
lean_dec(v_res_737_);
v_pos_789_ = lean_ctor_get(v___x_756_, 0);
v_err_790_ = lean_ctor_get(v___x_756_, 1);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_797_ == 0)
{
v___x_792_ = v___x_756_;
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_err_790_);
lean_inc(v_pos_789_);
lean_dec(v___x_756_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_795_; 
if (v_isShared_793_ == 0)
{
v___x_795_ = v___x_792_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_pos_789_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_err_790_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
}
}
}
else
{
lean_object* v___x_798_; lean_object* v___x_799_; 
lean_dec(v_res_737_);
lean_dec(v_fst_735_);
v___x_798_ = lean_box(0);
v___x_799_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_748_);
lean_ctor_set(v___x_799_, 1, v___x_798_);
return v___x_799_;
}
}
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v_snd_736_);
lean_dec(v_fst_735_);
v___x_800_ = lean_nat_to_int(v_res_737_);
v___x_801_ = lean_int_mul(v___y_733_, v___x_800_);
lean_dec(v___x_800_);
v___x_802_ = l_Lean_JsonNumber_fromInt(v___x_801_);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v_pos_734_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
return v___x_803_;
}
}
v___jp_804_:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = ((lean_object*)(l_Lean_Json_Parser_natNonZero___closed__1));
v___x_807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_807_, 0, v___y_805_);
lean_ctor_set(v___x_807_, 1, v___x_806_);
return v___x_807_;
}
v___jp_808_:
{
lean_object* v___x_813_; uint8_t v_decide_814_; 
v___x_813_ = lean_string_utf8_byte_size(v_fst_810_);
v_decide_814_ = lean_nat_dec_eq(v_snd_811_, v___x_813_);
if (v_decide_814_ == 0)
{
uint32_t v___x_815_; uint32_t v___x_816_; uint8_t v___x_817_; 
v___x_815_ = lean_string_utf8_get_fast(v_fst_810_, v_snd_811_);
v___x_816_ = 48;
v___x_817_ = lean_uint32_dec_eq(v___x_815_, v___x_816_);
if (v___x_817_ == 0)
{
uint32_t v___x_818_; uint8_t v___x_819_; 
lean_dec(v_snd_811_);
lean_dec(v_fst_810_);
v___x_818_ = 49;
v___x_819_ = lean_uint32_dec_le(v___x_818_, v___x_815_);
if (v___x_819_ == 0)
{
v___y_805_ = v_pos_809_;
goto v___jp_804_;
}
else
{
uint32_t v___x_820_; uint8_t v___x_821_; 
v___x_820_ = 57;
v___x_821_ = lean_uint32_dec_le(v___x_815_, v___x_820_);
if (v___x_821_ == 0)
{
v___y_805_ = v_pos_809_;
goto v___jp_804_;
}
else
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = lean_unsigned_to_nat(0u);
v___x_823_ = l_Lean_Json_Parser_natCore(v___x_822_, v_pos_809_);
if (lean_ptr_tag(v___x_823_) == 0)
{
lean_object* v_pos_824_; lean_object* v_res_825_; lean_object* v_fst_826_; lean_object* v_snd_827_; 
v_pos_824_ = lean_ctor_get(v___x_823_, 0);
lean_inc(v_pos_824_);
v_res_825_ = lean_ctor_get(v___x_823_, 1);
lean_inc(v_res_825_);
lean_dec_ref_known(v___x_823_, 2);
v_fst_826_ = lean_ctor_get(v_pos_824_, 0);
lean_inc(v_fst_826_);
v_snd_827_ = lean_ctor_get(v_pos_824_, 1);
lean_inc(v_snd_827_);
v___y_733_ = v_res_812_;
v_pos_734_ = v_pos_824_;
v_fst_735_ = v_fst_826_;
v_snd_736_ = v_snd_827_;
v_res_737_ = v_res_825_;
goto v___jp_732_;
}
else
{
lean_object* v_pos_828_; lean_object* v_err_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_836_; 
v_pos_828_ = lean_ctor_get(v___x_823_, 0);
v_err_829_ = lean_ctor_get(v___x_823_, 1);
v_isSharedCheck_836_ = !lean_is_exclusive(v___x_823_);
if (v_isSharedCheck_836_ == 0)
{
v___x_831_ = v___x_823_;
v_isShared_832_ = v_isSharedCheck_836_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_err_829_);
lean_inc(v_pos_828_);
lean_dec(v___x_823_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_836_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
lean_object* v___x_834_; 
if (v_isShared_832_ == 0)
{
v___x_834_ = v___x_831_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_pos_828_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_err_829_);
v___x_834_ = v_reuseFailAlloc_835_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
return v___x_834_;
}
}
}
}
}
}
else
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
lean_dec_ref(v_pos_809_);
v___x_837_ = lean_string_utf8_next_fast(v_fst_810_, v_snd_811_);
lean_dec(v_snd_811_);
lean_inc(v_fst_810_);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v_fst_810_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = lean_unsigned_to_nat(0u);
v___y_733_ = v_res_812_;
v_pos_734_ = v___x_838_;
v_fst_735_ = v_fst_810_;
v_snd_736_ = v___x_837_;
v_res_737_ = v___x_839_;
goto v___jp_732_;
}
}
else
{
lean_object* v___x_840_; lean_object* v___x_841_; 
lean_dec(v_snd_811_);
lean_dec(v_fst_810_);
v___x_840_ = lean_box(0);
v___x_841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_841_, 0, v_pos_809_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
return v___x_841_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_exponent(lean_object* v_value_866_, lean_object* v_a_867_){
_start:
{
lean_object* v___y_869_; lean_object* v___y_873_; lean_object* v___y_877_; lean_object* v_fst_878_; lean_object* v_snd_879_; lean_object* v_fst_916_; lean_object* v_snd_917_; lean_object* v___x_974_; uint8_t v_decide_975_; 
v_fst_916_ = lean_ctor_get(v_a_867_, 0);
v_snd_917_ = lean_ctor_get(v_a_867_, 1);
v___x_974_ = lean_string_utf8_byte_size(v_fst_916_);
v_decide_975_ = lean_nat_dec_eq(v_snd_917_, v___x_974_);
if (v_decide_975_ == 0)
{
uint32_t v___x_976_; uint32_t v___x_977_; uint8_t v___x_978_; 
v___x_976_ = lean_string_utf8_get_fast(v_fst_916_, v_snd_917_);
v___x_977_ = 101;
v___x_978_ = lean_uint32_dec_eq(v___x_976_, v___x_977_);
if (v___x_978_ == 0)
{
uint32_t v___x_979_; uint8_t v___x_980_; 
v___x_979_ = 69;
v___x_980_ = lean_uint32_dec_eq(v___x_976_, v___x_979_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; 
v___x_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_981_, 0, v_a_867_);
lean_ctor_set(v___x_981_, 1, v_value_866_);
return v___x_981_;
}
else
{
goto v___jp_918_;
}
}
else
{
goto v___jp_918_;
}
}
else
{
lean_object* v___x_982_; 
v___x_982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_982_, 0, v_a_867_);
lean_ctor_set(v___x_982_, 1, v_value_866_);
return v___x_982_;
}
v___jp_868_:
{
lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_870_ = ((lean_object*)(l_Lean_Json_Parser_natMaybeZero___closed__1));
v___x_871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_871_, 0, v___y_869_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
return v___x_871_;
}
v___jp_872_:
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = ((lean_object*)(l_Lean_Json_Parser_natMaybeZero___closed__1));
v___x_875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_875_, 0, v___y_873_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
return v___x_875_;
}
v___jp_876_:
{
lean_object* v___x_880_; uint8_t v_decide_881_; 
v___x_880_ = lean_string_utf8_byte_size(v_fst_878_);
v_decide_881_ = lean_nat_dec_eq(v_snd_879_, v___x_880_);
if (v_decide_881_ == 0)
{
uint32_t v___x_882_; uint32_t v___x_883_; uint8_t v___x_884_; 
v___x_882_ = lean_string_utf8_get_fast(v_fst_878_, v_snd_879_);
lean_dec(v_snd_879_);
lean_dec(v_fst_878_);
v___x_883_ = 48;
v___x_884_ = lean_uint32_dec_le(v___x_883_, v___x_882_);
if (v___x_884_ == 0)
{
lean_dec_ref(v_value_866_);
v___y_873_ = v___y_877_;
goto v___jp_872_;
}
else
{
uint32_t v___x_885_; uint8_t v___x_886_; 
v___x_885_ = 57;
v___x_886_ = lean_uint32_dec_le(v___x_882_, v___x_885_);
if (v___x_886_ == 0)
{
lean_dec_ref(v_value_866_);
v___y_873_ = v___y_877_;
goto v___jp_872_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = l_Lean_Json_Parser_natCore(v___x_887_, v___y_877_);
if (lean_ptr_tag(v___x_888_) == 0)
{
lean_object* v_pos_889_; lean_object* v_res_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_904_; 
v_pos_889_ = lean_ctor_get(v___x_888_, 0);
v_res_890_ = lean_ctor_get(v___x_888_, 1);
v_isSharedCheck_904_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_904_ == 0)
{
v___x_892_ = v___x_888_;
v_isShared_893_ = v_isSharedCheck_904_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_res_890_);
lean_inc(v_pos_889_);
lean_dec(v___x_888_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_904_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_894_; uint8_t v___x_895_; 
v___x_894_ = lean_unsigned_to_nat(100000u);
v___x_895_ = lean_nat_dec_lt(v___x_894_, v_res_890_);
if (v___x_895_ == 0)
{
lean_object* v___x_896_; lean_object* v___x_898_; 
v___x_896_ = l_Lean_JsonNumber_shiftl(v_value_866_, v_res_890_);
lean_dec(v_res_890_);
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 1, v___x_896_);
v___x_898_ = v___x_892_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_pos_889_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v___x_896_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
else
{
lean_object* v___x_900_; lean_object* v___x_902_; 
lean_dec(v_res_890_);
lean_dec_ref(v_value_866_);
v___x_900_ = ((lean_object*)(l_Lean_Json_Parser_exponent___closed__1));
if (v_isShared_893_ == 0)
{
lean_ctor_set_tag(v___x_892_, 1);
lean_ctor_set(v___x_892_, 1, v___x_900_);
v___x_902_ = v___x_892_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_pos_889_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
else
{
lean_object* v_pos_905_; lean_object* v_err_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_913_; 
lean_dec_ref(v_value_866_);
v_pos_905_ = lean_ctor_get(v___x_888_, 0);
v_err_906_ = lean_ctor_get(v___x_888_, 1);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_913_ == 0)
{
v___x_908_ = v___x_888_;
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_err_906_);
lean_inc(v_pos_905_);
lean_dec(v___x_888_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_911_; 
if (v_isShared_909_ == 0)
{
v___x_911_ = v___x_908_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_pos_905_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_err_906_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
}
}
}
else
{
lean_object* v___x_914_; lean_object* v___x_915_; 
lean_dec(v_snd_879_);
lean_dec(v_fst_878_);
lean_dec_ref(v_value_866_);
v___x_914_ = lean_box(0);
v___x_915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_915_, 0, v___y_877_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
return v___x_915_;
}
}
v___jp_918_:
{
lean_object* v___x_919_; uint8_t v_decide_920_; 
v___x_919_ = lean_string_utf8_byte_size(v_fst_916_);
v_decide_920_ = lean_nat_dec_eq(v_snd_917_, v___x_919_);
if (v_decide_920_ == 0)
{
lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_969_; 
lean_inc(v_snd_917_);
lean_inc(v_fst_916_);
v_isSharedCheck_969_ = !lean_is_exclusive(v_a_867_);
if (v_isSharedCheck_969_ == 0)
{
lean_object* v_unused_970_; lean_object* v_unused_971_; 
v_unused_970_ = lean_ctor_get(v_a_867_, 1);
lean_dec(v_unused_970_);
v_unused_971_ = lean_ctor_get(v_a_867_, 0);
lean_dec(v_unused_971_);
v___x_922_ = v_a_867_;
v_isShared_923_ = v_isSharedCheck_969_;
goto v_resetjp_921_;
}
else
{
lean_dec(v_a_867_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_969_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; lean_object* v___x_926_; 
v___x_924_ = lean_string_utf8_next_fast(v_fst_916_, v_snd_917_);
lean_dec(v_snd_917_);
lean_inc(v_fst_916_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 1, v___x_924_);
v___x_926_ = v___x_922_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_fst_916_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v___x_924_);
v___x_926_ = v_reuseFailAlloc_968_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
uint8_t v_decide_927_; 
v_decide_927_ = lean_nat_dec_eq(v___x_924_, v___x_919_);
if (v_decide_927_ == 0)
{
uint32_t v___x_928_; uint32_t v___x_929_; uint8_t v___x_930_; 
v___x_928_ = lean_string_utf8_get_fast(v_fst_916_, v___x_924_);
v___x_929_ = 45;
v___x_930_ = lean_uint32_dec_eq(v___x_928_, v___x_929_);
if (v___x_930_ == 0)
{
uint32_t v___x_931_; uint8_t v___x_932_; 
v___x_931_ = 43;
v___x_932_ = lean_uint32_dec_eq(v___x_928_, v___x_931_);
if (v___x_932_ == 0)
{
v___y_877_ = v___x_926_;
v_fst_878_ = v_fst_916_;
v_snd_879_ = v___x_924_;
goto v___jp_876_;
}
else
{
lean_object* v___x_933_; lean_object* v___x_934_; 
lean_dec_ref(v___x_926_);
v___x_933_ = lean_string_utf8_next_fast(v_fst_916_, v___x_924_);
lean_inc(v_fst_916_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v_fst_916_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___y_877_ = v___x_934_;
v_fst_878_ = v_fst_916_;
v_snd_879_ = v___x_933_;
goto v___jp_876_;
}
}
else
{
lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v_decide_937_; 
lean_dec_ref(v___x_926_);
v___x_935_ = lean_string_utf8_next_fast(v_fst_916_, v___x_924_);
lean_inc(v_fst_916_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v_fst_916_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v_decide_937_ = lean_nat_dec_eq(v___x_935_, v___x_919_);
if (v_decide_937_ == 0)
{
uint32_t v___x_938_; uint32_t v___x_939_; uint8_t v___x_940_; 
v___x_938_ = lean_string_utf8_get_fast(v_fst_916_, v___x_935_);
lean_dec(v_fst_916_);
v___x_939_ = 48;
v___x_940_ = lean_uint32_dec_le(v___x_939_, v___x_938_);
if (v___x_940_ == 0)
{
lean_dec_ref(v_value_866_);
v___y_869_ = v___x_936_;
goto v___jp_868_;
}
else
{
uint32_t v___x_941_; uint8_t v___x_942_; 
v___x_941_ = 57;
v___x_942_ = lean_uint32_dec_le(v___x_938_, v___x_941_);
if (v___x_942_ == 0)
{
lean_dec_ref(v_value_866_);
v___y_869_ = v___x_936_;
goto v___jp_868_;
}
else
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = lean_unsigned_to_nat(0u);
v___x_944_ = l_Lean_Json_Parser_natCore(v___x_943_, v___x_936_);
if (lean_ptr_tag(v___x_944_) == 0)
{
lean_object* v_pos_945_; lean_object* v_res_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_954_; 
v_pos_945_ = lean_ctor_get(v___x_944_, 0);
v_res_946_ = lean_ctor_get(v___x_944_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_954_ == 0)
{
v___x_948_ = v___x_944_;
v_isShared_949_ = v_isSharedCheck_954_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_res_946_);
lean_inc(v_pos_945_);
lean_dec(v___x_944_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_954_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_950_; lean_object* v___x_952_; 
v___x_950_ = l_Lean_JsonNumber_shiftr(v_value_866_, v_res_946_);
lean_dec(v_res_946_);
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 1, v___x_950_);
v___x_952_ = v___x_948_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_pos_945_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v___x_950_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
else
{
lean_object* v_pos_955_; lean_object* v_err_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_963_; 
lean_dec_ref(v_value_866_);
v_pos_955_ = lean_ctor_get(v___x_944_, 0);
v_err_956_ = lean_ctor_get(v___x_944_, 1);
v_isSharedCheck_963_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_963_ == 0)
{
v___x_958_ = v___x_944_;
v_isShared_959_ = v_isSharedCheck_963_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_err_956_);
lean_inc(v_pos_955_);
lean_dec(v___x_944_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_963_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_961_; 
if (v_isShared_959_ == 0)
{
v___x_961_ = v___x_958_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v_pos_955_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v_err_956_);
v___x_961_ = v_reuseFailAlloc_962_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
return v___x_961_;
}
}
}
}
}
}
else
{
lean_object* v___x_964_; lean_object* v___x_965_; 
lean_dec(v_fst_916_);
lean_dec_ref(v_value_866_);
v___x_964_ = lean_box(0);
v___x_965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_965_, 0, v___x_936_);
lean_ctor_set(v___x_965_, 1, v___x_964_);
return v___x_965_;
}
}
}
else
{
lean_object* v___x_966_; lean_object* v___x_967_; 
lean_dec(v_fst_916_);
lean_dec_ref(v_value_866_);
v___x_966_ = lean_box(0);
v___x_967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_926_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
return v___x_967_;
}
}
}
}
else
{
lean_object* v___x_972_; lean_object* v___x_973_; 
lean_dec_ref(v_value_866_);
v___x_972_ = lean_box(0);
v___x_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_973_, 0, v_a_867_);
lean_ctor_set(v___x_973_, 1, v___x_972_);
return v___x_973_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Json_Parser_num_spec__0(lean_object* v_a_983_){
_start:
{
lean_object* v___x_984_; 
v___x_984_ = lean_nat_to_int(v_a_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_num(lean_object* v_a_985_){
_start:
{
lean_object* v___y_987_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v_fst_993_; lean_object* v_snd_994_; lean_object* v___y_1032_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v_fst_1038_; lean_object* v_snd_1039_; lean_object* v___y_1088_; lean_object* v_pos_1089_; lean_object* v_fst_1090_; lean_object* v_snd_1091_; lean_object* v_res_1092_; lean_object* v___y_1101_; lean_object* v___y_1105_; lean_object* v_pos_1106_; lean_object* v_fst_1107_; lean_object* v_snd_1108_; lean_object* v_res_1109_; lean_object* v___y_1179_; lean_object* v_pos_1183_; lean_object* v_fst_1184_; lean_object* v_snd_1185_; lean_object* v_res_1186_; lean_object* v_fst_1216_; lean_object* v_snd_1217_; lean_object* v___x_1218_; uint8_t v_decide_1219_; 
v_fst_1216_ = lean_ctor_get(v_a_985_, 0);
v_snd_1217_ = lean_ctor_get(v_a_985_, 1);
v___x_1218_ = lean_string_utf8_byte_size(v_fst_1216_);
v_decide_1219_ = lean_nat_dec_eq(v_snd_1217_, v___x_1218_);
if (v_decide_1219_ == 0)
{
uint32_t v___x_1220_; uint32_t v___x_1221_; uint8_t v___x_1222_; 
lean_inc(v_snd_1217_);
lean_inc(v_fst_1216_);
v___x_1220_ = lean_string_utf8_get_fast(v_fst_1216_, v_snd_1217_);
v___x_1221_ = 45;
v___x_1222_ = lean_uint32_dec_eq(v___x_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__0, &l_Lean_Json_Parser_numSign___closed__0_once, _init_l_Lean_Json_Parser_numSign___closed__0);
v_pos_1183_ = v_a_985_;
v_fst_1184_ = v_fst_1216_;
v_snd_1185_ = v_snd_1217_;
v_res_1186_ = v___x_1223_;
goto v___jp_1182_;
}
else
{
lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1232_; 
v_isSharedCheck_1232_ = !lean_is_exclusive(v_a_985_);
if (v_isSharedCheck_1232_ == 0)
{
lean_object* v_unused_1233_; lean_object* v_unused_1234_; 
v_unused_1233_ = lean_ctor_get(v_a_985_, 1);
lean_dec(v_unused_1233_);
v_unused_1234_ = lean_ctor_get(v_a_985_, 0);
lean_dec(v_unused_1234_);
v___x_1225_ = v_a_985_;
v_isShared_1226_ = v_isSharedCheck_1232_;
goto v_resetjp_1224_;
}
else
{
lean_dec(v_a_985_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1232_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1227_; lean_object* v___x_1229_; 
v___x_1227_ = lean_string_utf8_next_fast(v_fst_1216_, v_snd_1217_);
lean_dec(v_snd_1217_);
lean_inc(v_fst_1216_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 1, v___x_1227_);
v___x_1229_ = v___x_1225_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_fst_1216_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v___x_1227_);
v___x_1229_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
lean_object* v___x_1230_; 
v___x_1230_ = lean_obj_once(&l_Lean_Json_Parser_numSign___closed__1, &l_Lean_Json_Parser_numSign___closed__1_once, _init_l_Lean_Json_Parser_numSign___closed__1);
v_pos_1183_ = v___x_1229_;
v_fst_1184_ = v_fst_1216_;
v_snd_1185_ = v___x_1227_;
v_res_1186_ = v___x_1230_;
goto v___jp_1182_;
}
}
}
}
else
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = lean_box(0);
v___x_1236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1236_, 0, v_a_985_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
return v___x_1236_;
}
v___jp_986_:
{
lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_988_ = ((lean_object*)(l_Lean_Json_Parser_natMaybeZero___closed__1));
v___x_989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_989_, 0, v___y_987_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
return v___x_989_;
}
v___jp_990_:
{
lean_object* v___x_995_; uint8_t v_decide_996_; 
v___x_995_ = lean_string_utf8_byte_size(v_fst_993_);
v_decide_996_ = lean_nat_dec_eq(v_snd_994_, v___x_995_);
if (v_decide_996_ == 0)
{
uint32_t v___x_997_; uint32_t v___x_998_; uint8_t v___x_999_; 
v___x_997_ = lean_string_utf8_get_fast(v_fst_993_, v_snd_994_);
lean_dec(v_snd_994_);
lean_dec(v_fst_993_);
v___x_998_ = 48;
v___x_999_ = lean_uint32_dec_le(v___x_998_, v___x_997_);
if (v___x_999_ == 0)
{
lean_dec_ref(v___y_991_);
v___y_987_ = v___y_992_;
goto v___jp_986_;
}
else
{
uint32_t v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = 57;
v___x_1001_ = lean_uint32_dec_le(v___x_997_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_dec_ref(v___y_991_);
v___y_987_ = v___y_992_;
goto v___jp_986_;
}
else
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = lean_unsigned_to_nat(0u);
v___x_1003_ = l_Lean_Json_Parser_natCore(v___x_1002_, v___y_992_);
if (lean_ptr_tag(v___x_1003_) == 0)
{
lean_object* v_pos_1004_; lean_object* v_res_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1019_; 
v_pos_1004_ = lean_ctor_get(v___x_1003_, 0);
v_res_1005_ = lean_ctor_get(v___x_1003_, 1);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_1003_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1007_ = v___x_1003_;
v_isShared_1008_ = v_isSharedCheck_1019_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_res_1005_);
lean_inc(v_pos_1004_);
lean_dec(v___x_1003_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1019_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1009_ = lean_unsigned_to_nat(100000u);
v___x_1010_ = lean_nat_dec_lt(v___x_1009_, v_res_1005_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1011_ = l_Lean_JsonNumber_shiftl(v___y_991_, v_res_1005_);
lean_dec(v_res_1005_);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 1, v___x_1011_);
v___x_1013_ = v___x_1007_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v_pos_1004_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1017_; 
lean_dec(v_res_1005_);
lean_dec_ref(v___y_991_);
v___x_1015_ = ((lean_object*)(l_Lean_Json_Parser_exponent___closed__1));
if (v_isShared_1008_ == 0)
{
lean_ctor_set_tag(v___x_1007_, 1);
lean_ctor_set(v___x_1007_, 1, v___x_1015_);
v___x_1017_ = v___x_1007_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_pos_1004_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
else
{
lean_object* v_pos_1020_; lean_object* v_err_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1028_; 
lean_dec_ref(v___y_991_);
v_pos_1020_ = lean_ctor_get(v___x_1003_, 0);
v_err_1021_ = lean_ctor_get(v___x_1003_, 1);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_1003_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1023_ = v___x_1003_;
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_err_1021_);
lean_inc(v_pos_1020_);
lean_dec(v___x_1003_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1026_; 
if (v_isShared_1024_ == 0)
{
v___x_1026_ = v___x_1023_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_pos_1020_);
lean_ctor_set(v_reuseFailAlloc_1027_, 1, v_err_1021_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
}
}
}
else
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
lean_dec(v_snd_994_);
lean_dec(v_fst_993_);
lean_dec_ref(v___y_991_);
v___x_1029_ = lean_box(0);
v___x_1030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___y_992_);
lean_ctor_set(v___x_1030_, 1, v___x_1029_);
return v___x_1030_;
}
}
v___jp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = ((lean_object*)(l_Lean_Json_Parser_natMaybeZero___closed__1));
v___x_1034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1034_, 0, v___y_1032_);
lean_ctor_set(v___x_1034_, 1, v___x_1033_);
return v___x_1034_;
}
v___jp_1035_:
{
lean_object* v___x_1040_; uint8_t v_decide_1041_; 
v___x_1040_ = lean_string_utf8_byte_size(v_fst_1038_);
v_decide_1041_ = lean_nat_dec_eq(v_snd_1039_, v___x_1040_);
if (v_decide_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v_decide_1044_; 
lean_dec_ref(v___y_1037_);
v___x_1042_ = lean_string_utf8_next_fast(v_fst_1038_, v_snd_1039_);
lean_dec(v_snd_1039_);
lean_inc(v_fst_1038_);
v___x_1043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1043_, 0, v_fst_1038_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
v_decide_1044_ = lean_nat_dec_eq(v___x_1042_, v___x_1040_);
if (v_decide_1044_ == 0)
{
uint32_t v___x_1045_; uint32_t v___x_1046_; uint8_t v___x_1047_; 
v___x_1045_ = lean_string_utf8_get_fast(v_fst_1038_, v___x_1042_);
v___x_1046_ = 45;
v___x_1047_ = lean_uint32_dec_eq(v___x_1045_, v___x_1046_);
if (v___x_1047_ == 0)
{
uint32_t v___x_1048_; uint8_t v___x_1049_; 
v___x_1048_ = 43;
v___x_1049_ = lean_uint32_dec_eq(v___x_1045_, v___x_1048_);
if (v___x_1049_ == 0)
{
v___y_991_ = v___y_1036_;
v___y_992_ = v___x_1043_;
v_fst_993_ = v_fst_1038_;
v_snd_994_ = v___x_1042_;
goto v___jp_990_;
}
else
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
lean_dec_ref_known(v___x_1043_, 2);
v___x_1050_ = lean_string_utf8_next_fast(v_fst_1038_, v___x_1042_);
lean_inc(v_fst_1038_);
v___x_1051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1051_, 0, v_fst_1038_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
v___y_991_ = v___y_1036_;
v___y_992_ = v___x_1051_;
v_fst_993_ = v_fst_1038_;
v_snd_994_ = v___x_1050_;
goto v___jp_990_;
}
}
else
{
lean_object* v___x_1052_; lean_object* v___x_1053_; uint8_t v_decide_1054_; 
lean_dec_ref_known(v___x_1043_, 2);
v___x_1052_ = lean_string_utf8_next_fast(v_fst_1038_, v___x_1042_);
lean_inc(v_fst_1038_);
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v_fst_1038_);
lean_ctor_set(v___x_1053_, 1, v___x_1052_);
v_decide_1054_ = lean_nat_dec_eq(v___x_1052_, v___x_1040_);
if (v_decide_1054_ == 0)
{
uint32_t v___x_1055_; uint32_t v___x_1056_; uint8_t v___x_1057_; 
v___x_1055_ = lean_string_utf8_get_fast(v_fst_1038_, v___x_1052_);
lean_dec(v_fst_1038_);
v___x_1056_ = 48;
v___x_1057_ = lean_uint32_dec_le(v___x_1056_, v___x_1055_);
if (v___x_1057_ == 0)
{
lean_dec_ref(v___y_1036_);
v___y_1032_ = v___x_1053_;
goto v___jp_1031_;
}
else
{
uint32_t v___x_1058_; uint8_t v___x_1059_; 
v___x_1058_ = 57;
v___x_1059_ = lean_uint32_dec_le(v___x_1055_, v___x_1058_);
if (v___x_1059_ == 0)
{
lean_dec_ref(v___y_1036_);
v___y_1032_ = v___x_1053_;
goto v___jp_1031_;
}
else
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = lean_unsigned_to_nat(0u);
v___x_1061_ = l_Lean_Json_Parser_natCore(v___x_1060_, v___x_1053_);
if (lean_ptr_tag(v___x_1061_) == 0)
{
lean_object* v_pos_1062_; lean_object* v_res_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1071_; 
v_pos_1062_ = lean_ctor_get(v___x_1061_, 0);
v_res_1063_ = lean_ctor_get(v___x_1061_, 1);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1065_ = v___x_1061_;
v_isShared_1066_ = v_isSharedCheck_1071_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_res_1063_);
lean_inc(v_pos_1062_);
lean_dec(v___x_1061_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1071_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v___x_1067_; lean_object* v___x_1069_; 
v___x_1067_ = l_Lean_JsonNumber_shiftr(v___y_1036_, v_res_1063_);
lean_dec(v_res_1063_);
if (v_isShared_1066_ == 0)
{
lean_ctor_set(v___x_1065_, 1, v___x_1067_);
v___x_1069_ = v___x_1065_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_pos_1062_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v___x_1067_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
}
else
{
lean_object* v_pos_1072_; lean_object* v_err_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
lean_dec_ref(v___y_1036_);
v_pos_1072_ = lean_ctor_get(v___x_1061_, 0);
v_err_1073_ = lean_ctor_get(v___x_1061_, 1);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1075_ = v___x_1061_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_err_1073_);
lean_inc(v_pos_1072_);
lean_dec(v___x_1061_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_pos_1072_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_err_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
}
}
}
else
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
lean_dec(v_fst_1038_);
lean_dec_ref(v___y_1036_);
v___x_1081_ = lean_box(0);
v___x_1082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1053_);
lean_ctor_set(v___x_1082_, 1, v___x_1081_);
return v___x_1082_;
}
}
}
else
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
lean_dec(v_fst_1038_);
lean_dec_ref(v___y_1036_);
v___x_1083_ = lean_box(0);
v___x_1084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1043_);
lean_ctor_set(v___x_1084_, 1, v___x_1083_);
return v___x_1084_;
}
}
else
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
lean_dec(v_snd_1039_);
lean_dec(v_fst_1038_);
lean_dec_ref(v___y_1036_);
v___x_1085_ = lean_box(0);
v___x_1086_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___y_1037_);
lean_ctor_set(v___x_1086_, 1, v___x_1085_);
return v___x_1086_;
}
}
v___jp_1087_:
{
lean_object* v___x_1093_; uint8_t v_decide_1094_; 
v___x_1093_ = lean_string_utf8_byte_size(v_fst_1090_);
v_decide_1094_ = lean_nat_dec_eq(v_snd_1091_, v___x_1093_);
if (v_decide_1094_ == 0)
{
uint32_t v___x_1095_; uint32_t v___x_1096_; uint8_t v___x_1097_; 
v___x_1095_ = lean_string_utf8_get_fast(v_fst_1090_, v_snd_1091_);
v___x_1096_ = 101;
v___x_1097_ = lean_uint32_dec_eq(v___x_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
uint32_t v___x_1098_; uint8_t v___x_1099_; 
v___x_1098_ = 69;
v___x_1099_ = lean_uint32_dec_eq(v___x_1095_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_dec_ref(v_res_1092_);
lean_dec(v_snd_1091_);
lean_dec(v_fst_1090_);
lean_dec_ref(v_pos_1089_);
return v___y_1088_;
}
else
{
lean_dec_ref(v___y_1088_);
v___y_1036_ = v_res_1092_;
v___y_1037_ = v_pos_1089_;
v_fst_1038_ = v_fst_1090_;
v_snd_1039_ = v_snd_1091_;
goto v___jp_1035_;
}
}
else
{
lean_dec_ref(v___y_1088_);
v___y_1036_ = v_res_1092_;
v___y_1037_ = v_pos_1089_;
v_fst_1038_ = v_fst_1090_;
v_snd_1039_ = v_snd_1091_;
goto v___jp_1035_;
}
}
else
{
lean_dec_ref(v_res_1092_);
lean_dec(v_snd_1091_);
lean_dec(v_fst_1090_);
lean_dec_ref(v_pos_1089_);
return v___y_1088_;
}
}
v___jp_1100_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1102_ = ((lean_object*)(l_Lean_Json_Parser_natNumDigits___closed__1));
v___x_1103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___y_1101_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
return v___x_1103_;
}
v___jp_1104_:
{
lean_object* v___x_1110_; uint8_t v_decide_1111_; 
v___x_1110_ = lean_string_utf8_byte_size(v_fst_1107_);
v_decide_1111_ = lean_nat_dec_eq(v_snd_1108_, v___x_1110_);
if (v_decide_1111_ == 0)
{
uint32_t v___x_1112_; uint32_t v___x_1113_; uint8_t v___x_1114_; 
v___x_1112_ = lean_string_utf8_get_fast(v_fst_1107_, v_snd_1108_);
v___x_1113_ = 46;
v___x_1114_ = lean_uint32_dec_eq(v___x_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1115_ = lean_nat_to_int(v_res_1109_);
v___x_1116_ = lean_int_mul(v___y_1105_, v___x_1115_);
lean_dec(v___x_1115_);
v___x_1117_ = l_Lean_JsonNumber_fromInt(v___x_1116_);
lean_inc_ref(v___x_1117_);
lean_inc_ref(v_pos_1106_);
v___x_1118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1118_, 0, v_pos_1106_);
lean_ctor_set(v___x_1118_, 1, v___x_1117_);
v___y_1088_ = v___x_1118_;
v_pos_1089_ = v_pos_1106_;
v_fst_1090_ = v_fst_1107_;
v_snd_1091_ = v_snd_1108_;
v_res_1092_ = v___x_1117_;
goto v___jp_1087_;
}
else
{
lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v_decide_1121_; 
lean_dec_ref(v_pos_1106_);
v___x_1119_ = lean_string_utf8_next_fast(v_fst_1107_, v_snd_1108_);
lean_dec(v_snd_1108_);
lean_inc(v_fst_1107_);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v_fst_1107_);
lean_ctor_set(v___x_1120_, 1, v___x_1119_);
v_decide_1121_ = lean_nat_dec_eq(v___x_1119_, v___x_1110_);
if (v_decide_1121_ == 0)
{
uint32_t v___x_1122_; uint32_t v___x_1123_; uint8_t v___x_1124_; 
v___x_1122_ = lean_string_utf8_get_fast(v_fst_1107_, v___x_1119_);
lean_dec(v_fst_1107_);
v___x_1123_ = 48;
v___x_1124_ = lean_uint32_dec_le(v___x_1123_, v___x_1122_);
if (v___x_1124_ == 0)
{
lean_dec(v_res_1109_);
v___y_1101_ = v___x_1120_;
goto v___jp_1100_;
}
else
{
uint32_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1125_ = 57;
v___x_1126_ = lean_uint32_dec_le(v___x_1122_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_dec(v_res_1109_);
v___y_1101_ = v___x_1120_;
goto v___jp_1100_;
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1127_ = lean_unsigned_to_nat(0u);
v___x_1128_ = l_Lean_Json_Parser_natCoreNumDigits(v___x_1127_, v___x_1127_, v___x_1120_);
if (lean_ptr_tag(v___x_1128_) == 0)
{
lean_object* v_res_1129_; lean_object* v_pos_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1162_; 
v_res_1129_ = lean_ctor_get(v___x_1128_, 1);
v_pos_1130_ = lean_ctor_get(v___x_1128_, 0);
v_isSharedCheck_1162_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1162_ == 0)
{
v___x_1132_ = v___x_1128_;
v_isShared_1133_ = v_isSharedCheck_1162_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_res_1129_);
lean_inc(v_pos_1130_);
lean_dec(v___x_1128_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1162_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v_fst_1134_; lean_object* v_snd_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1161_; 
v_fst_1134_ = lean_ctor_get(v_res_1129_, 0);
v_snd_1135_ = lean_ctor_get(v_res_1129_, 1);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_res_1129_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1137_ = v_res_1129_;
v_isShared_1138_ = v_isSharedCheck_1161_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_snd_1135_);
lean_inc(v_fst_1134_);
lean_dec(v_res_1129_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1161_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_obj_once(&l_Lean_Json_Parser_numWithDecimals___closed__0, &l_Lean_Json_Parser_numWithDecimals___closed__0_once, _init_l_Lean_Json_Parser_numWithDecimals___closed__0);
v___x_1140_ = lean_nat_dec_lt(v___x_1139_, v_snd_1135_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v_fst_1143_; lean_object* v_snd_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1152_; 
v___x_1141_ = lean_unsigned_to_nat(10u);
v___x_1142_ = lean_nat_pow(v___x_1141_, v_snd_1135_);
v_fst_1143_ = lean_ctor_get(v_pos_1130_, 0);
lean_inc(v_fst_1143_);
v_snd_1144_ = lean_ctor_get(v_pos_1130_, 1);
lean_inc(v_snd_1144_);
v___x_1145_ = lean_nat_to_int(v_res_1109_);
v___x_1146_ = lean_nat_to_int(v___x_1142_);
v___x_1147_ = lean_int_mul(v___x_1145_, v___x_1146_);
lean_dec(v___x_1146_);
lean_dec(v___x_1145_);
v___x_1148_ = lean_nat_to_int(v_fst_1134_);
v___x_1149_ = lean_int_add(v___x_1147_, v___x_1148_);
lean_dec(v___x_1148_);
lean_dec(v___x_1147_);
v___x_1150_ = lean_int_mul(v___y_1105_, v___x_1149_);
lean_dec(v___x_1149_);
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 0, v___x_1150_);
v___x_1152_ = v___x_1137_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1156_, 1, v_snd_1135_);
v___x_1152_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1154_; 
lean_inc_ref(v___x_1152_);
lean_inc(v_pos_1130_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 1, v___x_1152_);
v___x_1154_ = v___x_1132_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_pos_1130_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v___x_1152_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
v___y_1088_ = v___x_1154_;
v_pos_1089_ = v_pos_1130_;
v_fst_1090_ = v_fst_1143_;
v_snd_1091_ = v_snd_1144_;
v_res_1092_ = v___x_1152_;
goto v___jp_1087_;
}
}
}
else
{
lean_object* v___x_1157_; lean_object* v___x_1159_; 
lean_del_object(v___x_1137_);
lean_dec(v_snd_1135_);
lean_dec(v_fst_1134_);
lean_dec(v_res_1109_);
v___x_1157_ = ((lean_object*)(l_Lean_Json_Parser_numWithDecimals___closed__2));
if (v_isShared_1133_ == 0)
{
lean_ctor_set_tag(v___x_1132_, 1);
lean_ctor_set(v___x_1132_, 1, v___x_1157_);
v___x_1159_ = v___x_1132_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_pos_1130_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v___x_1157_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
}
else
{
lean_object* v_pos_1163_; lean_object* v_err_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
lean_dec(v_res_1109_);
v_pos_1163_ = lean_ctor_get(v___x_1128_, 0);
v_err_1164_ = lean_ctor_get(v___x_1128_, 1);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1166_ = v___x_1128_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_err_1164_);
lean_inc(v_pos_1163_);
lean_dec(v___x_1128_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_pos_1163_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_err_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
}
else
{
lean_object* v___x_1172_; lean_object* v___x_1173_; 
lean_dec(v_res_1109_);
lean_dec(v_fst_1107_);
v___x_1172_ = lean_box(0);
v___x_1173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1120_);
lean_ctor_set(v___x_1173_, 1, v___x_1172_);
return v___x_1173_;
}
}
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1174_ = lean_nat_to_int(v_res_1109_);
v___x_1175_ = lean_int_mul(v___y_1105_, v___x_1174_);
lean_dec(v___x_1174_);
v___x_1176_ = l_Lean_JsonNumber_fromInt(v___x_1175_);
lean_inc_ref(v___x_1176_);
lean_inc_ref(v_pos_1106_);
v___x_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1177_, 0, v_pos_1106_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
v___y_1088_ = v___x_1177_;
v_pos_1089_ = v_pos_1106_;
v_fst_1090_ = v_fst_1107_;
v_snd_1091_ = v_snd_1108_;
v_res_1092_ = v___x_1176_;
goto v___jp_1087_;
}
}
v___jp_1178_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = ((lean_object*)(l_Lean_Json_Parser_natNonZero___closed__1));
v___x_1181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___y_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
return v___x_1181_;
}
v___jp_1182_:
{
lean_object* v___x_1187_; uint8_t v_decide_1188_; 
v___x_1187_ = lean_string_utf8_byte_size(v_fst_1184_);
v_decide_1188_ = lean_nat_dec_eq(v_snd_1185_, v___x_1187_);
if (v_decide_1188_ == 0)
{
uint32_t v___x_1189_; uint32_t v___x_1190_; uint8_t v___x_1191_; 
v___x_1189_ = lean_string_utf8_get_fast(v_fst_1184_, v_snd_1185_);
v___x_1190_ = 48;
v___x_1191_ = lean_uint32_dec_eq(v___x_1189_, v___x_1190_);
if (v___x_1191_ == 0)
{
uint32_t v___x_1192_; uint8_t v___x_1193_; 
lean_dec(v_snd_1185_);
lean_dec(v_fst_1184_);
v___x_1192_ = 49;
v___x_1193_ = lean_uint32_dec_le(v___x_1192_, v___x_1189_);
if (v___x_1193_ == 0)
{
v___y_1179_ = v_pos_1183_;
goto v___jp_1178_;
}
else
{
uint32_t v___x_1194_; uint8_t v___x_1195_; 
v___x_1194_ = 57;
v___x_1195_ = lean_uint32_dec_le(v___x_1189_, v___x_1194_);
if (v___x_1195_ == 0)
{
v___y_1179_ = v_pos_1183_;
goto v___jp_1178_;
}
else
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1196_ = lean_unsigned_to_nat(0u);
v___x_1197_ = l_Lean_Json_Parser_natCore(v___x_1196_, v_pos_1183_);
if (lean_ptr_tag(v___x_1197_) == 0)
{
lean_object* v_pos_1198_; lean_object* v_res_1199_; lean_object* v_fst_1200_; lean_object* v_snd_1201_; 
v_pos_1198_ = lean_ctor_get(v___x_1197_, 0);
lean_inc(v_pos_1198_);
v_res_1199_ = lean_ctor_get(v___x_1197_, 1);
lean_inc(v_res_1199_);
lean_dec_ref_known(v___x_1197_, 2);
v_fst_1200_ = lean_ctor_get(v_pos_1198_, 0);
lean_inc(v_fst_1200_);
v_snd_1201_ = lean_ctor_get(v_pos_1198_, 1);
lean_inc(v_snd_1201_);
v___y_1105_ = v_res_1186_;
v_pos_1106_ = v_pos_1198_;
v_fst_1107_ = v_fst_1200_;
v_snd_1108_ = v_snd_1201_;
v_res_1109_ = v_res_1199_;
goto v___jp_1104_;
}
else
{
lean_object* v_pos_1202_; lean_object* v_err_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1210_; 
v_pos_1202_ = lean_ctor_get(v___x_1197_, 0);
v_err_1203_ = lean_ctor_get(v___x_1197_, 1);
v_isSharedCheck_1210_ = !lean_is_exclusive(v___x_1197_);
if (v_isSharedCheck_1210_ == 0)
{
v___x_1205_ = v___x_1197_;
v_isShared_1206_ = v_isSharedCheck_1210_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_err_1203_);
lean_inc(v_pos_1202_);
lean_dec(v___x_1197_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1210_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1208_; 
if (v_isShared_1206_ == 0)
{
v___x_1208_ = v___x_1205_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v_pos_1202_);
lean_ctor_set(v_reuseFailAlloc_1209_, 1, v_err_1203_);
v___x_1208_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
return v___x_1208_;
}
}
}
}
}
}
else
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
lean_dec_ref(v_pos_1183_);
v___x_1211_ = lean_string_utf8_next_fast(v_fst_1184_, v_snd_1185_);
lean_dec(v_snd_1185_);
lean_inc(v_fst_1184_);
v___x_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1212_, 0, v_fst_1184_);
lean_ctor_set(v___x_1212_, 1, v___x_1211_);
v___x_1213_ = lean_unsigned_to_nat(0u);
v___y_1105_ = v_res_1186_;
v_pos_1106_ = v___x_1212_;
v_fst_1107_ = v_fst_1184_;
v_snd_1108_ = v___x_1211_;
v_res_1109_ = v___x_1213_;
goto v___jp_1104_;
}
}
else
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_dec(v_snd_1185_);
lean_dec(v_fst_1184_);
v___x_1214_ = lean_box(0);
v___x_1215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1215_, 0, v_pos_1183_);
lean_ctor_set(v___x_1215_, 1, v___x_1214_);
return v___x_1215_;
}
}
}
}
static lean_object* _init_l_Lean_Json_Parser_maxDepth(void){
_start:
{
lean_object* v___x_1237_; 
v___x_1237_ = lean_unsigned_to_nat(10000u);
return v___x_1237_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg(lean_object* v_k_1238_, lean_object* v_t_1239_){
_start:
{
if (!lean_is_scalar(v_t_1239_))
{
lean_object* v_k_1240_; lean_object* v_l_1241_; lean_object* v_r_1242_; uint8_t v___x_1243_; 
v_k_1240_ = lean_ctor_get(v_t_1239_, 1);
v_l_1241_ = lean_ctor_get(v_t_1239_, 3);
v_r_1242_ = lean_ctor_get(v_t_1239_, 4);
v___x_1243_ = lean_string_compare(v_k_1238_, v_k_1240_);
switch(v___x_1243_)
{
case 0:
{
v_t_1239_ = v_l_1241_;
goto _start;
}
case 1:
{
uint8_t v___x_1245_; 
v___x_1245_ = 1;
return v___x_1245_;
}
case 2:
{
v_t_1239_ = v_r_1242_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1247_; 
v___x_1247_ = 0;
return v___x_1247_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg___boxed(lean_object* v_k_1248_, lean_object* v_t_1249_){
_start:
{
uint8_t v_res_1250_; lean_object* v_r_1251_; 
v_res_1250_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg(v_k_1248_, v_t_1249_);
lean_dec(v_t_1249_);
lean_dec_ref(v_k_1248_);
v_r_1251_ = lean_box(v_res_1250_);
return v_r_1251_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(lean_object* v_msg_1252_){
_start:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1253_ = lean_box(1);
v___x_1254_ = lean_panic_fn_borrowed(v___x_1253_, v_msg_1252_);
return v___x_1254_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1258_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__2));
v___x_1259_ = lean_unsigned_to_nat(35u);
v___x_1260_ = lean_unsigned_to_nat(182u);
v___x_1261_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__1));
v___x_1262_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0));
v___x_1263_ = l_mkPanicMessageWithDecl(v___x_1262_, v___x_1261_, v___x_1260_, v___x_1259_, v___x_1258_);
return v___x_1263_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1264_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__2));
v___x_1265_ = lean_unsigned_to_nat(21u);
v___x_1266_ = lean_unsigned_to_nat(183u);
v___x_1267_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__1));
v___x_1268_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0));
v___x_1269_ = l_mkPanicMessageWithDecl(v___x_1268_, v___x_1267_, v___x_1266_, v___x_1265_, v___x_1264_);
return v___x_1269_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1272_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__6));
v___x_1273_ = lean_unsigned_to_nat(35u);
v___x_1274_ = lean_unsigned_to_nat(276u);
v___x_1275_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__5));
v___x_1276_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0));
v___x_1277_ = l_mkPanicMessageWithDecl(v___x_1276_, v___x_1275_, v___x_1274_, v___x_1273_, v___x_1272_);
return v___x_1277_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__8(void){
_start:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1278_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__6));
v___x_1279_ = lean_unsigned_to_nat(21u);
v___x_1280_ = lean_unsigned_to_nat(277u);
v___x_1281_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__5));
v___x_1282_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__0));
v___x_1283_ = l_mkPanicMessageWithDecl(v___x_1282_, v___x_1281_, v___x_1280_, v___x_1279_, v___x_1278_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(lean_object* v_k_1284_, lean_object* v_v_1285_, lean_object* v_t_1286_){
_start:
{
if (!lean_is_scalar(v_t_1286_))
{
lean_object* v_size_1287_; lean_object* v_k_1288_; lean_object* v_v_1289_; lean_object* v_l_1290_; lean_object* v_r_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1629_; 
v_size_1287_ = lean_ctor_get(v_t_1286_, 0);
v_k_1288_ = lean_ctor_get(v_t_1286_, 1);
v_v_1289_ = lean_ctor_get(v_t_1286_, 2);
v_l_1290_ = lean_ctor_get(v_t_1286_, 3);
v_r_1291_ = lean_ctor_get(v_t_1286_, 4);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_t_1286_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1293_ = v_t_1286_;
v_isShared_1294_ = v_isSharedCheck_1629_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_r_1291_);
lean_inc(v_l_1290_);
lean_inc(v_v_1289_);
lean_inc(v_k_1288_);
lean_inc(v_size_1287_);
lean_dec(v_t_1286_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1629_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
uint8_t v___x_1295_; 
v___x_1295_ = lean_string_compare(v_k_1284_, v_k_1288_);
switch(v___x_1295_)
{
case 0:
{
lean_object* v___x_1296_; 
lean_dec(v_size_1287_);
v___x_1296_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(v_k_1284_, v_v_1285_, v_l_1290_);
if (!lean_is_scalar(v_r_1291_))
{
if (!lean_is_scalar(v___x_1296_))
{
lean_object* v_size_1297_; lean_object* v_size_1298_; lean_object* v_k_1299_; lean_object* v_v_1300_; lean_object* v_l_1301_; lean_object* v_r_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v_size_1297_ = lean_ctor_get(v_r_1291_, 0);
v_size_1298_ = lean_ctor_get(v___x_1296_, 0);
v_k_1299_ = lean_ctor_get(v___x_1296_, 1);
v_v_1300_ = lean_ctor_get(v___x_1296_, 2);
v_l_1301_ = lean_ctor_get(v___x_1296_, 3);
v_r_1302_ = lean_ctor_get(v___x_1296_, 4);
lean_inc(v_r_1302_);
v___x_1303_ = lean_unsigned_to_nat(3u);
v___x_1304_ = lean_nat_mul(v___x_1303_, v_size_1297_);
v___x_1305_ = lean_nat_dec_lt(v___x_1304_, v_size_1298_);
lean_dec(v___x_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1310_; 
lean_dec(v_r_1302_);
v___x_1306_ = lean_unsigned_to_nat(1u);
v___x_1307_ = lean_nat_add(v___x_1306_, v_size_1298_);
v___x_1308_ = lean_nat_add(v___x_1307_, v_size_1297_);
lean_dec(v___x_1307_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 3, v___x_1296_);
lean_ctor_set(v___x_1293_, 0, v___x_1308_);
v___x_1310_ = v___x_1293_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1308_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1311_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1311_, 3, v___x_1296_);
lean_ctor_set(v_reuseFailAlloc_1311_, 4, v_r_1291_);
v___x_1310_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
return v___x_1310_;
}
}
else
{
lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1374_; 
lean_inc(v_l_1301_);
lean_inc(v_v_1300_);
lean_inc(v_k_1299_);
lean_inc(v_size_1298_);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1374_ == 0)
{
lean_object* v_unused_1375_; lean_object* v_unused_1376_; lean_object* v_unused_1377_; lean_object* v_unused_1378_; lean_object* v_unused_1379_; 
v_unused_1375_ = lean_ctor_get(v___x_1296_, 4);
lean_dec(v_unused_1375_);
v_unused_1376_ = lean_ctor_get(v___x_1296_, 3);
lean_dec(v_unused_1376_);
v_unused_1377_ = lean_ctor_get(v___x_1296_, 2);
lean_dec(v_unused_1377_);
v_unused_1378_ = lean_ctor_get(v___x_1296_, 1);
lean_dec(v_unused_1378_);
v_unused_1379_ = lean_ctor_get(v___x_1296_, 0);
lean_dec(v_unused_1379_);
v___x_1313_ = v___x_1296_;
v_isShared_1314_ = v_isSharedCheck_1374_;
goto v_resetjp_1312_;
}
else
{
lean_dec(v___x_1296_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1374_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
if (!lean_is_scalar(v_l_1301_))
{
if (!lean_is_scalar(v_r_1302_))
{
lean_object* v_size_1315_; lean_object* v_size_1316_; lean_object* v_k_1317_; lean_object* v_v_1318_; lean_object* v_l_1319_; lean_object* v_r_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
v_size_1315_ = lean_ctor_get(v_l_1301_, 0);
v_size_1316_ = lean_ctor_get(v_r_1302_, 0);
v_k_1317_ = lean_ctor_get(v_r_1302_, 1);
v_v_1318_ = lean_ctor_get(v_r_1302_, 2);
v_l_1319_ = lean_ctor_get(v_r_1302_, 3);
v_r_1320_ = lean_ctor_get(v_r_1302_, 4);
v___x_1321_ = lean_unsigned_to_nat(2u);
v___x_1322_ = lean_nat_mul(v___x_1321_, v_size_1315_);
v___x_1323_ = lean_nat_dec_lt(v_size_1316_, v___x_1322_);
lean_dec(v___x_1322_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1353_; 
lean_inc(v_r_1320_);
lean_inc(v_l_1319_);
lean_inc(v_v_1318_);
lean_inc(v_k_1317_);
v_isSharedCheck_1353_ = !lean_is_exclusive(v_r_1302_);
if (v_isSharedCheck_1353_ == 0)
{
lean_object* v_unused_1354_; lean_object* v_unused_1355_; lean_object* v_unused_1356_; lean_object* v_unused_1357_; lean_object* v_unused_1358_; 
v_unused_1354_ = lean_ctor_get(v_r_1302_, 4);
lean_dec(v_unused_1354_);
v_unused_1355_ = lean_ctor_get(v_r_1302_, 3);
lean_dec(v_unused_1355_);
v_unused_1356_ = lean_ctor_get(v_r_1302_, 2);
lean_dec(v_unused_1356_);
v_unused_1357_ = lean_ctor_get(v_r_1302_, 1);
lean_dec(v_unused_1357_);
v_unused_1358_ = lean_ctor_get(v_r_1302_, 0);
lean_dec(v_unused_1358_);
v___x_1325_ = v_r_1302_;
v_isShared_1326_ = v_isSharedCheck_1353_;
goto v_resetjp_1324_;
}
else
{
lean_dec(v_r_1302_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1353_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___y_1333_; lean_object* v___x_1341_; lean_object* v___y_1343_; 
v___x_1327_ = lean_unsigned_to_nat(1u);
v___x_1328_ = lean_nat_add(v___x_1327_, v_size_1298_);
lean_dec(v_size_1298_);
v___x_1329_ = lean_nat_add(v___x_1328_, v_size_1297_);
lean_dec(v___x_1328_);
v___x_1341_ = lean_nat_add(v___x_1327_, v_size_1315_);
if (!lean_is_scalar(v_l_1319_))
{
lean_object* v_size_1351_; 
v_size_1351_ = lean_ctor_get(v_l_1319_, 0);
lean_inc(v_size_1351_);
v___y_1343_ = v_size_1351_;
goto v___jp_1342_;
}
else
{
lean_object* v___x_1352_; 
v___x_1352_ = lean_unsigned_to_nat(0u);
v___y_1343_ = v___x_1352_;
goto v___jp_1342_;
}
v___jp_1330_:
{
lean_object* v___x_1334_; lean_object* v___x_1336_; 
v___x_1334_ = lean_nat_add(v___y_1332_, v___y_1333_);
lean_dec(v___y_1333_);
lean_dec(v___y_1332_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 4, v_r_1291_);
lean_ctor_set(v___x_1325_, 3, v_r_1320_);
lean_ctor_set(v___x_1325_, 2, v_v_1289_);
lean_ctor_set(v___x_1325_, 1, v_k_1288_);
lean_ctor_set(v___x_1325_, 0, v___x_1334_);
v___x_1336_ = v___x_1325_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1334_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1340_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1340_, 3, v_r_1320_);
lean_ctor_set(v_reuseFailAlloc_1340_, 4, v_r_1291_);
v___x_1336_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1338_; 
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v___x_1336_);
lean_ctor_set(v___x_1313_, 3, v___y_1331_);
lean_ctor_set(v___x_1313_, 2, v_v_1318_);
lean_ctor_set(v___x_1313_, 1, v_k_1317_);
lean_ctor_set(v___x_1313_, 0, v___x_1329_);
v___x_1338_ = v___x_1313_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_k_1317_);
lean_ctor_set(v_reuseFailAlloc_1339_, 2, v_v_1318_);
lean_ctor_set(v_reuseFailAlloc_1339_, 3, v___y_1331_);
lean_ctor_set(v_reuseFailAlloc_1339_, 4, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
}
v___jp_1342_:
{
lean_object* v___x_1344_; lean_object* v___x_1346_; 
v___x_1344_ = lean_nat_add(v___x_1341_, v___y_1343_);
lean_dec(v___y_1343_);
lean_dec(v___x_1341_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v_l_1319_);
lean_ctor_set(v___x_1293_, 3, v_l_1301_);
lean_ctor_set(v___x_1293_, 2, v_v_1300_);
lean_ctor_set(v___x_1293_, 1, v_k_1299_);
lean_ctor_set(v___x_1293_, 0, v___x_1344_);
v___x_1346_ = v___x_1293_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1350_, 1, v_k_1299_);
lean_ctor_set(v_reuseFailAlloc_1350_, 2, v_v_1300_);
lean_ctor_set(v_reuseFailAlloc_1350_, 3, v_l_1301_);
lean_ctor_set(v_reuseFailAlloc_1350_, 4, v_l_1319_);
v___x_1346_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_nat_add(v___x_1327_, v_size_1297_);
if (!lean_is_scalar(v_r_1320_))
{
lean_object* v_size_1348_; 
v_size_1348_ = lean_ctor_get(v_r_1320_, 0);
lean_inc(v_size_1348_);
v___y_1331_ = v___x_1346_;
v___y_1332_ = v___x_1347_;
v___y_1333_ = v_size_1348_;
goto v___jp_1330_;
}
else
{
lean_object* v___x_1349_; 
v___x_1349_ = lean_unsigned_to_nat(0u);
v___y_1331_ = v___x_1346_;
v___y_1332_ = v___x_1347_;
v___y_1333_ = v___x_1349_;
goto v___jp_1330_;
}
}
}
}
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1365_; 
v___x_1359_ = lean_unsigned_to_nat(1u);
v___x_1360_ = lean_nat_add(v___x_1359_, v_size_1298_);
lean_dec(v_size_1298_);
v___x_1361_ = lean_nat_add(v___x_1360_, v_size_1297_);
lean_dec(v___x_1360_);
v___x_1362_ = lean_nat_add(v___x_1359_, v_size_1297_);
v___x_1363_ = lean_nat_add(v___x_1362_, v_size_1316_);
lean_dec(v___x_1362_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v_r_1291_);
lean_ctor_set(v___x_1313_, 3, v_r_1302_);
lean_ctor_set(v___x_1313_, 2, v_v_1289_);
lean_ctor_set(v___x_1313_, 1, v_k_1288_);
lean_ctor_set(v___x_1313_, 0, v___x_1363_);
v___x_1365_ = v___x_1313_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v___x_1363_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v_r_1302_);
lean_ctor_set(v_reuseFailAlloc_1369_, 4, v_r_1291_);
v___x_1365_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1367_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1365_);
lean_ctor_set(v___x_1293_, 3, v_l_1301_);
lean_ctor_set(v___x_1293_, 2, v_v_1300_);
lean_ctor_set(v___x_1293_, 1, v_k_1299_);
lean_ctor_set(v___x_1293_, 0, v___x_1361_);
v___x_1367_ = v___x_1293_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1361_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v_k_1299_);
lean_ctor_set(v_reuseFailAlloc_1368_, 2, v_v_1300_);
lean_ctor_set(v_reuseFailAlloc_1368_, 3, v_l_1301_);
lean_ctor_set(v_reuseFailAlloc_1368_, 4, v___x_1365_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
}
}
}
}
else
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
lean_dec_ref_known(v_l_1301_, 5);
lean_del_object(v___x_1313_);
lean_dec(v_v_1300_);
lean_dec(v_k_1299_);
lean_dec(v_size_1298_);
lean_dec_ref_known(v_r_1291_, 5);
lean_del_object(v___x_1293_);
lean_dec(v_v_1289_);
lean_dec(v_k_1288_);
v___x_1370_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__3);
v___x_1371_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(v___x_1370_);
return v___x_1371_;
}
}
else
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
lean_del_object(v___x_1313_);
lean_dec(v_r_1302_);
lean_dec(v_v_1300_);
lean_dec(v_k_1299_);
lean_dec(v_size_1298_);
lean_dec_ref_known(v_r_1291_, 5);
lean_del_object(v___x_1293_);
lean_dec(v_v_1289_);
lean_dec(v_k_1288_);
v___x_1372_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__4);
v___x_1373_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(v___x_1372_);
return v___x_1373_;
}
}
}
}
else
{
lean_object* v_size_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1384_; 
v_size_1380_ = lean_ctor_get(v_r_1291_, 0);
v___x_1381_ = lean_unsigned_to_nat(1u);
v___x_1382_ = lean_nat_add(v___x_1381_, v_size_1380_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 3, v___x_1296_);
lean_ctor_set(v___x_1293_, 0, v___x_1382_);
v___x_1384_ = v___x_1293_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1385_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1385_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1385_, 3, v___x_1296_);
lean_ctor_set(v_reuseFailAlloc_1385_, 4, v_r_1291_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1296_))
{
lean_object* v_l_1386_; 
v_l_1386_ = lean_ctor_get(v___x_1296_, 3);
if (!lean_is_scalar(v_l_1386_))
{
lean_object* v_r_1387_; 
lean_inc_ref(v_l_1386_);
v_r_1387_ = lean_ctor_get(v___x_1296_, 4);
lean_inc(v_r_1387_);
if (!lean_is_scalar(v_r_1387_))
{
lean_object* v_size_1388_; lean_object* v_k_1389_; lean_object* v_v_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1404_; 
v_size_1388_ = lean_ctor_get(v___x_1296_, 0);
v_k_1389_ = lean_ctor_get(v___x_1296_, 1);
v_v_1390_ = lean_ctor_get(v___x_1296_, 2);
v_isSharedCheck_1404_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1404_ == 0)
{
lean_object* v_unused_1405_; lean_object* v_unused_1406_; 
v_unused_1405_ = lean_ctor_get(v___x_1296_, 4);
lean_dec(v_unused_1405_);
v_unused_1406_ = lean_ctor_get(v___x_1296_, 3);
lean_dec(v_unused_1406_);
v___x_1392_ = v___x_1296_;
v_isShared_1393_ = v_isSharedCheck_1404_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_v_1390_);
lean_inc(v_k_1389_);
lean_inc(v_size_1388_);
lean_dec(v___x_1296_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1404_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v_size_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1399_; 
v_size_1394_ = lean_ctor_get(v_r_1387_, 0);
v___x_1395_ = lean_unsigned_to_nat(1u);
v___x_1396_ = lean_nat_add(v___x_1395_, v_size_1388_);
lean_dec(v_size_1388_);
v___x_1397_ = lean_nat_add(v___x_1395_, v_size_1394_);
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 4, v_r_1291_);
lean_ctor_set(v___x_1392_, 3, v_r_1387_);
lean_ctor_set(v___x_1392_, 2, v_v_1289_);
lean_ctor_set(v___x_1392_, 1, v_k_1288_);
lean_ctor_set(v___x_1392_, 0, v___x_1397_);
v___x_1399_ = v___x_1392_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v___x_1397_);
lean_ctor_set(v_reuseFailAlloc_1403_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1403_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1403_, 3, v_r_1387_);
lean_ctor_set(v_reuseFailAlloc_1403_, 4, v_r_1291_);
v___x_1399_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
lean_object* v___x_1401_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1399_);
lean_ctor_set(v___x_1293_, 3, v_l_1386_);
lean_ctor_set(v___x_1293_, 2, v_v_1390_);
lean_ctor_set(v___x_1293_, 1, v_k_1389_);
lean_ctor_set(v___x_1293_, 0, v___x_1396_);
v___x_1401_ = v___x_1293_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v___x_1396_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1402_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1402_, 3, v_l_1386_);
lean_ctor_set(v_reuseFailAlloc_1402_, 4, v___x_1399_);
v___x_1401_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
return v___x_1401_;
}
}
}
}
else
{
lean_object* v_k_1407_; lean_object* v_v_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1420_; 
v_k_1407_ = lean_ctor_get(v___x_1296_, 1);
v_v_1408_ = lean_ctor_get(v___x_1296_, 2);
v_isSharedCheck_1420_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1420_ == 0)
{
lean_object* v_unused_1421_; lean_object* v_unused_1422_; lean_object* v_unused_1423_; 
v_unused_1421_ = lean_ctor_get(v___x_1296_, 4);
lean_dec(v_unused_1421_);
v_unused_1422_ = lean_ctor_get(v___x_1296_, 3);
lean_dec(v_unused_1422_);
v_unused_1423_ = lean_ctor_get(v___x_1296_, 0);
lean_dec(v_unused_1423_);
v___x_1410_ = v___x_1296_;
v_isShared_1411_ = v_isSharedCheck_1420_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_v_1408_);
lean_inc(v_k_1407_);
lean_dec(v___x_1296_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1420_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1415_; 
v___x_1412_ = lean_unsigned_to_nat(3u);
v___x_1413_ = lean_unsigned_to_nat(1u);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 3, v_r_1387_);
lean_ctor_set(v___x_1410_, 2, v_v_1289_);
lean_ctor_set(v___x_1410_, 1, v_k_1288_);
lean_ctor_set(v___x_1410_, 0, v___x_1413_);
v___x_1415_ = v___x_1410_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1413_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1419_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1419_, 3, v_r_1387_);
lean_ctor_set(v_reuseFailAlloc_1419_, 4, v_r_1387_);
v___x_1415_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
lean_object* v___x_1417_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1415_);
lean_ctor_set(v___x_1293_, 3, v_l_1386_);
lean_ctor_set(v___x_1293_, 2, v_v_1408_);
lean_ctor_set(v___x_1293_, 1, v_k_1407_);
lean_ctor_set(v___x_1293_, 0, v___x_1412_);
v___x_1417_ = v___x_1293_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1412_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v_k_1407_);
lean_ctor_set(v_reuseFailAlloc_1418_, 2, v_v_1408_);
lean_ctor_set(v_reuseFailAlloc_1418_, 3, v_l_1386_);
lean_ctor_set(v_reuseFailAlloc_1418_, 4, v___x_1415_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
}
}
}
else
{
lean_object* v_r_1424_; 
v_r_1424_ = lean_ctor_get(v___x_1296_, 4);
lean_inc(v_r_1424_);
if (!lean_is_scalar(v_r_1424_))
{
lean_object* v_k_1425_; lean_object* v_v_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1450_; 
lean_inc(v_l_1386_);
v_k_1425_ = lean_ctor_get(v___x_1296_, 1);
v_v_1426_ = lean_ctor_get(v___x_1296_, 2);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1450_ == 0)
{
lean_object* v_unused_1451_; lean_object* v_unused_1452_; lean_object* v_unused_1453_; 
v_unused_1451_ = lean_ctor_get(v___x_1296_, 4);
lean_dec(v_unused_1451_);
v_unused_1452_ = lean_ctor_get(v___x_1296_, 3);
lean_dec(v_unused_1452_);
v_unused_1453_ = lean_ctor_get(v___x_1296_, 0);
lean_dec(v_unused_1453_);
v___x_1428_ = v___x_1296_;
v_isShared_1429_ = v_isSharedCheck_1450_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_v_1426_);
lean_inc(v_k_1425_);
lean_dec(v___x_1296_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1450_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v_k_1430_; lean_object* v_v_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1446_; 
v_k_1430_ = lean_ctor_get(v_r_1424_, 1);
v_v_1431_ = lean_ctor_get(v_r_1424_, 2);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_r_1424_);
if (v_isSharedCheck_1446_ == 0)
{
lean_object* v_unused_1447_; lean_object* v_unused_1448_; lean_object* v_unused_1449_; 
v_unused_1447_ = lean_ctor_get(v_r_1424_, 4);
lean_dec(v_unused_1447_);
v_unused_1448_ = lean_ctor_get(v_r_1424_, 3);
lean_dec(v_unused_1448_);
v_unused_1449_ = lean_ctor_get(v_r_1424_, 0);
lean_dec(v_unused_1449_);
v___x_1433_ = v_r_1424_;
v_isShared_1434_ = v_isSharedCheck_1446_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_v_1431_);
lean_inc(v_k_1430_);
lean_dec(v_r_1424_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1446_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1438_; 
v___x_1435_ = lean_unsigned_to_nat(3u);
v___x_1436_ = lean_unsigned_to_nat(1u);
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 4, v_l_1386_);
lean_ctor_set(v___x_1433_, 3, v_l_1386_);
lean_ctor_set(v___x_1433_, 2, v_v_1426_);
lean_ctor_set(v___x_1433_, 1, v_k_1425_);
lean_ctor_set(v___x_1433_, 0, v___x_1436_);
v___x_1438_ = v___x_1433_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v_k_1425_);
lean_ctor_set(v_reuseFailAlloc_1445_, 2, v_v_1426_);
lean_ctor_set(v_reuseFailAlloc_1445_, 3, v_l_1386_);
lean_ctor_set(v_reuseFailAlloc_1445_, 4, v_l_1386_);
v___x_1438_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1440_; 
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 4, v_l_1386_);
lean_ctor_set(v___x_1428_, 2, v_v_1289_);
lean_ctor_set(v___x_1428_, 1, v_k_1288_);
lean_ctor_set(v___x_1428_, 0, v___x_1436_);
v___x_1440_ = v___x_1428_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v_l_1386_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v_l_1386_);
v___x_1440_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1442_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1440_);
lean_ctor_set(v___x_1293_, 3, v___x_1438_);
lean_ctor_set(v___x_1293_, 2, v_v_1431_);
lean_ctor_set(v___x_1293_, 1, v_k_1430_);
lean_ctor_set(v___x_1293_, 0, v___x_1435_);
v___x_1442_ = v___x_1293_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1435_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v_k_1430_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v_v_1431_);
lean_ctor_set(v_reuseFailAlloc_1443_, 3, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1443_, 4, v___x_1440_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
}
}
else
{
lean_object* v___x_1454_; lean_object* v___x_1456_; 
v___x_1454_ = lean_unsigned_to_nat(2u);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v_r_1424_);
lean_ctor_set(v___x_1293_, 3, v___x_1296_);
lean_ctor_set(v___x_1293_, 0, v___x_1454_);
v___x_1456_ = v___x_1293_;
goto v_reusejp_1455_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v___x_1454_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1457_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1457_, 3, v___x_1296_);
lean_ctor_set(v_reuseFailAlloc_1457_, 4, v_r_1424_);
v___x_1456_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1455_;
}
v_reusejp_1455_:
{
return v___x_1456_;
}
}
}
}
else
{
lean_object* v___x_1458_; lean_object* v___x_1460_; 
v___x_1458_ = lean_unsigned_to_nat(1u);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1296_);
lean_ctor_set(v___x_1293_, 3, v___x_1296_);
lean_ctor_set(v___x_1293_, 0, v___x_1458_);
v___x_1460_ = v___x_1293_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1458_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1461_, 3, v___x_1296_);
lean_ctor_set(v_reuseFailAlloc_1461_, 4, v___x_1296_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
}
case 1:
{
lean_object* v___x_1463_; 
lean_dec(v_v_1289_);
lean_dec(v_k_1288_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 2, v_v_1285_);
lean_ctor_set(v___x_1293_, 1, v_k_1284_);
v___x_1463_ = v___x_1293_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_size_1287_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_k_1284_);
lean_ctor_set(v_reuseFailAlloc_1464_, 2, v_v_1285_);
lean_ctor_set(v_reuseFailAlloc_1464_, 3, v_l_1290_);
lean_ctor_set(v_reuseFailAlloc_1464_, 4, v_r_1291_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
case 2:
{
lean_object* v___x_1465_; 
lean_dec(v_size_1287_);
v___x_1465_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(v_k_1284_, v_v_1285_, v_r_1291_);
if (!lean_is_scalar(v_l_1290_))
{
if (!lean_is_scalar(v___x_1465_))
{
lean_object* v_size_1466_; lean_object* v_size_1467_; lean_object* v_k_1468_; lean_object* v_v_1469_; lean_object* v_l_1470_; lean_object* v_r_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v___x_1474_; 
v_size_1466_ = lean_ctor_get(v_l_1290_, 0);
v_size_1467_ = lean_ctor_get(v___x_1465_, 0);
v_k_1468_ = lean_ctor_get(v___x_1465_, 1);
v_v_1469_ = lean_ctor_get(v___x_1465_, 2);
v_l_1470_ = lean_ctor_get(v___x_1465_, 3);
lean_inc(v_l_1470_);
v_r_1471_ = lean_ctor_get(v___x_1465_, 4);
v___x_1472_ = lean_unsigned_to_nat(3u);
v___x_1473_ = lean_nat_mul(v___x_1472_, v_size_1466_);
v___x_1474_ = lean_nat_dec_lt(v___x_1473_, v_size_1467_);
lean_dec(v___x_1473_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1479_; 
lean_dec(v_l_1470_);
v___x_1475_ = lean_unsigned_to_nat(1u);
v___x_1476_ = lean_nat_add(v___x_1475_, v_size_1466_);
v___x_1477_ = lean_nat_add(v___x_1476_, v_size_1467_);
lean_dec(v___x_1476_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1465_);
lean_ctor_set(v___x_1293_, 0, v___x_1477_);
v___x_1479_ = v___x_1293_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1477_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1480_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1480_, 3, v_l_1290_);
lean_ctor_set(v_reuseFailAlloc_1480_, 4, v___x_1465_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
else
{
lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1541_; 
lean_inc(v_r_1471_);
lean_inc(v_v_1469_);
lean_inc(v_k_1468_);
lean_inc(v_size_1467_);
v_isSharedCheck_1541_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1541_ == 0)
{
lean_object* v_unused_1542_; lean_object* v_unused_1543_; lean_object* v_unused_1544_; lean_object* v_unused_1545_; lean_object* v_unused_1546_; 
v_unused_1542_ = lean_ctor_get(v___x_1465_, 4);
lean_dec(v_unused_1542_);
v_unused_1543_ = lean_ctor_get(v___x_1465_, 3);
lean_dec(v_unused_1543_);
v_unused_1544_ = lean_ctor_get(v___x_1465_, 2);
lean_dec(v_unused_1544_);
v_unused_1545_ = lean_ctor_get(v___x_1465_, 1);
lean_dec(v_unused_1545_);
v_unused_1546_ = lean_ctor_get(v___x_1465_, 0);
lean_dec(v_unused_1546_);
v___x_1482_ = v___x_1465_;
v_isShared_1483_ = v_isSharedCheck_1541_;
goto v_resetjp_1481_;
}
else
{
lean_dec(v___x_1465_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1541_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
if (!lean_is_scalar(v_l_1470_))
{
if (!lean_is_scalar(v_r_1471_))
{
lean_object* v_size_1484_; lean_object* v_k_1485_; lean_object* v_v_1486_; lean_object* v_l_1487_; lean_object* v_r_1488_; lean_object* v_size_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; uint8_t v___x_1492_; 
v_size_1484_ = lean_ctor_get(v_l_1470_, 0);
v_k_1485_ = lean_ctor_get(v_l_1470_, 1);
v_v_1486_ = lean_ctor_get(v_l_1470_, 2);
v_l_1487_ = lean_ctor_get(v_l_1470_, 3);
v_r_1488_ = lean_ctor_get(v_l_1470_, 4);
v_size_1489_ = lean_ctor_get(v_r_1471_, 0);
v___x_1490_ = lean_unsigned_to_nat(2u);
v___x_1491_ = lean_nat_mul(v___x_1490_, v_size_1489_);
v___x_1492_ = lean_nat_dec_lt(v_size_1484_, v___x_1491_);
lean_dec(v___x_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1521_; 
lean_inc(v_r_1488_);
lean_inc(v_l_1487_);
lean_inc(v_v_1486_);
lean_inc(v_k_1485_);
v_isSharedCheck_1521_ = !lean_is_exclusive(v_l_1470_);
if (v_isSharedCheck_1521_ == 0)
{
lean_object* v_unused_1522_; lean_object* v_unused_1523_; lean_object* v_unused_1524_; lean_object* v_unused_1525_; lean_object* v_unused_1526_; 
v_unused_1522_ = lean_ctor_get(v_l_1470_, 4);
lean_dec(v_unused_1522_);
v_unused_1523_ = lean_ctor_get(v_l_1470_, 3);
lean_dec(v_unused_1523_);
v_unused_1524_ = lean_ctor_get(v_l_1470_, 2);
lean_dec(v_unused_1524_);
v_unused_1525_ = lean_ctor_get(v_l_1470_, 1);
lean_dec(v_unused_1525_);
v_unused_1526_ = lean_ctor_get(v_l_1470_, 0);
lean_dec(v_unused_1526_);
v___x_1494_ = v_l_1470_;
v_isShared_1495_ = v_isSharedCheck_1521_;
goto v_resetjp_1493_;
}
else
{
lean_dec(v_l_1470_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1521_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1511_; 
v___x_1496_ = lean_unsigned_to_nat(1u);
v___x_1497_ = lean_nat_add(v___x_1496_, v_size_1466_);
v___x_1498_ = lean_nat_add(v___x_1497_, v_size_1467_);
lean_dec(v_size_1467_);
if (!lean_is_scalar(v_l_1487_))
{
lean_object* v_size_1519_; 
v_size_1519_ = lean_ctor_get(v_l_1487_, 0);
lean_inc(v_size_1519_);
v___y_1511_ = v_size_1519_;
goto v___jp_1510_;
}
else
{
lean_object* v___x_1520_; 
v___x_1520_ = lean_unsigned_to_nat(0u);
v___y_1511_ = v___x_1520_;
goto v___jp_1510_;
}
v___jp_1499_:
{
lean_object* v___x_1503_; lean_object* v___x_1505_; 
v___x_1503_ = lean_nat_add(v___y_1501_, v___y_1502_);
lean_dec(v___y_1502_);
lean_dec(v___y_1501_);
if (v_isShared_1495_ == 0)
{
lean_ctor_set(v___x_1494_, 4, v_r_1471_);
lean_ctor_set(v___x_1494_, 3, v_r_1488_);
lean_ctor_set(v___x_1494_, 2, v_v_1469_);
lean_ctor_set(v___x_1494_, 1, v_k_1468_);
lean_ctor_set(v___x_1494_, 0, v___x_1503_);
v___x_1505_ = v___x_1494_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_k_1468_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_v_1469_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v_r_1488_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v_r_1471_);
v___x_1505_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1507_; 
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 4, v___x_1505_);
lean_ctor_set(v___x_1482_, 3, v___y_1500_);
lean_ctor_set(v___x_1482_, 2, v_v_1486_);
lean_ctor_set(v___x_1482_, 1, v_k_1485_);
lean_ctor_set(v___x_1482_, 0, v___x_1498_);
v___x_1507_ = v___x_1482_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_k_1485_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_v_1486_);
lean_ctor_set(v_reuseFailAlloc_1508_, 3, v___y_1500_);
lean_ctor_set(v_reuseFailAlloc_1508_, 4, v___x_1505_);
v___x_1507_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
return v___x_1507_;
}
}
}
v___jp_1510_:
{
lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1512_ = lean_nat_add(v___x_1497_, v___y_1511_);
lean_dec(v___y_1511_);
lean_dec(v___x_1497_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v_l_1487_);
lean_ctor_set(v___x_1293_, 0, v___x_1512_);
v___x_1514_ = v___x_1293_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v___x_1512_);
lean_ctor_set(v_reuseFailAlloc_1518_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1518_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1518_, 3, v_l_1290_);
lean_ctor_set(v_reuseFailAlloc_1518_, 4, v_l_1487_);
v___x_1514_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1515_; 
v___x_1515_ = lean_nat_add(v___x_1496_, v_size_1489_);
if (!lean_is_scalar(v_r_1488_))
{
lean_object* v_size_1516_; 
v_size_1516_ = lean_ctor_get(v_r_1488_, 0);
lean_inc(v_size_1516_);
v___y_1500_ = v___x_1514_;
v___y_1501_ = v___x_1515_;
v___y_1502_ = v_size_1516_;
goto v___jp_1499_;
}
else
{
lean_object* v___x_1517_; 
v___x_1517_ = lean_unsigned_to_nat(0u);
v___y_1500_ = v___x_1514_;
v___y_1501_ = v___x_1515_;
v___y_1502_ = v___x_1517_;
goto v___jp_1499_;
}
}
}
}
}
else
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1532_; 
v___x_1527_ = lean_unsigned_to_nat(1u);
v___x_1528_ = lean_nat_add(v___x_1527_, v_size_1466_);
v___x_1529_ = lean_nat_add(v___x_1528_, v_size_1467_);
lean_dec(v_size_1467_);
v___x_1530_ = lean_nat_add(v___x_1528_, v_size_1484_);
lean_dec(v___x_1528_);
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 4, v_l_1470_);
lean_ctor_set(v___x_1482_, 3, v_l_1290_);
lean_ctor_set(v___x_1482_, 2, v_v_1289_);
lean_ctor_set(v___x_1482_, 1, v_k_1288_);
lean_ctor_set(v___x_1482_, 0, v___x_1530_);
v___x_1532_ = v___x_1482_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v___x_1530_);
lean_ctor_set(v_reuseFailAlloc_1536_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1536_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1536_, 3, v_l_1290_);
lean_ctor_set(v_reuseFailAlloc_1536_, 4, v_l_1470_);
v___x_1532_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
lean_object* v___x_1534_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v_r_1471_);
lean_ctor_set(v___x_1293_, 3, v___x_1532_);
lean_ctor_set(v___x_1293_, 2, v_v_1469_);
lean_ctor_set(v___x_1293_, 1, v_k_1468_);
lean_ctor_set(v___x_1293_, 0, v___x_1529_);
v___x_1534_ = v___x_1293_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v___x_1529_);
lean_ctor_set(v_reuseFailAlloc_1535_, 1, v_k_1468_);
lean_ctor_set(v_reuseFailAlloc_1535_, 2, v_v_1469_);
lean_ctor_set(v_reuseFailAlloc_1535_, 3, v___x_1532_);
lean_ctor_set(v_reuseFailAlloc_1535_, 4, v_r_1471_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
}
else
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
lean_dec_ref_known(v_l_1470_, 5);
lean_del_object(v___x_1482_);
lean_dec(v_v_1469_);
lean_dec(v_k_1468_);
lean_dec(v_size_1467_);
lean_dec_ref_known(v_l_1290_, 5);
lean_del_object(v___x_1293_);
lean_dec(v_v_1289_);
lean_dec(v_k_1288_);
v___x_1537_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__7);
v___x_1538_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(v___x_1537_);
return v___x_1538_;
}
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_del_object(v___x_1482_);
lean_dec(v_r_1471_);
lean_dec(v_v_1469_);
lean_dec(v_k_1468_);
lean_dec(v_size_1467_);
lean_dec_ref_known(v_l_1290_, 5);
lean_del_object(v___x_1293_);
lean_dec(v_v_1289_);
lean_dec(v_k_1288_);
v___x_1539_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg___closed__8);
v___x_1540_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(v___x_1539_);
return v___x_1540_;
}
}
}
}
else
{
lean_object* v_size_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1551_; 
v_size_1547_ = lean_ctor_get(v_l_1290_, 0);
v___x_1548_ = lean_unsigned_to_nat(1u);
v___x_1549_ = lean_nat_add(v___x_1548_, v_size_1547_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1465_);
lean_ctor_set(v___x_1293_, 0, v___x_1549_);
v___x_1551_ = v___x_1293_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v___x_1549_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1552_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1552_, 3, v_l_1290_);
lean_ctor_set(v_reuseFailAlloc_1552_, 4, v___x_1465_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1465_))
{
lean_object* v_l_1553_; 
v_l_1553_ = lean_ctor_get(v___x_1465_, 3);
lean_inc(v_l_1553_);
if (!lean_is_scalar(v_l_1553_))
{
lean_object* v_r_1554_; 
v_r_1554_ = lean_ctor_get(v___x_1465_, 4);
lean_inc(v_r_1554_);
if (!lean_is_scalar(v_r_1554_))
{
lean_object* v_size_1555_; lean_object* v_k_1556_; lean_object* v_v_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1571_; 
v_size_1555_ = lean_ctor_get(v___x_1465_, 0);
v_k_1556_ = lean_ctor_get(v___x_1465_, 1);
v_v_1557_ = lean_ctor_get(v___x_1465_, 2);
v_isSharedCheck_1571_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1571_ == 0)
{
lean_object* v_unused_1572_; lean_object* v_unused_1573_; 
v_unused_1572_ = lean_ctor_get(v___x_1465_, 4);
lean_dec(v_unused_1572_);
v_unused_1573_ = lean_ctor_get(v___x_1465_, 3);
lean_dec(v_unused_1573_);
v___x_1559_ = v___x_1465_;
v_isShared_1560_ = v_isSharedCheck_1571_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_v_1557_);
lean_inc(v_k_1556_);
lean_inc(v_size_1555_);
lean_dec(v___x_1465_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1571_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v_size_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1566_; 
v_size_1561_ = lean_ctor_get(v_l_1553_, 0);
v___x_1562_ = lean_unsigned_to_nat(1u);
v___x_1563_ = lean_nat_add(v___x_1562_, v_size_1555_);
lean_dec(v_size_1555_);
v___x_1564_ = lean_nat_add(v___x_1562_, v_size_1561_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 4, v_l_1553_);
lean_ctor_set(v___x_1559_, 3, v_l_1290_);
lean_ctor_set(v___x_1559_, 2, v_v_1289_);
lean_ctor_set(v___x_1559_, 1, v_k_1288_);
lean_ctor_set(v___x_1559_, 0, v___x_1564_);
v___x_1566_ = v___x_1559_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1564_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1570_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1570_, 3, v_l_1290_);
lean_ctor_set(v_reuseFailAlloc_1570_, 4, v_l_1553_);
v___x_1566_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
lean_object* v___x_1568_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v_r_1554_);
lean_ctor_set(v___x_1293_, 3, v___x_1566_);
lean_ctor_set(v___x_1293_, 2, v_v_1557_);
lean_ctor_set(v___x_1293_, 1, v_k_1556_);
lean_ctor_set(v___x_1293_, 0, v___x_1563_);
v___x_1568_ = v___x_1293_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v___x_1563_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v_k_1556_);
lean_ctor_set(v_reuseFailAlloc_1569_, 2, v_v_1557_);
lean_ctor_set(v_reuseFailAlloc_1569_, 3, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1569_, 4, v_r_1554_);
v___x_1568_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
return v___x_1568_;
}
}
}
}
else
{
lean_object* v_k_1574_; lean_object* v_v_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1599_; 
v_k_1574_ = lean_ctor_get(v___x_1465_, 1);
v_v_1575_ = lean_ctor_get(v___x_1465_, 2);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1599_ == 0)
{
lean_object* v_unused_1600_; lean_object* v_unused_1601_; lean_object* v_unused_1602_; 
v_unused_1600_ = lean_ctor_get(v___x_1465_, 4);
lean_dec(v_unused_1600_);
v_unused_1601_ = lean_ctor_get(v___x_1465_, 3);
lean_dec(v_unused_1601_);
v_unused_1602_ = lean_ctor_get(v___x_1465_, 0);
lean_dec(v_unused_1602_);
v___x_1577_ = v___x_1465_;
v_isShared_1578_ = v_isSharedCheck_1599_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_v_1575_);
lean_inc(v_k_1574_);
lean_dec(v___x_1465_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1599_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v_k_1579_; lean_object* v_v_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1595_; 
v_k_1579_ = lean_ctor_get(v_l_1553_, 1);
v_v_1580_ = lean_ctor_get(v_l_1553_, 2);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_l_1553_);
if (v_isSharedCheck_1595_ == 0)
{
lean_object* v_unused_1596_; lean_object* v_unused_1597_; lean_object* v_unused_1598_; 
v_unused_1596_ = lean_ctor_get(v_l_1553_, 4);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_l_1553_, 3);
lean_dec(v_unused_1597_);
v_unused_1598_ = lean_ctor_get(v_l_1553_, 0);
lean_dec(v_unused_1598_);
v___x_1582_ = v_l_1553_;
v_isShared_1583_ = v_isSharedCheck_1595_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_v_1580_);
lean_inc(v_k_1579_);
lean_dec(v_l_1553_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1595_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1587_; 
v___x_1584_ = lean_unsigned_to_nat(3u);
v___x_1585_ = lean_unsigned_to_nat(1u);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 4, v_r_1554_);
lean_ctor_set(v___x_1582_, 3, v_r_1554_);
lean_ctor_set(v___x_1582_, 2, v_v_1289_);
lean_ctor_set(v___x_1582_, 1, v_k_1288_);
lean_ctor_set(v___x_1582_, 0, v___x_1585_);
v___x_1587_ = v___x_1582_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1594_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1594_, 3, v_r_1554_);
lean_ctor_set(v_reuseFailAlloc_1594_, 4, v_r_1554_);
v___x_1587_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
lean_object* v___x_1589_; 
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 3, v_r_1554_);
lean_ctor_set(v___x_1577_, 0, v___x_1585_);
v___x_1589_ = v___x_1577_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_k_1574_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_v_1575_);
lean_ctor_set(v_reuseFailAlloc_1593_, 3, v_r_1554_);
lean_ctor_set(v_reuseFailAlloc_1593_, 4, v_r_1554_);
v___x_1589_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
lean_object* v___x_1591_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1589_);
lean_ctor_set(v___x_1293_, 3, v___x_1587_);
lean_ctor_set(v___x_1293_, 2, v_v_1580_);
lean_ctor_set(v___x_1293_, 1, v_k_1579_);
lean_ctor_set(v___x_1293_, 0, v___x_1584_);
v___x_1591_ = v___x_1293_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1584_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_k_1579_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_v_1580_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v___x_1587_);
lean_ctor_set(v_reuseFailAlloc_1592_, 4, v___x_1589_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1603_; 
v_r_1603_ = lean_ctor_get(v___x_1465_, 4);
lean_inc(v_r_1603_);
if (!lean_is_scalar(v_r_1603_))
{
lean_object* v_k_1604_; lean_object* v_v_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1617_; 
v_k_1604_ = lean_ctor_get(v___x_1465_, 1);
v_v_1605_ = lean_ctor_get(v___x_1465_, 2);
v_isSharedCheck_1617_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1617_ == 0)
{
lean_object* v_unused_1618_; lean_object* v_unused_1619_; lean_object* v_unused_1620_; 
v_unused_1618_ = lean_ctor_get(v___x_1465_, 4);
lean_dec(v_unused_1618_);
v_unused_1619_ = lean_ctor_get(v___x_1465_, 3);
lean_dec(v_unused_1619_);
v_unused_1620_ = lean_ctor_get(v___x_1465_, 0);
lean_dec(v_unused_1620_);
v___x_1607_ = v___x_1465_;
v_isShared_1608_ = v_isSharedCheck_1617_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_v_1605_);
lean_inc(v_k_1604_);
lean_dec(v___x_1465_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1617_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1609_ = lean_unsigned_to_nat(3u);
v___x_1610_ = lean_unsigned_to_nat(1u);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 4, v_l_1553_);
lean_ctor_set(v___x_1607_, 2, v_v_1289_);
lean_ctor_set(v___x_1607_, 1, v_k_1288_);
lean_ctor_set(v___x_1607_, 0, v___x_1610_);
v___x_1612_ = v___x_1607_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1616_, 3, v_l_1553_);
lean_ctor_set(v_reuseFailAlloc_1616_, 4, v_l_1553_);
v___x_1612_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1614_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v_r_1603_);
lean_ctor_set(v___x_1293_, 3, v___x_1612_);
lean_ctor_set(v___x_1293_, 2, v_v_1605_);
lean_ctor_set(v___x_1293_, 1, v_k_1604_);
lean_ctor_set(v___x_1293_, 0, v___x_1609_);
v___x_1614_ = v___x_1293_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v___x_1609_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_k_1604_);
lean_ctor_set(v_reuseFailAlloc_1615_, 2, v_v_1605_);
lean_ctor_set(v_reuseFailAlloc_1615_, 3, v___x_1612_);
lean_ctor_set(v_reuseFailAlloc_1615_, 4, v_r_1603_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
}
else
{
lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1621_ = lean_unsigned_to_nat(2u);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1465_);
lean_ctor_set(v___x_1293_, 3, v_r_1603_);
lean_ctor_set(v___x_1293_, 0, v___x_1621_);
v___x_1623_ = v___x_1293_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1624_, 3, v_r_1603_);
lean_ctor_set(v_reuseFailAlloc_1624_, 4, v___x_1465_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1627_; 
v___x_1625_ = lean_unsigned_to_nat(1u);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 4, v___x_1465_);
lean_ctor_set(v___x_1293_, 3, v___x_1465_);
lean_ctor_set(v___x_1293_, 0, v___x_1625_);
v___x_1627_ = v___x_1293_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1625_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1628_, 3, v___x_1465_);
lean_ctor_set(v_reuseFailAlloc_1628_, 4, v___x_1465_);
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
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1630_ = lean_unsigned_to_nat(1u);
v___x_1631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
lean_ctor_set(v___x_1631_, 1, v_k_1284_);
lean_ctor_set(v___x_1631_, 2, v_v_1285_);
lean_ctor_set(v___x_1631_, 3, v_t_1286_);
lean_ctor_set(v___x_1631_, 4, v_t_1286_);
return v___x_1631_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_objectCore(lean_object* v_depth_1653_, lean_object* v_kvs_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v___y_1657_; lean_object* v_fst_1764_; lean_object* v_snd_1765_; lean_object* v___x_1766_; uint8_t v_decide_1767_; 
v_fst_1764_ = lean_ctor_get(v_a_1655_, 0);
v_snd_1765_ = lean_ctor_get(v_a_1655_, 1);
v___x_1766_ = lean_string_utf8_byte_size(v_fst_1764_);
v_decide_1767_ = lean_nat_dec_eq(v_snd_1765_, v___x_1766_);
if (v_decide_1767_ == 0)
{
uint32_t v___x_1768_; uint32_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1768_ = lean_string_utf8_get_fast(v_fst_1764_, v_snd_1765_);
v___x_1769_ = 34;
v___x_1770_ = lean_uint32_dec_eq(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; 
lean_dec(v_kvs_1654_);
v___x_1771_ = ((lean_object*)(l_Lean_Json_Parser_objectCore___closed__6));
v___x_1772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1772_, 0, v_a_1655_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
return v___x_1772_;
}
else
{
lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1789_; 
lean_inc(v_snd_1765_);
lean_inc(v_fst_1764_);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_a_1655_);
if (v_isSharedCheck_1789_ == 0)
{
lean_object* v_unused_1790_; lean_object* v_unused_1791_; 
v_unused_1790_ = lean_ctor_get(v_a_1655_, 1);
lean_dec(v_unused_1790_);
v_unused_1791_ = lean_ctor_get(v_a_1655_, 0);
lean_dec(v_unused_1791_);
v___x_1774_ = v_a_1655_;
v_isShared_1775_ = v_isSharedCheck_1789_;
goto v_resetjp_1773_;
}
else
{
lean_dec(v_a_1655_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1789_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v___x_1776_; lean_object* v_stop_1777_; uint8_t v_decide_1778_; 
v___x_1776_ = lean_string_utf8_next_fast(v_fst_1764_, v_snd_1765_);
lean_dec(v_snd_1765_);
v_stop_1777_ = l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(v_fst_1764_, v___x_1776_);
v_decide_1778_ = lean_nat_dec_eq(v_stop_1777_, v___x_1776_);
if (v_decide_1778_ == 0)
{
lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1779_ = lean_string_utf8_extract_fast(v_fst_1764_, v___x_1776_, v_stop_1777_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 1, v_stop_1777_);
v___x_1781_ = v___x_1774_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v_fst_1764_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v_stop_1777_);
v___x_1781_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1782_; 
v___x_1782_ = l_Lean_Json_Parser_strCore(v___x_1779_, v___x_1781_);
v___y_1657_ = v___x_1782_;
goto v___jp_1656_;
}
}
else
{
lean_object* v___x_1785_; 
lean_dec(v_stop_1777_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 1, v___x_1776_);
v___x_1785_ = v___x_1774_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v_fst_1764_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v___x_1776_);
v___x_1785_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1786_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__0));
v___x_1787_ = l_Lean_Json_Parser_strCore(v___x_1786_, v___x_1785_);
v___y_1657_ = v___x_1787_;
goto v___jp_1656_;
}
}
}
}
}
else
{
lean_object* v___x_1792_; lean_object* v___x_1793_; 
lean_dec(v_kvs_1654_);
v___x_1792_ = lean_box(0);
v___x_1793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1793_, 0, v_a_1655_);
lean_ctor_set(v___x_1793_, 1, v___x_1792_);
return v___x_1793_;
}
v___jp_1656_:
{
if (lean_ptr_tag(v___y_1657_) == 0)
{
lean_object* v_pos_1658_; lean_object* v_res_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1754_; 
v_pos_1658_ = lean_ctor_get(v___y_1657_, 0);
v_res_1659_ = lean_ctor_get(v___y_1657_, 1);
v_isSharedCheck_1754_ = !lean_is_exclusive(v___y_1657_);
if (v_isSharedCheck_1754_ == 0)
{
v___x_1661_ = v___y_1657_;
v_isShared_1662_ = v_isSharedCheck_1754_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_res_1659_);
lean_inc(v_pos_1658_);
lean_dec(v___y_1657_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1754_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v_fst_1663_; lean_object* v_snd_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1753_; 
v_fst_1663_ = lean_ctor_get(v_pos_1658_, 0);
v_snd_1664_ = lean_ctor_get(v_pos_1658_, 1);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_pos_1658_);
if (v_isSharedCheck_1753_ == 0)
{
v___x_1666_ = v_pos_1658_;
v_isShared_1667_ = v_isSharedCheck_1753_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_snd_1664_);
lean_inc(v_fst_1663_);
lean_dec(v_pos_1658_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1753_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v___x_1668_; lean_object* v___x_1670_; 
v___x_1668_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1663_, v_snd_1664_);
lean_inc(v___x_1668_);
lean_inc(v_fst_1663_);
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 1, v___x_1668_);
v___x_1670_ = v___x_1666_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v_fst_1663_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v___x_1668_);
v___x_1670_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
uint8_t v___x_1671_; 
v___x_1671_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg(v_res_1659_, v_kvs_1654_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; uint8_t v_decide_1673_; 
v___x_1672_ = lean_string_utf8_byte_size(v_fst_1663_);
v_decide_1673_ = lean_nat_dec_eq(v___x_1668_, v___x_1672_);
if (v_decide_1673_ == 0)
{
uint32_t v___x_1674_; uint32_t v___x_1675_; uint8_t v___x_1676_; 
v___x_1674_ = lean_string_utf8_get_fast(v_fst_1663_, v___x_1668_);
v___x_1675_ = 58;
v___x_1676_ = lean_uint32_dec_eq(v___x_1674_, v___x_1675_);
if (v___x_1676_ == 0)
{
lean_object* v___x_1677_; lean_object* v___x_1679_; 
lean_dec(v___x_1668_);
lean_dec(v_fst_1663_);
lean_dec(v_res_1659_);
lean_dec(v_kvs_1654_);
v___x_1677_ = ((lean_object*)(l_Lean_Json_Parser_objectCore___closed__1));
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 1);
lean_ctor_set(v___x_1661_, 1, v___x_1677_);
lean_ctor_set(v___x_1661_, 0, v___x_1670_);
v___x_1679_ = v___x_1661_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1670_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v___x_1677_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
else
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
lean_dec_ref(v___x_1670_);
lean_del_object(v___x_1661_);
v___x_1681_ = lean_string_utf8_next_fast(v_fst_1663_, v___x_1668_);
lean_dec(v___x_1668_);
v___x_1682_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1663_, v___x_1681_);
v___x_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1683_, 0, v_fst_1663_);
lean_ctor_set(v___x_1683_, 1, v___x_1682_);
v___x_1684_ = l_Lean_Json_Parser_anyCore(v_depth_1653_, v___x_1683_);
if (lean_ptr_tag(v___x_1684_) == 0)
{
lean_object* v_pos_1685_; lean_object* v_res_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1731_; 
v_pos_1685_ = lean_ctor_get(v___x_1684_, 0);
v_res_1686_ = lean_ctor_get(v___x_1684_, 1);
v_isSharedCheck_1731_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1688_ = v___x_1684_;
v_isShared_1689_ = v_isSharedCheck_1731_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_res_1686_);
lean_inc(v_pos_1685_);
lean_dec(v___x_1684_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1731_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v_fst_1690_; lean_object* v_snd_1691_; lean_object* v___x_1692_; uint8_t v_decide_1693_; 
v_fst_1690_ = lean_ctor_get(v_pos_1685_, 0);
v_snd_1691_ = lean_ctor_get(v_pos_1685_, 1);
v___x_1692_ = lean_string_utf8_byte_size(v_fst_1690_);
v_decide_1693_ = lean_nat_dec_eq(v_snd_1691_, v___x_1692_);
if (v_decide_1693_ == 0)
{
lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1724_; 
lean_inc(v_snd_1691_);
lean_inc(v_fst_1690_);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_pos_1685_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; lean_object* v_unused_1726_; 
v_unused_1725_ = lean_ctor_get(v_pos_1685_, 1);
lean_dec(v_unused_1725_);
v_unused_1726_ = lean_ctor_get(v_pos_1685_, 0);
lean_dec(v_unused_1726_);
v___x_1695_ = v_pos_1685_;
v_isShared_1696_ = v_isSharedCheck_1724_;
goto v_resetjp_1694_;
}
else
{
lean_dec(v_pos_1685_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1724_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
uint32_t v___x_1697_; lean_object* v___x_1698_; uint32_t v___x_1699_; uint8_t v___x_1700_; 
v___x_1697_ = lean_string_utf8_get_fast(v_fst_1690_, v_snd_1691_);
v___x_1698_ = lean_string_utf8_next_fast(v_fst_1690_, v_snd_1691_);
lean_dec(v_snd_1691_);
v___x_1699_ = 125;
v___x_1700_ = lean_uint32_dec_eq(v___x_1697_, v___x_1699_);
if (v___x_1700_ == 0)
{
uint32_t v___x_1701_; uint8_t v___x_1702_; 
v___x_1701_ = 44;
v___x_1702_ = lean_uint32_dec_eq(v___x_1697_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_object* v___x_1704_; 
lean_dec(v_res_1686_);
lean_dec(v_res_1659_);
lean_dec(v_kvs_1654_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 1, v___x_1698_);
v___x_1704_ = v___x_1695_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_fst_1690_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v___x_1698_);
v___x_1704_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
lean_object* v___x_1705_; lean_object* v___x_1707_; 
v___x_1705_ = ((lean_object*)(l_Lean_Json_Parser_objectCore___closed__3));
if (v_isShared_1689_ == 0)
{
lean_ctor_set_tag(v___x_1688_, 1);
lean_ctor_set(v___x_1688_, 1, v___x_1705_);
lean_ctor_set(v___x_1688_, 0, v___x_1704_);
v___x_1707_ = v___x_1688_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v___x_1705_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
else
{
lean_object* v___x_1710_; lean_object* v___x_1712_; 
lean_del_object(v___x_1688_);
v___x_1710_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1690_, v___x_1698_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 1, v___x_1710_);
v___x_1712_ = v___x_1695_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_fst_1690_);
lean_ctor_set(v_reuseFailAlloc_1715_, 1, v___x_1710_);
v___x_1712_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
lean_object* v___x_1713_; 
v___x_1713_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(v_res_1659_, v_res_1686_, v_kvs_1654_);
v_kvs_1654_ = v___x_1713_;
v_a_1655_ = v___x_1712_;
goto _start;
}
}
}
else
{
lean_object* v___x_1716_; lean_object* v___x_1718_; 
v___x_1716_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1690_, v___x_1698_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 1, v___x_1716_);
v___x_1718_ = v___x_1695_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_fst_1690_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v___x_1716_);
v___x_1718_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
lean_object* v___x_1719_; lean_object* v___x_1721_; 
v___x_1719_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(v_res_1659_, v_res_1686_, v_kvs_1654_);
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 1, v___x_1719_);
lean_ctor_set(v___x_1688_, 0, v___x_1718_);
v___x_1721_ = v___x_1688_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v___x_1718_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v___x_1719_);
v___x_1721_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
return v___x_1721_;
}
}
}
}
}
else
{
lean_object* v___x_1727_; lean_object* v___x_1729_; 
lean_dec(v_res_1686_);
lean_dec(v_res_1659_);
lean_dec(v_kvs_1654_);
v___x_1727_ = lean_box(0);
if (v_isShared_1689_ == 0)
{
lean_ctor_set_tag(v___x_1688_, 1);
lean_ctor_set(v___x_1688_, 1, v___x_1727_);
v___x_1729_ = v___x_1688_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_pos_1685_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v___x_1727_);
v___x_1729_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
return v___x_1729_;
}
}
}
}
else
{
lean_object* v_pos_1732_; lean_object* v_err_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1740_; 
lean_dec(v_res_1659_);
lean_dec(v_kvs_1654_);
v_pos_1732_ = lean_ctor_get(v___x_1684_, 0);
v_err_1733_ = lean_ctor_get(v___x_1684_, 1);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1735_ = v___x_1684_;
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_err_1733_);
lean_inc(v_pos_1732_);
lean_dec(v___x_1684_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1738_; 
if (v_isShared_1736_ == 0)
{
v___x_1738_ = v___x_1735_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_pos_1732_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v_err_1733_);
v___x_1738_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
return v___x_1738_;
}
}
}
}
}
else
{
lean_object* v___x_1741_; lean_object* v___x_1743_; 
lean_dec(v___x_1668_);
lean_dec(v_fst_1663_);
lean_dec(v_res_1659_);
lean_dec(v_kvs_1654_);
v___x_1741_ = lean_box(0);
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 1);
lean_ctor_set(v___x_1661_, 1, v___x_1741_);
lean_ctor_set(v___x_1661_, 0, v___x_1670_);
v___x_1743_ = v___x_1661_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1670_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
return v___x_1743_;
}
}
}
else
{
lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1750_; 
lean_dec(v___x_1668_);
lean_dec(v_fst_1663_);
lean_dec(v_kvs_1654_);
v___x_1745_ = ((lean_object*)(l_Lean_Json_Parser_objectCore___closed__4));
v___x_1746_ = l_String_quote(v_res_1659_);
v___x_1747_ = lean_string_append(v___x_1745_, v___x_1746_);
lean_dec_ref(v___x_1746_);
v___x_1748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1747_);
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 1);
lean_ctor_set(v___x_1661_, 1, v___x_1748_);
lean_ctor_set(v___x_1661_, 0, v___x_1670_);
v___x_1750_ = v___x_1661_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v___x_1670_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v___x_1748_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
}
}
}
else
{
lean_object* v_pos_1755_; lean_object* v_err_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1763_; 
lean_dec(v_kvs_1654_);
v_pos_1755_ = lean_ctor_get(v___y_1657_, 0);
v_err_1756_ = lean_ctor_get(v___y_1657_, 1);
v_isSharedCheck_1763_ = !lean_is_exclusive(v___y_1657_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1758_ = v___y_1657_;
v_isShared_1759_ = v_isSharedCheck_1763_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_err_1756_);
lean_inc(v_pos_1755_);
lean_dec(v___y_1657_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1763_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1761_; 
if (v_isShared_1759_ == 0)
{
v___x_1761_ = v___x_1758_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_pos_1755_);
lean_ctor_set(v_reuseFailAlloc_1762_, 1, v_err_1756_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_anyCore(lean_object* v_depth_1803_, lean_object* v_a_1804_){
_start:
{
lean_object* v___y_1840_; lean_object* v_fst_1870_; lean_object* v_snd_1871_; lean_object* v___x_1872_; uint8_t v_decide_1873_; 
v_fst_1870_ = lean_ctor_get(v_a_1804_, 0);
v_snd_1871_ = lean_ctor_get(v_a_1804_, 1);
v___x_1872_ = lean_string_utf8_byte_size(v_fst_1870_);
v_decide_1873_ = lean_nat_dec_eq(v_snd_1871_, v___x_1872_);
if (v_decide_1873_ == 0)
{
uint32_t v___x_1874_; uint32_t v___x_1875_; uint8_t v___x_1876_; 
v___x_1874_ = lean_string_utf8_get_fast(v_fst_1870_, v_snd_1871_);
v___x_1875_ = 91;
v___x_1876_ = lean_uint32_dec_eq(v___x_1874_, v___x_1875_);
if (v___x_1876_ == 0)
{
uint32_t v___x_2102_; uint8_t v___x_2103_; 
v___x_2102_ = 123;
v___x_2103_ = lean_uint32_dec_eq(v___x_1874_, v___x_2102_);
if (v___x_2103_ == 0)
{
goto v___jp_1877_;
}
else
{
goto v___jp_2097_;
}
}
else
{
goto v___jp_2097_;
}
v___jp_1877_:
{
if (v___x_1876_ == 0)
{
uint32_t v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = 123;
v___x_1879_ = lean_uint32_dec_eq(v___x_1874_, v___x_1878_);
if (v___x_1879_ == 0)
{
uint32_t v___x_1880_; uint8_t v___x_1881_; 
v___x_1880_ = 34;
v___x_1881_ = lean_uint32_dec_eq(v___x_1874_, v___x_1880_);
if (v___x_1881_ == 0)
{
uint32_t v___x_1882_; uint8_t v___x_1883_; 
v___x_1882_ = 102;
v___x_1883_ = lean_uint32_dec_eq(v___x_1874_, v___x_1882_);
if (v___x_1883_ == 0)
{
uint32_t v___x_1884_; uint8_t v___x_1885_; 
v___x_1884_ = 116;
v___x_1885_ = lean_uint32_dec_eq(v___x_1874_, v___x_1884_);
if (v___x_1885_ == 0)
{
uint32_t v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = 110;
v___x_1887_ = lean_uint32_dec_eq(v___x_1874_, v___x_1886_);
if (v___x_1887_ == 0)
{
uint32_t v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = 45;
v___x_1889_ = lean_uint32_dec_eq(v___x_1874_, v___x_1888_);
if (v___x_1889_ == 0)
{
uint32_t v___x_1890_; uint8_t v___x_1891_; 
v___x_1890_ = 48;
v___x_1891_ = lean_uint32_dec_le(v___x_1890_, v___x_1874_);
if (v___x_1891_ == 0)
{
goto v___jp_1836_;
}
else
{
uint32_t v___x_1892_; uint8_t v___x_1893_; 
v___x_1892_ = 57;
v___x_1893_ = lean_uint32_dec_le(v___x_1874_, v___x_1892_);
if (v___x_1893_ == 0)
{
goto v___jp_1836_;
}
else
{
goto v___jp_1805_;
}
}
}
else
{
goto v___jp_1805_;
}
}
else
{
lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1894_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__2));
v___x_1895_ = l_Std_Internal_Parsec_String_pstring(v___x_1894_, v_a_1804_);
if (lean_ptr_tag(v___x_1895_) == 0)
{
lean_object* v_pos_1896_; lean_object* v___x_1898_; uint8_t v_isShared_1899_; uint8_t v_isSharedCheck_1914_; 
v_pos_1896_ = lean_ctor_get(v___x_1895_, 0);
v_isSharedCheck_1914_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1914_ == 0)
{
lean_object* v_unused_1915_; 
v_unused_1915_ = lean_ctor_get(v___x_1895_, 1);
lean_dec(v_unused_1915_);
v___x_1898_ = v___x_1895_;
v_isShared_1899_ = v_isSharedCheck_1914_;
goto v_resetjp_1897_;
}
else
{
lean_inc(v_pos_1896_);
lean_dec(v___x_1895_);
v___x_1898_ = lean_box(0);
v_isShared_1899_ = v_isSharedCheck_1914_;
goto v_resetjp_1897_;
}
v_resetjp_1897_:
{
lean_object* v_fst_1900_; lean_object* v_snd_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1913_; 
v_fst_1900_ = lean_ctor_get(v_pos_1896_, 0);
v_snd_1901_ = lean_ctor_get(v_pos_1896_, 1);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_pos_1896_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1903_ = v_pos_1896_;
v_isShared_1904_ = v_isSharedCheck_1913_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_snd_1901_);
lean_inc(v_fst_1900_);
lean_dec(v_pos_1896_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1913_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; lean_object* v___x_1907_; 
v___x_1905_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1900_, v_snd_1901_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 1, v___x_1905_);
v___x_1907_ = v___x_1903_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_fst_1900_);
lean_ctor_set(v_reuseFailAlloc_1912_, 1, v___x_1905_);
v___x_1907_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
lean_object* v___x_1908_; lean_object* v___x_1910_; 
v___x_1908_ = lean_box(0);
if (v_isShared_1899_ == 0)
{
lean_ctor_set(v___x_1898_, 1, v___x_1908_);
lean_ctor_set(v___x_1898_, 0, v___x_1907_);
v___x_1910_ = v___x_1898_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1907_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v___x_1908_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
}
}
else
{
lean_object* v_pos_1916_; lean_object* v_err_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1924_; 
v_pos_1916_ = lean_ctor_get(v___x_1895_, 0);
v_err_1917_ = lean_ctor_get(v___x_1895_, 1);
v_isSharedCheck_1924_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1924_ == 0)
{
v___x_1919_ = v___x_1895_;
v_isShared_1920_ = v_isSharedCheck_1924_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_err_1917_);
lean_inc(v_pos_1916_);
lean_dec(v___x_1895_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1924_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1922_; 
if (v_isShared_1920_ == 0)
{
v___x_1922_ = v___x_1919_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v_pos_1916_);
lean_ctor_set(v_reuseFailAlloc_1923_, 1, v_err_1917_);
v___x_1922_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
return v___x_1922_;
}
}
}
}
}
else
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__3));
v___x_1926_ = l_Std_Internal_Parsec_String_pstring(v___x_1925_, v_a_1804_);
if (lean_ptr_tag(v___x_1926_) == 0)
{
lean_object* v_pos_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1945_; 
v_pos_1927_ = lean_ctor_get(v___x_1926_, 0);
v_isSharedCheck_1945_ = !lean_is_exclusive(v___x_1926_);
if (v_isSharedCheck_1945_ == 0)
{
lean_object* v_unused_1946_; 
v_unused_1946_ = lean_ctor_get(v___x_1926_, 1);
lean_dec(v_unused_1946_);
v___x_1929_ = v___x_1926_;
v_isShared_1930_ = v_isSharedCheck_1945_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_pos_1927_);
lean_dec(v___x_1926_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1945_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v_fst_1931_; lean_object* v_snd_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1944_; 
v_fst_1931_ = lean_ctor_get(v_pos_1927_, 0);
v_snd_1932_ = lean_ctor_get(v_pos_1927_, 1);
v_isSharedCheck_1944_ = !lean_is_exclusive(v_pos_1927_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1934_ = v_pos_1927_;
v_isShared_1935_ = v_isSharedCheck_1944_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_snd_1932_);
lean_inc(v_fst_1931_);
lean_dec(v_pos_1927_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1944_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1936_; lean_object* v___x_1938_; 
v___x_1936_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1931_, v_snd_1932_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 1, v___x_1936_);
v___x_1938_ = v___x_1934_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_fst_1931_);
lean_ctor_set(v_reuseFailAlloc_1943_, 1, v___x_1936_);
v___x_1938_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
lean_object* v___x_1939_; lean_object* v___x_1941_; 
v___x_1939_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__4));
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 1, v___x_1939_);
lean_ctor_set(v___x_1929_, 0, v___x_1938_);
v___x_1941_ = v___x_1929_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v___x_1938_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v___x_1939_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
return v___x_1941_;
}
}
}
}
}
else
{
lean_object* v_pos_1947_; lean_object* v_err_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1955_; 
v_pos_1947_ = lean_ctor_get(v___x_1926_, 0);
v_err_1948_ = lean_ctor_get(v___x_1926_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1926_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1950_ = v___x_1926_;
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_err_1948_);
lean_inc(v_pos_1947_);
lean_dec(v___x_1926_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v___x_1953_; 
if (v_isShared_1951_ == 0)
{
v___x_1953_ = v___x_1950_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_pos_1947_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_err_1948_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
}
else
{
lean_object* v___x_1956_; lean_object* v___x_1957_; 
v___x_1956_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__5));
v___x_1957_ = l_Std_Internal_Parsec_String_pstring(v___x_1956_, v_a_1804_);
if (lean_ptr_tag(v___x_1957_) == 0)
{
lean_object* v_pos_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1976_; 
v_pos_1958_ = lean_ctor_get(v___x_1957_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1976_ == 0)
{
lean_object* v_unused_1977_; 
v_unused_1977_ = lean_ctor_get(v___x_1957_, 1);
lean_dec(v_unused_1977_);
v___x_1960_ = v___x_1957_;
v_isShared_1961_ = v_isSharedCheck_1976_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_pos_1958_);
lean_dec(v___x_1957_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1976_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v_fst_1962_; lean_object* v_snd_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_1975_; 
v_fst_1962_ = lean_ctor_get(v_pos_1958_, 0);
v_snd_1963_ = lean_ctor_get(v_pos_1958_, 1);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_pos_1958_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1965_ = v_pos_1958_;
v_isShared_1966_ = v_isSharedCheck_1975_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_snd_1963_);
lean_inc(v_fst_1962_);
lean_dec(v_pos_1958_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_1975_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v___x_1967_; lean_object* v___x_1969_; 
v___x_1967_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1962_, v_snd_1963_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 1, v___x_1967_);
v___x_1969_ = v___x_1965_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_fst_1962_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v___x_1967_);
v___x_1969_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
lean_object* v___x_1970_; lean_object* v___x_1972_; 
v___x_1970_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1970_, 0, v___x_1881_);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 1, v___x_1970_);
lean_ctor_set(v___x_1960_, 0, v___x_1969_);
v___x_1972_ = v___x_1960_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___x_1969_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v___x_1970_);
v___x_1972_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
return v___x_1972_;
}
}
}
}
}
else
{
lean_object* v_pos_1978_; lean_object* v_err_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1986_; 
v_pos_1978_ = lean_ctor_get(v___x_1957_, 0);
v_err_1979_ = lean_ctor_get(v___x_1957_, 1);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1981_ = v___x_1957_;
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_err_1979_);
lean_inc(v_pos_1978_);
lean_dec(v___x_1957_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1984_; 
if (v_isShared_1982_ == 0)
{
v___x_1984_ = v___x_1981_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_pos_1978_);
lean_ctor_set(v_reuseFailAlloc_1985_, 1, v_err_1979_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
}
else
{
lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_2003_; 
lean_inc(v_snd_1871_);
lean_inc(v_fst_1870_);
v_isSharedCheck_2003_ = !lean_is_exclusive(v_a_1804_);
if (v_isSharedCheck_2003_ == 0)
{
lean_object* v_unused_2004_; lean_object* v_unused_2005_; 
v_unused_2004_ = lean_ctor_get(v_a_1804_, 1);
lean_dec(v_unused_2004_);
v_unused_2005_ = lean_ctor_get(v_a_1804_, 0);
lean_dec(v_unused_2005_);
v___x_1988_ = v_a_1804_;
v_isShared_1989_ = v_isSharedCheck_2003_;
goto v_resetjp_1987_;
}
else
{
lean_dec(v_a_1804_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_2003_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1990_; lean_object* v_stop_1991_; uint8_t v_decide_1992_; 
v___x_1990_ = lean_string_utf8_next_fast(v_fst_1870_, v_snd_1871_);
lean_dec(v_snd_1871_);
v_stop_1991_ = l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(v_fst_1870_, v___x_1990_);
v_decide_1992_ = lean_nat_dec_eq(v_stop_1991_, v___x_1990_);
if (v_decide_1992_ == 0)
{
lean_object* v___x_1993_; lean_object* v___x_1995_; 
v___x_1993_ = lean_string_utf8_extract_fast(v_fst_1870_, v___x_1990_, v_stop_1991_);
if (v_isShared_1989_ == 0)
{
lean_ctor_set(v___x_1988_, 1, v_stop_1991_);
v___x_1995_ = v___x_1988_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v_fst_1870_);
lean_ctor_set(v_reuseFailAlloc_1997_, 1, v_stop_1991_);
v___x_1995_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1996_; 
v___x_1996_ = l_Lean_Json_Parser_strCore(v___x_1993_, v___x_1995_);
v___y_1840_ = v___x_1996_;
goto v___jp_1839_;
}
}
else
{
lean_object* v___x_1999_; 
lean_dec(v_stop_1991_);
if (v_isShared_1989_ == 0)
{
lean_ctor_set(v___x_1988_, 1, v___x_1990_);
v___x_1999_ = v___x_1988_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_fst_1870_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v___x_1990_);
v___x_1999_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_2000_ = ((lean_object*)(l_Lean_Json_Parser_finishSurrogatePair___closed__0));
v___x_2001_ = l_Lean_Json_Parser_strCore(v___x_2000_, v___x_1999_);
v___y_1840_ = v___x_2001_;
goto v___jp_1839_;
}
}
}
}
}
else
{
lean_object* v___x_2007_; uint8_t v_isShared_2008_; uint8_t v_isSharedCheck_2048_; 
lean_inc(v_snd_1871_);
lean_inc(v_fst_1870_);
v_isSharedCheck_2048_ = !lean_is_exclusive(v_a_1804_);
if (v_isSharedCheck_2048_ == 0)
{
lean_object* v_unused_2049_; lean_object* v_unused_2050_; 
v_unused_2049_ = lean_ctor_get(v_a_1804_, 1);
lean_dec(v_unused_2049_);
v_unused_2050_ = lean_ctor_get(v_a_1804_, 0);
lean_dec(v_unused_2050_);
v___x_2007_ = v_a_1804_;
v_isShared_2008_ = v_isSharedCheck_2048_;
goto v_resetjp_2006_;
}
else
{
lean_dec(v_a_1804_);
v___x_2007_ = lean_box(0);
v_isShared_2008_ = v_isSharedCheck_2048_;
goto v_resetjp_2006_;
}
v_resetjp_2006_:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2012_; 
v___x_2009_ = lean_string_utf8_next_fast(v_fst_1870_, v_snd_1871_);
lean_dec(v_snd_1871_);
v___x_2010_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1870_, v___x_2009_);
lean_inc(v___x_2010_);
lean_inc(v_fst_1870_);
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 1, v___x_2010_);
v___x_2012_ = v___x_2007_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_fst_1870_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v___x_2010_);
v___x_2012_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
uint8_t v_decide_2013_; 
v_decide_2013_ = lean_nat_dec_eq(v___x_2010_, v___x_1872_);
if (v_decide_2013_ == 0)
{
uint32_t v___x_2014_; uint32_t v___x_2015_; uint8_t v___x_2016_; 
v___x_2014_ = lean_string_utf8_get_fast(v_fst_1870_, v___x_2010_);
v___x_2015_ = 125;
v___x_2016_ = lean_uint32_dec_eq(v___x_2014_, v___x_2015_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
lean_dec(v___x_2010_);
lean_dec(v_fst_1870_);
v___x_2017_ = lean_unsigned_to_nat(1u);
v___x_2018_ = lean_nat_sub(v_depth_1803_, v___x_2017_);
v___x_2019_ = lean_box(1);
v___x_2020_ = l_Lean_Json_Parser_objectCore(v___x_2018_, v___x_2019_, v___x_2012_);
lean_dec(v___x_2018_);
if (lean_ptr_tag(v___x_2020_) == 0)
{
lean_object* v_pos_2021_; lean_object* v_res_2022_; lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2030_; 
v_pos_2021_ = lean_ctor_get(v___x_2020_, 0);
v_res_2022_ = lean_ctor_get(v___x_2020_, 1);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_2020_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2024_ = v___x_2020_;
v_isShared_2025_ = v_isSharedCheck_2030_;
goto v_resetjp_2023_;
}
else
{
lean_inc(v_res_2022_);
lean_inc(v_pos_2021_);
lean_dec(v___x_2020_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2030_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
lean_object* v___x_2026_; lean_object* v___x_2028_; 
v___x_2026_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2026_, 0, v_res_2022_);
if (v_isShared_2025_ == 0)
{
lean_ctor_set(v___x_2024_, 1, v___x_2026_);
v___x_2028_ = v___x_2024_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_pos_2021_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v___x_2026_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
else
{
lean_object* v_pos_2031_; lean_object* v_err_2032_; lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2039_; 
v_pos_2031_ = lean_ctor_get(v___x_2020_, 0);
v_err_2032_ = lean_ctor_get(v___x_2020_, 1);
v_isSharedCheck_2039_ = !lean_is_exclusive(v___x_2020_);
if (v_isSharedCheck_2039_ == 0)
{
v___x_2034_ = v___x_2020_;
v_isShared_2035_ = v_isSharedCheck_2039_;
goto v_resetjp_2033_;
}
else
{
lean_inc(v_err_2032_);
lean_inc(v_pos_2031_);
lean_dec(v___x_2020_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2039_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
lean_object* v___x_2037_; 
if (v_isShared_2035_ == 0)
{
v___x_2037_ = v___x_2034_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v_pos_2031_);
lean_ctor_set(v_reuseFailAlloc_2038_, 1, v_err_2032_);
v___x_2037_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
return v___x_2037_;
}
}
}
}
else
{
lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
lean_dec_ref(v___x_2012_);
v___x_2040_ = lean_string_utf8_next_fast(v_fst_1870_, v___x_2010_);
lean_dec(v___x_2010_);
v___x_2041_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1870_, v___x_2040_);
v___x_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2042_, 0, v_fst_1870_);
lean_ctor_set(v___x_2042_, 1, v___x_2041_);
v___x_2043_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__6));
v___x_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2042_);
lean_ctor_set(v___x_2044_, 1, v___x_2043_);
return v___x_2044_;
}
}
else
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
lean_dec(v___x_2010_);
lean_dec(v_fst_1870_);
v___x_2045_ = lean_box(0);
v___x_2046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2046_, 0, v___x_2012_);
lean_ctor_set(v___x_2046_, 1, v___x_2045_);
return v___x_2046_;
}
}
}
}
}
else
{
lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2094_; 
lean_inc(v_snd_1871_);
lean_inc(v_fst_1870_);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_a_1804_);
if (v_isSharedCheck_2094_ == 0)
{
lean_object* v_unused_2095_; lean_object* v_unused_2096_; 
v_unused_2095_ = lean_ctor_get(v_a_1804_, 1);
lean_dec(v_unused_2095_);
v_unused_2096_ = lean_ctor_get(v_a_1804_, 0);
lean_dec(v_unused_2096_);
v___x_2052_ = v_a_1804_;
v_isShared_2053_ = v_isSharedCheck_2094_;
goto v_resetjp_2051_;
}
else
{
lean_dec(v_a_1804_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2094_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2057_; 
v___x_2054_ = lean_string_utf8_next_fast(v_fst_1870_, v_snd_1871_);
lean_dec(v_snd_1871_);
v___x_2055_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1870_, v___x_2054_);
lean_inc(v___x_2055_);
lean_inc(v_fst_1870_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 1, v___x_2055_);
v___x_2057_ = v___x_2052_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_fst_1870_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v___x_2055_);
v___x_2057_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
uint8_t v_decide_2058_; 
v_decide_2058_ = lean_nat_dec_eq(v___x_2055_, v___x_1872_);
if (v_decide_2058_ == 0)
{
uint32_t v___x_2059_; uint32_t v___x_2060_; uint8_t v___x_2061_; 
v___x_2059_ = lean_string_utf8_get_fast(v_fst_1870_, v___x_2055_);
v___x_2060_ = 93;
v___x_2061_ = lean_uint32_dec_eq(v___x_2059_, v___x_2060_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
lean_dec(v___x_2055_);
lean_dec(v_fst_1870_);
v___x_2062_ = lean_unsigned_to_nat(1u);
v___x_2063_ = lean_nat_sub(v_depth_1803_, v___x_2062_);
v___x_2064_ = lean_unsigned_to_nat(4u);
v___x_2065_ = lean_mk_empty_array_with_capacity(v___x_2064_);
v___x_2066_ = l_Lean_Json_Parser_arrayCore(v___x_2063_, v___x_2065_, v___x_2057_);
lean_dec(v___x_2063_);
if (lean_ptr_tag(v___x_2066_) == 0)
{
lean_object* v_pos_2067_; lean_object* v_res_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2076_; 
v_pos_2067_ = lean_ctor_get(v___x_2066_, 0);
v_res_2068_ = lean_ctor_get(v___x_2066_, 1);
v_isSharedCheck_2076_ = !lean_is_exclusive(v___x_2066_);
if (v_isSharedCheck_2076_ == 0)
{
v___x_2070_ = v___x_2066_;
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_res_2068_);
lean_inc(v_pos_2067_);
lean_dec(v___x_2066_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2072_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2072_, 0, v_res_2068_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 1, v___x_2072_);
v___x_2074_ = v___x_2070_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v_pos_2067_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v___x_2072_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
return v___x_2074_;
}
}
}
else
{
lean_object* v_pos_2077_; lean_object* v_err_2078_; lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2085_; 
v_pos_2077_ = lean_ctor_get(v___x_2066_, 0);
v_err_2078_ = lean_ctor_get(v___x_2066_, 1);
v_isSharedCheck_2085_ = !lean_is_exclusive(v___x_2066_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2080_ = v___x_2066_;
v_isShared_2081_ = v_isSharedCheck_2085_;
goto v_resetjp_2079_;
}
else
{
lean_inc(v_err_2078_);
lean_inc(v_pos_2077_);
lean_dec(v___x_2066_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2085_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v___x_2083_; 
if (v_isShared_2081_ == 0)
{
v___x_2083_ = v___x_2080_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_pos_2077_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v_err_2078_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
return v___x_2083_;
}
}
}
}
else
{
lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; 
lean_dec_ref(v___x_2057_);
v___x_2086_ = lean_string_utf8_next_fast(v_fst_1870_, v___x_2055_);
lean_dec(v___x_2055_);
v___x_2087_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1870_, v___x_2086_);
v___x_2088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2088_, 0, v_fst_1870_);
lean_ctor_set(v___x_2088_, 1, v___x_2087_);
v___x_2089_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__8));
v___x_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2088_);
lean_ctor_set(v___x_2090_, 1, v___x_2089_);
return v___x_2090_;
}
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
lean_dec(v___x_2055_);
lean_dec(v_fst_1870_);
v___x_2091_ = lean_box(0);
v___x_2092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2057_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
return v___x_2092_;
}
}
}
}
}
v___jp_2097_:
{
lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = lean_nat_dec_eq(v_depth_1803_, v___x_2098_);
if (v___x_2099_ == 0)
{
goto v___jp_1877_;
}
else
{
lean_object* v___x_2100_; lean_object* v___x_2101_; 
v___x_2100_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__10));
v___x_2101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2101_, 0, v_a_1804_);
lean_ctor_set(v___x_2101_, 1, v___x_2100_);
return v___x_2101_;
}
}
}
else
{
lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2104_ = lean_box(0);
v___x_2105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2105_, 0, v_a_1804_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
return v___x_2105_;
}
v___jp_1805_:
{
lean_object* v___x_1806_; 
v___x_1806_ = l_Lean_Json_Parser_num(v_a_1804_);
if (lean_ptr_tag(v___x_1806_) == 0)
{
lean_object* v_pos_1807_; lean_object* v_res_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1826_; 
v_pos_1807_ = lean_ctor_get(v___x_1806_, 0);
v_res_1808_ = lean_ctor_get(v___x_1806_, 1);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1810_ = v___x_1806_;
v_isShared_1811_ = v_isSharedCheck_1826_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_res_1808_);
lean_inc(v_pos_1807_);
lean_dec(v___x_1806_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1826_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v_fst_1812_; lean_object* v_snd_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1825_; 
v_fst_1812_ = lean_ctor_get(v_pos_1807_, 0);
v_snd_1813_ = lean_ctor_get(v_pos_1807_, 1);
v_isSharedCheck_1825_ = !lean_is_exclusive(v_pos_1807_);
if (v_isSharedCheck_1825_ == 0)
{
v___x_1815_ = v_pos_1807_;
v_isShared_1816_ = v_isSharedCheck_1825_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_snd_1813_);
lean_inc(v_fst_1812_);
lean_dec(v_pos_1807_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1825_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1817_; lean_object* v___x_1819_; 
v___x_1817_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1812_, v_snd_1813_);
if (v_isShared_1816_ == 0)
{
lean_ctor_set(v___x_1815_, 1, v___x_1817_);
v___x_1819_ = v___x_1815_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_fst_1812_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v___x_1817_);
v___x_1819_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
lean_object* v___x_1820_; lean_object* v___x_1822_; 
v___x_1820_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1820_, 0, v_res_1808_);
if (v_isShared_1811_ == 0)
{
lean_ctor_set(v___x_1810_, 1, v___x_1820_);
lean_ctor_set(v___x_1810_, 0, v___x_1819_);
v___x_1822_ = v___x_1810_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v___x_1819_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v___x_1820_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
}
}
else
{
lean_object* v_pos_1827_; lean_object* v_err_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1835_; 
v_pos_1827_ = lean_ctor_get(v___x_1806_, 0);
v_err_1828_ = lean_ctor_get(v___x_1806_, 1);
v_isSharedCheck_1835_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1830_ = v___x_1806_;
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_err_1828_);
lean_inc(v_pos_1827_);
lean_dec(v___x_1806_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1833_; 
if (v_isShared_1831_ == 0)
{
v___x_1833_ = v___x_1830_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_pos_1827_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v_err_1828_);
v___x_1833_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
return v___x_1833_;
}
}
}
}
v___jp_1836_:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1837_ = ((lean_object*)(l_Lean_Json_Parser_anyCore___closed__1));
v___x_1838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1838_, 0, v_a_1804_);
lean_ctor_set(v___x_1838_, 1, v___x_1837_);
return v___x_1838_;
}
v___jp_1839_:
{
if (lean_ptr_tag(v___y_1840_) == 0)
{
lean_object* v_pos_1841_; lean_object* v_res_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1860_; 
v_pos_1841_ = lean_ctor_get(v___y_1840_, 0);
v_res_1842_ = lean_ctor_get(v___y_1840_, 1);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___y_1840_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1844_ = v___y_1840_;
v_isShared_1845_ = v_isSharedCheck_1860_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_res_1842_);
lean_inc(v_pos_1841_);
lean_dec(v___y_1840_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1860_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
lean_object* v_fst_1846_; lean_object* v_snd_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1859_; 
v_fst_1846_ = lean_ctor_get(v_pos_1841_, 0);
v_snd_1847_ = lean_ctor_get(v_pos_1841_, 1);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_pos_1841_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1849_ = v_pos_1841_;
v_isShared_1850_ = v_isSharedCheck_1859_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_snd_1847_);
lean_inc(v_fst_1846_);
lean_dec(v_pos_1841_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1859_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1851_; lean_object* v___x_1853_; 
v___x_1851_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_1846_, v_snd_1847_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 1, v___x_1851_);
v___x_1853_ = v___x_1849_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_fst_1846_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v___x_1851_);
v___x_1853_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
lean_object* v___x_1854_; lean_object* v___x_1856_; 
v___x_1854_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1854_, 0, v_res_1842_);
if (v_isShared_1845_ == 0)
{
lean_ctor_set(v___x_1844_, 1, v___x_1854_);
lean_ctor_set(v___x_1844_, 0, v___x_1853_);
v___x_1856_ = v___x_1844_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v___x_1854_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
}
}
else
{
lean_object* v_pos_1861_; lean_object* v_err_1862_; lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1869_; 
v_pos_1861_ = lean_ctor_get(v___y_1840_, 0);
v_err_1862_ = lean_ctor_get(v___y_1840_, 1);
v_isSharedCheck_1869_ = !lean_is_exclusive(v___y_1840_);
if (v_isSharedCheck_1869_ == 0)
{
v___x_1864_ = v___y_1840_;
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
else
{
lean_inc(v_err_1862_);
lean_inc(v_pos_1861_);
lean_dec(v___y_1840_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1867_; 
if (v_isShared_1865_ == 0)
{
v___x_1867_ = v___x_1864_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_pos_1861_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_err_1862_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_arrayCore(lean_object* v_depth_2106_, lean_object* v_acc_2107_, lean_object* v_a_2108_){
_start:
{
lean_object* v___x_2109_; 
v___x_2109_ = l_Lean_Json_Parser_anyCore(v_depth_2106_, v_a_2108_);
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v_pos_2110_; lean_object* v_res_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2155_; 
v_pos_2110_ = lean_ctor_get(v___x_2109_, 0);
v_res_2111_ = lean_ctor_get(v___x_2109_, 1);
v_isSharedCheck_2155_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2155_ == 0)
{
v___x_2113_ = v___x_2109_;
v_isShared_2114_ = v_isSharedCheck_2155_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_res_2111_);
lean_inc(v_pos_2110_);
lean_dec(v___x_2109_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2155_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v_fst_2115_; lean_object* v_snd_2116_; lean_object* v___x_2117_; uint8_t v_decide_2118_; 
v_fst_2115_ = lean_ctor_get(v_pos_2110_, 0);
v_snd_2116_ = lean_ctor_get(v_pos_2110_, 1);
v___x_2117_ = lean_string_utf8_byte_size(v_fst_2115_);
v_decide_2118_ = lean_nat_dec_eq(v_snd_2116_, v___x_2117_);
if (v_decide_2118_ == 0)
{
lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2148_; 
lean_inc(v_snd_2116_);
lean_inc(v_fst_2115_);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_pos_2110_);
if (v_isSharedCheck_2148_ == 0)
{
lean_object* v_unused_2149_; lean_object* v_unused_2150_; 
v_unused_2149_ = lean_ctor_get(v_pos_2110_, 1);
lean_dec(v_unused_2149_);
v_unused_2150_ = lean_ctor_get(v_pos_2110_, 0);
lean_dec(v_unused_2150_);
v___x_2120_ = v_pos_2110_;
v_isShared_2121_ = v_isSharedCheck_2148_;
goto v_resetjp_2119_;
}
else
{
lean_dec(v_pos_2110_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2148_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; uint32_t v___x_2123_; lean_object* v___x_2124_; uint32_t v___x_2125_; uint8_t v___x_2126_; 
v___x_2122_ = lean_array_push(v_acc_2107_, v_res_2111_);
v___x_2123_ = lean_string_utf8_get_fast(v_fst_2115_, v_snd_2116_);
v___x_2124_ = lean_string_utf8_next_fast(v_fst_2115_, v_snd_2116_);
lean_dec(v_snd_2116_);
v___x_2125_ = 93;
v___x_2126_ = lean_uint32_dec_eq(v___x_2123_, v___x_2125_);
if (v___x_2126_ == 0)
{
uint32_t v___x_2127_; uint8_t v___x_2128_; 
v___x_2127_ = 44;
v___x_2128_ = lean_uint32_dec_eq(v___x_2123_, v___x_2127_);
if (v___x_2128_ == 0)
{
lean_object* v___x_2130_; 
lean_dec_ref(v___x_2122_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___x_2124_);
v___x_2130_ = v___x_2120_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v_fst_2115_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v___x_2124_);
v___x_2130_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
lean_object* v___x_2131_; lean_object* v___x_2133_; 
v___x_2131_ = ((lean_object*)(l_Lean_Json_Parser_arrayCore___closed__1));
if (v_isShared_2114_ == 0)
{
lean_ctor_set_tag(v___x_2113_, 1);
lean_ctor_set(v___x_2113_, 1, v___x_2131_);
lean_ctor_set(v___x_2113_, 0, v___x_2130_);
v___x_2133_ = v___x_2113_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v___x_2130_);
lean_ctor_set(v_reuseFailAlloc_2134_, 1, v___x_2131_);
v___x_2133_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
return v___x_2133_;
}
}
}
else
{
lean_object* v___x_2136_; lean_object* v___x_2138_; 
lean_del_object(v___x_2113_);
v___x_2136_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_2115_, v___x_2124_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___x_2136_);
v___x_2138_ = v___x_2120_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v_fst_2115_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v___x_2136_);
v___x_2138_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
v_acc_2107_ = v___x_2122_;
v_a_2108_ = v___x_2138_;
goto _start;
}
}
}
else
{
lean_object* v___x_2141_; lean_object* v___x_2143_; 
v___x_2141_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_2115_, v___x_2124_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___x_2141_);
v___x_2143_ = v___x_2120_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_fst_2115_);
lean_ctor_set(v_reuseFailAlloc_2147_, 1, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_object* v___x_2145_; 
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v___x_2122_);
lean_ctor_set(v___x_2113_, 0, v___x_2143_);
v___x_2145_ = v___x_2113_;
goto v_reusejp_2144_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v___x_2122_);
v___x_2145_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2144_;
}
v_reusejp_2144_:
{
return v___x_2145_;
}
}
}
}
}
else
{
lean_object* v___x_2151_; lean_object* v___x_2153_; 
lean_dec(v_res_2111_);
lean_dec_ref(v_acc_2107_);
v___x_2151_ = lean_box(0);
if (v_isShared_2114_ == 0)
{
lean_ctor_set_tag(v___x_2113_, 1);
lean_ctor_set(v___x_2113_, 1, v___x_2151_);
v___x_2153_ = v___x_2113_;
goto v_reusejp_2152_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v_pos_2110_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v___x_2151_);
v___x_2153_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2152_;
}
v_reusejp_2152_:
{
return v___x_2153_;
}
}
}
}
else
{
lean_object* v_pos_2156_; lean_object* v_err_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2164_; 
lean_dec_ref(v_acc_2107_);
v_pos_2156_ = lean_ctor_get(v___x_2109_, 0);
v_err_2157_ = lean_ctor_get(v___x_2109_, 1);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2159_ = v___x_2109_;
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_err_2157_);
lean_inc(v_pos_2156_);
lean_dec(v___x_2109_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2162_; 
if (v_isShared_2160_ == 0)
{
v___x_2162_ = v___x_2159_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v_pos_2156_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v_err_2157_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_arrayCore___boxed(lean_object* v_depth_2165_, lean_object* v_acc_2166_, lean_object* v_a_2167_){
_start:
{
lean_object* v_res_2168_; 
v_res_2168_ = l_Lean_Json_Parser_arrayCore(v_depth_2165_, v_acc_2166_, v_a_2167_);
lean_dec(v_depth_2165_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_objectCore___boxed(lean_object* v_depth_2169_, lean_object* v_kvs_2170_, lean_object* v_a_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l_Lean_Json_Parser_objectCore(v_depth_2169_, v_kvs_2170_, v_a_2171_);
lean_dec(v_depth_2169_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_anyCore___boxed(lean_object* v_depth_2173_, lean_object* v_a_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Lean_Json_Parser_anyCore(v_depth_2173_, v_a_2174_);
lean_dec(v_depth_2173_);
return v_res_2175_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2(lean_object* v_00_u03b2_2176_, lean_object* v_k_2177_, lean_object* v_t_2178_){
_start:
{
uint8_t v___x_2179_; 
v___x_2179_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___redArg(v_k_2177_, v_t_2178_);
return v___x_2179_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2___boxed(lean_object* v_00_u03b2_2180_, lean_object* v_k_2181_, lean_object* v_t_2182_){
_start:
{
uint8_t v_res_2183_; lean_object* v_r_2184_; 
v_res_2183_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Json_Parser_objectCore_spec__2(v_00_u03b2_2180_, v_k_2181_, v_t_2182_);
lean_dec(v_t_2182_);
lean_dec_ref(v_k_2181_);
v_r_2184_ = lean_box(v_res_2183_);
return v_r_2184_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3(lean_object* v_00_u03b2_2185_, lean_object* v_msg_2186_){
_start:
{
lean_object* v___x_2187_; 
v___x_2187_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3_spec__3___redArg(v_msg_2186_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3(lean_object* v_00_u03b2_2188_, lean_object* v_k_2189_, lean_object* v_v_2190_, lean_object* v_t_2191_){
_start:
{
lean_object* v___x_2192_; 
v___x_2192_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_Parser_objectCore_spec__3___redArg(v_k_2189_, v_v_2190_, v_t_2191_);
return v___x_2192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Parser_any(lean_object* v_a_2196_){
_start:
{
lean_object* v_fst_2197_; lean_object* v_snd_2198_; lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2223_; 
v_fst_2197_ = lean_ctor_get(v_a_2196_, 0);
v_snd_2198_ = lean_ctor_get(v_a_2196_, 1);
v_isSharedCheck_2223_ = !lean_is_exclusive(v_a_2196_);
if (v_isSharedCheck_2223_ == 0)
{
v___x_2200_ = v_a_2196_;
v_isShared_2201_ = v_isSharedCheck_2223_;
goto v_resetjp_2199_;
}
else
{
lean_inc(v_snd_2198_);
lean_inc(v_fst_2197_);
lean_dec(v_a_2196_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2223_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2202_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_2197_, v_snd_2198_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 1, v___x_2202_);
v___x_2204_ = v___x_2200_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v_fst_2197_);
lean_ctor_set(v_reuseFailAlloc_2222_, 1, v___x_2202_);
v___x_2204_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2205_ = lean_unsigned_to_nat(10000u);
v___x_2206_ = l_Lean_Json_Parser_anyCore(v___x_2205_, v___x_2204_);
if (lean_ptr_tag(v___x_2206_) == 0)
{
lean_object* v_pos_2207_; lean_object* v_fst_2208_; lean_object* v_snd_2209_; lean_object* v___x_2210_; uint8_t v_decide_2211_; 
v_pos_2207_ = lean_ctor_get(v___x_2206_, 0);
v_fst_2208_ = lean_ctor_get(v_pos_2207_, 0);
v_snd_2209_ = lean_ctor_get(v_pos_2207_, 1);
v___x_2210_ = lean_string_utf8_byte_size(v_fst_2208_);
v_decide_2211_ = lean_nat_dec_eq(v_snd_2209_, v___x_2210_);
if (v_decide_2211_ == 0)
{
lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2219_; 
lean_inc(v_pos_2207_);
v_isSharedCheck_2219_ = !lean_is_exclusive(v___x_2206_);
if (v_isSharedCheck_2219_ == 0)
{
lean_object* v_unused_2220_; lean_object* v_unused_2221_; 
v_unused_2220_ = lean_ctor_get(v___x_2206_, 1);
lean_dec(v_unused_2220_);
v_unused_2221_ = lean_ctor_get(v___x_2206_, 0);
lean_dec(v_unused_2221_);
v___x_2213_ = v___x_2206_;
v_isShared_2214_ = v_isSharedCheck_2219_;
goto v_resetjp_2212_;
}
else
{
lean_dec(v___x_2206_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2219_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2215_; lean_object* v___x_2217_; 
v___x_2215_ = ((lean_object*)(l_Lean_Json_Parser_any___closed__1));
if (v_isShared_2214_ == 0)
{
lean_ctor_set_tag(v___x_2213_, 1);
lean_ctor_set(v___x_2213_, 1, v___x_2215_);
v___x_2217_ = v___x_2213_;
goto v_reusejp_2216_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v_pos_2207_);
lean_ctor_set(v_reuseFailAlloc_2218_, 1, v___x_2215_);
v___x_2217_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2216_;
}
v_reusejp_2216_:
{
return v___x_2217_;
}
}
}
else
{
return v___x_2206_;
}
}
else
{
return v___x_2206_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_parse(lean_object* v_s_2224_){
_start:
{
lean_object* v___x_2225_; 
v___x_2225_ = lean_alloc_closure((void*)(l_Lean_Json_Parser_any), 1, 0);
return l_Std_Internal_Parsec_String_Parser_run___redArg(v___x_2225_, v_s_2224_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_parse___boxed(lean_object* v_s_2228_){
_start:
{
lean_object* v_res_2229_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_s_2228_);
v_res_2229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2229_, 0, _res.v0);
}
return v_res_2229_;
}
}
lean_object* runtime_initialize_Lean_Data_Json_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Json_Parser(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Json_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Json_Parser_escapedChar___boxed__const__1 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__1();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__1);
l_Lean_Json_Parser_escapedChar___boxed__const__2 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__2();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__2);
l_Lean_Json_Parser_escapedChar___boxed__const__3 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__3();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__3);
l_Lean_Json_Parser_escapedChar___boxed__const__4 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__4();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__4);
l_Lean_Json_Parser_escapedChar___boxed__const__5 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__5();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__5);
l_Lean_Json_Parser_escapedChar___boxed__const__6 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__6();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__6);
l_Lean_Json_Parser_escapedChar___boxed__const__7 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__7();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__7);
l_Lean_Json_Parser_escapedChar___boxed__const__8 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__8();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__8);
l_Lean_Json_Parser_escapedChar___boxed__const__9 = _init_l_Lean_Json_Parser_escapedChar___boxed__const__9();
lean_mark_persistent(l_Lean_Json_Parser_escapedChar___boxed__const__9);
l_Lean_Json_Parser_maxDepth = _init_l_Lean_Json_Parser_maxDepth();
lean_mark_persistent(l_Lean_Json_Parser_maxDepth);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Json_Parser(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json_Basic(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* initialize_Init_Data_String_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Json_Parser(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Json_Parser(builtin);
}
#ifdef __cplusplus
}
#endif
