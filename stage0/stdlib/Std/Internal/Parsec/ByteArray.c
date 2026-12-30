// Lean compiler output
// Module: Std.Internal.Parsec.ByteArray
// Imports: public import Std.Internal.Parsec.Basic public import Init.Data.String.Basic public import Std.Data.ByteSlice import Init.Omega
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
lean_object* l_ByteArray_mkIterator(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_ByteArray_toByteSlice(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
uint8_t lean_uint32_to_uint8(uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_ByteArray_Iterator_remainingBytes(lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__1(lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__4(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__0_value;
static const lean_closure_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__1_value;
static const lean_closure_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__2 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__2_value;
static const lean_closure_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__3 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__3_value;
static const lean_closure_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__4, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__4 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__4_value;
static const lean_closure_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__5 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__5_value;
static const lean_ctor_object l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__0_value),((lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__1_value),((lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__2_value),((lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__3_value),((lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__4_value),((lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__5_value)}};
static const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__6 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__6_value;
LEAN_EXPORT const lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___closed__6_value;
static const lean_string_object l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "offset "};
static const lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unexpected end of input"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__2_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_pbyte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "expected: '"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_pbyte___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_pbyte___closed__0_value;
static const lean_string_object l_Std_Internal_Parsec_ByteArray_pbyte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_pbyte___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_pbyte___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pbyte(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pbyte___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByte(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByte___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected byte "};
static const lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__0 = (const lean_object*)&l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__0_value;
static const lean_string_object l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ", got "};
static const lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__1 = (const lean_object*)&l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipBytes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipBytes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pstring(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipString(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_pByteChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Internal_Parsec_ByteArray_pByteChar___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_pByteChar___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pByteChar(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pByteChar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByteChar(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByteChar___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_digit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "digit expected"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_digit___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_digit___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_ByteArray_digit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_ByteArray_digit___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_ByteArray_digit___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_digit___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_digit(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitToNat(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitToNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitsCore_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitsCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_digits(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_hexDigit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "hex digit expected"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_hexDigit___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_hexDigit___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_ByteArray_hexDigit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_ByteArray_hexDigit___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_ByteArray_hexDigit___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_hexDigit___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_hexDigit(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_octDigit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "octal digit expected"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_octDigit___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_octDigit___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_ByteArray_octDigit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_ByteArray_octDigit___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_ByteArray_octDigit___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_octDigit___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_octDigit(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ASCII letter expected"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_asciiLetter(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipWs(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_ws(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_take(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_take___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhile(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntil(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipWhile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipUntil(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected at least one char"};
static const lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntilUpTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntilUpTo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileAtMost(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileAtMost___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhile1AtMost(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhile1AtMost___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipWhileUpTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipWhileUpTo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipUntilUpTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipUntilUpTo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0(lean_object* v_it_1_){
_start:
{
lean_object* v_idx_2_; 
v_idx_2_ = lean_ctor_get(v_it_1_, 1);
lean_inc(v_idx_2_);
return v_idx_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0___boxed(lean_object* v_it_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0(v_it_3_);
lean_dec_ref(v_it_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__1(lean_object* v_it_5_){
_start:
{
lean_object* v_array_6_; lean_object* v_idx_7_; lean_object* v___x_9_; uint8_t v_isShared_10_; uint8_t v_isSharedCheck_16_; 
v_array_6_ = lean_ctor_get(v_it_5_, 0);
v_idx_7_ = lean_ctor_get(v_it_5_, 1);
v_isSharedCheck_16_ = !lean_is_exclusive(v_it_5_);
if (v_isSharedCheck_16_ == 0)
{
v___x_9_ = v_it_5_;
v_isShared_10_ = v_isSharedCheck_16_;
goto v_resetjp_8_;
}
else
{
lean_inc(v_idx_7_);
lean_inc(v_array_6_);
lean_dec(v_it_5_);
v___x_9_ = lean_box(0);
v_isShared_10_ = v_isSharedCheck_16_;
goto v_resetjp_8_;
}
v_resetjp_8_:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_14_; 
v___x_11_ = lean_unsigned_to_nat(1u);
v___x_12_ = lean_nat_add(v_idx_7_, v___x_11_);
lean_dec(v_idx_7_);
if (v_isShared_10_ == 0)
{
lean_ctor_set(v___x_9_, 1, v___x_12_);
v___x_14_ = v___x_9_;
goto v_reusejp_13_;
}
else
{
lean_object* v_reuseFailAlloc_15_; 
v_reuseFailAlloc_15_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_15_, 0, v_array_6_);
lean_ctor_set(v_reuseFailAlloc_15_, 1, v___x_12_);
v___x_14_ = v_reuseFailAlloc_15_;
goto v_reusejp_13_;
}
v_reusejp_13_:
{
return v___x_14_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2(lean_object* v_it_17_){
_start:
{
lean_object* v_array_18_; lean_object* v_idx_19_; lean_object* v___x_20_; uint8_t v___x_21_; 
v_array_18_ = lean_ctor_get(v_it_17_, 0);
v_idx_19_ = lean_ctor_get(v_it_17_, 1);
v___x_20_ = lean_byte_array_size(v_array_18_);
v___x_21_ = lean_nat_dec_lt(v_idx_19_, v___x_20_);
if (v___x_21_ == 0)
{
uint8_t v___x_22_; 
v___x_22_ = 0;
return v___x_22_;
}
else
{
uint8_t v___x_23_; 
v___x_23_ = lean_byte_array_fget(v_array_18_, v_idx_19_);
return v___x_23_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2___boxed(lean_object* v_it_24_){
_start:
{
uint8_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2(v_it_24_);
lean_dec_ref(v_it_24_);
v_r_26_ = lean_box(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3(lean_object* v_it_27_){
_start:
{
lean_object* v_array_28_; lean_object* v_idx_29_; lean_object* v___x_30_; uint8_t v___x_31_; 
v_array_28_ = lean_ctor_get(v_it_27_, 0);
v_idx_29_ = lean_ctor_get(v_it_27_, 1);
v___x_30_ = lean_byte_array_size(v_array_28_);
v___x_31_ = lean_nat_dec_lt(v_idx_29_, v___x_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3___boxed(lean_object* v_it_32_){
_start:
{
uint8_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3(v_it_32_);
lean_dec_ref(v_it_32_);
v_r_34_ = lean_box(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__4(lean_object* v_it_35_, lean_object* v___y_36_){
_start:
{
lean_object* v_array_37_; lean_object* v_idx_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_47_; 
v_array_37_ = lean_ctor_get(v_it_35_, 0);
v_idx_38_ = lean_ctor_get(v_it_35_, 1);
v_isSharedCheck_47_ = !lean_is_exclusive(v_it_35_);
if (v_isSharedCheck_47_ == 0)
{
v___x_40_ = v_it_35_;
v_isShared_41_ = v_isSharedCheck_47_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_idx_38_);
lean_inc(v_array_37_);
lean_dec(v_it_35_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_47_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_nat_add(v_idx_38_, v___x_42_);
lean_dec(v_idx_38_);
if (v_isShared_41_ == 0)
{
lean_ctor_set(v___x_40_, 1, v___x_43_);
v___x_45_ = v___x_40_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_array_37_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v___x_43_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5(lean_object* v_it_48_, lean_object* v___y_49_){
_start:
{
lean_object* v_array_50_; lean_object* v_idx_51_; uint8_t v___x_52_; 
v_array_50_ = lean_ctor_get(v_it_48_, 0);
v_idx_51_ = lean_ctor_get(v_it_48_, 1);
v___x_52_ = lean_byte_array_fget(v_array_50_, v_idx_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5___boxed(lean_object* v_it_53_, lean_object* v___y_54_){
_start:
{
uint8_t v_res_55_; lean_object* v_r_56_; 
v_res_55_ = l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5(v_it_53_, v___y_54_);
lean_dec_ref(v_it_53_);
v_r_56_ = lean_box(v_res_55_);
return v_r_56_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object* v_p_74_, lean_object* v_arr_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = l_ByteArray_mkIterator(v_arr_75_);
v___x_77_ = lean_apply_1(v_p_74_, v___x_76_);
if (lean_ptr_tag(v___x_77_) == 0)
{
lean_object* v_res_78_; uint8_t v_tag_79_; 
v_res_78_ = lean_ctor_get(v___x_77_, 1);
lean_inc(v_res_78_);
lean_dec_ref_known(v___x_77_, 2);
v_tag_79_ = 1;
struct lean_results_1 _res = {v_res_78_, v_tag_79_};
return _res;
}
else
{
lean_object* v_pos_80_; lean_object* v_err_81_; lean_object* v_idx_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___y_93_; 
v_pos_80_ = lean_ctor_get(v___x_77_, 0);
lean_inc(v_pos_80_);
v_err_81_ = lean_ctor_get(v___x_77_, 1);
lean_inc(v_err_81_);
lean_dec_ref_known(v___x_77_, 2);
v_idx_82_ = lean_ctor_get(v_pos_80_, 1);
lean_inc(v_idx_82_);
lean_dec(v_pos_80_);
v___x_83_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__0));
v___x_84_ = l_Nat_reprFast(v_idx_82_);
lean_dec(v_idx_82_);
v___x_85_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
v___x_86_ = l_Std_Format_defWidth;
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = l_Std_Format_pretty(v___x_85_, v___x_86_, v___x_87_, v___x_87_);
v___x_89_ = lean_string_append(v___x_83_, v___x_88_);
lean_dec_ref(v___x_88_);
v___x_90_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__1));
v___x_91_ = lean_string_append(v___x_89_, v___x_90_);
if (!lean_is_scalar(v_err_81_))
{
lean_object* v_s_97_; 
v_s_97_ = lean_ctor_get(v_err_81_, 0);
lean_inc_ref(v_s_97_);
lean_dec_ref_known(v_err_81_, 1);
v___y_93_ = v_s_97_;
goto v___jp_92_;
}
else
{
lean_object* v___x_96_; 
v___x_96_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___closed__2));
v___y_93_ = v___x_96_;
goto v___jp_92_;
}
v___jp_92_:
{
lean_object* v___x_94_; uint8_t v_tag_95_; 
v___x_94_ = lean_string_append(v___x_91_, v___y_93_);
lean_dec_ref(v___y_93_);
v_tag_95_ = 0;
struct lean_results_1 _res = {v___x_94_, v_tag_95_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg___boxed(lean_object* v_p_98_, lean_object* v_arr_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v_p_98_, v_arr_99_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run(lean_object* v_00_u03b1_101_, lean_object* v_p_102_, lean_object* v_arr_103_){
_start:
{
return l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v_p_102_, v_arr_103_);
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___boxed(lean_object* v_00_u03b1_106_, lean_object* v_p_107_, lean_object* v_arr_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run(v_00_u03b1_106_, v_p_107_, v_arr_108_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pbyte(uint8_t v_b_112_, lean_object* v_it_113_){
_start:
{
lean_object* v_array_114_; lean_object* v_idx_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v_array_114_ = lean_ctor_get(v_it_113_, 0);
v_idx_115_ = lean_ctor_get(v_it_113_, 1);
v___x_116_ = lean_byte_array_size(v_array_114_);
v___x_117_ = lean_nat_dec_lt(v_idx_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_box(0);
v___x_119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_119_, 0, v_it_113_);
lean_ctor_set(v___x_119_, 1, v___x_118_);
return v___x_119_;
}
else
{
uint8_t v_got_120_; uint8_t v___x_121_; 
v_got_120_ = lean_byte_array_fget(v_array_114_, v_idx_115_);
v___x_121_ = lean_uint8_dec_eq(v_got_120_, v_b_112_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_122_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__0));
v___x_123_ = lean_uint8_to_nat(v_b_112_);
v___x_124_ = l_Nat_reprFast(v___x_123_);
v___x_125_ = lean_string_append(v___x_122_, v___x_124_);
lean_dec_ref(v___x_124_);
v___x_126_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__1));
v___x_127_ = lean_string_append(v___x_125_, v___x_126_);
v___x_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
v___x_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_129_, 0, v_it_113_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
return v___x_129_;
}
else
{
lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_140_; 
lean_inc(v_idx_115_);
lean_inc_ref(v_array_114_);
v_isSharedCheck_140_ = !lean_is_exclusive(v_it_113_);
if (v_isSharedCheck_140_ == 0)
{
lean_object* v_unused_141_; lean_object* v_unused_142_; 
v_unused_141_ = lean_ctor_get(v_it_113_, 1);
lean_dec(v_unused_141_);
v_unused_142_ = lean_ctor_get(v_it_113_, 0);
lean_dec(v_unused_142_);
v___x_131_ = v_it_113_;
v_isShared_132_ = v_isSharedCheck_140_;
goto v_resetjp_130_;
}
else
{
lean_dec(v_it_113_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_140_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_136_; 
v___x_133_ = lean_unsigned_to_nat(1u);
v___x_134_ = lean_nat_add(v_idx_115_, v___x_133_);
lean_dec(v_idx_115_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 1, v___x_134_);
v___x_136_ = v___x_131_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_array_114_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_134_);
v___x_136_ = v_reuseFailAlloc_139_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = lean_box(v_got_120_);
v___x_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_136_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
return v___x_138_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pbyte___boxed(lean_object* v_b_143_, lean_object* v_it_144_){
_start:
{
uint8_t v_b_boxed_145_; lean_object* v_res_146_; 
v_b_boxed_145_ = lean_unbox(v_b_143_);
v_res_146_ = l_Std_Internal_Parsec_ByteArray_pbyte(v_b_boxed_145_, v_it_144_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByte(uint8_t v_b_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_array_149_; lean_object* v_idx_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v_array_149_ = lean_ctor_get(v_a_148_, 0);
v_idx_150_ = lean_ctor_get(v_a_148_, 1);
v___x_151_ = lean_byte_array_size(v_array_149_);
v___x_152_ = lean_nat_dec_lt(v_idx_150_, v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_box(0);
v___x_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_154_, 0, v_a_148_);
lean_ctor_set(v___x_154_, 1, v___x_153_);
return v___x_154_;
}
else
{
uint8_t v_got_155_; uint8_t v___x_156_; 
v_got_155_ = lean_byte_array_fget(v_array_149_, v_idx_150_);
v___x_156_ = lean_uint8_dec_eq(v_got_155_, v_b_147_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_157_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__0));
v___x_158_ = lean_uint8_to_nat(v_b_147_);
v___x_159_ = l_Nat_reprFast(v___x_158_);
v___x_160_ = lean_string_append(v___x_157_, v___x_159_);
lean_dec_ref(v___x_159_);
v___x_161_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__1));
v___x_162_ = lean_string_append(v___x_160_, v___x_161_);
v___x_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
v___x_164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_164_, 0, v_a_148_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
return v___x_164_;
}
else
{
lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_175_; 
lean_inc(v_idx_150_);
lean_inc_ref(v_array_149_);
v_isSharedCheck_175_ = !lean_is_exclusive(v_a_148_);
if (v_isSharedCheck_175_ == 0)
{
lean_object* v_unused_176_; lean_object* v_unused_177_; 
v_unused_176_ = lean_ctor_get(v_a_148_, 1);
lean_dec(v_unused_176_);
v_unused_177_ = lean_ctor_get(v_a_148_, 0);
lean_dec(v_unused_177_);
v___x_166_ = v_a_148_;
v_isShared_167_ = v_isSharedCheck_175_;
goto v_resetjp_165_;
}
else
{
lean_dec(v_a_148_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_175_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_168_ = lean_unsigned_to_nat(1u);
v___x_169_ = lean_nat_add(v_idx_150_, v___x_168_);
lean_dec(v_idx_150_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v___x_169_);
v___x_171_ = v___x_166_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_array_149_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v___x_169_);
v___x_171_ = v_reuseFailAlloc_174_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_172_ = lean_box(0);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_171_);
lean_ctor_set(v___x_173_, 1, v___x_172_);
return v___x_173_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByte___boxed(lean_object* v_b_178_, lean_object* v_a_179_){
_start:
{
uint8_t v_b_boxed_180_; lean_object* v_res_181_; 
v_b_boxed_180_ = lean_unbox(v_b_178_);
v_res_181_ = l_Std_Internal_Parsec_ByteArray_skipByte(v_b_boxed_180_, v_a_179_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go(lean_object* v_arr_184_, lean_object* v_idx_185_, lean_object* v_it_186_){
_start:
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_byte_array_size(v_arr_184_);
v___x_188_ = lean_nat_dec_lt(v_idx_185_, v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; 
lean_dec(v_idx_185_);
v___x_189_ = lean_box(0);
v___x_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_190_, 0, v_it_186_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
return v___x_190_;
}
else
{
lean_object* v_array_191_; lean_object* v_idx_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v_array_191_ = lean_ctor_get(v_it_186_, 0);
v_idx_192_ = lean_ctor_get(v_it_186_, 1);
v___x_193_ = lean_byte_array_size(v_array_191_);
v___x_194_ = lean_nat_dec_lt(v_idx_192_, v___x_193_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; lean_object* v___x_196_; 
lean_dec(v_idx_185_);
v___x_195_ = lean_box(0);
v___x_196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_196_, 0, v_it_186_);
lean_ctor_set(v___x_196_, 1, v___x_195_);
return v___x_196_;
}
else
{
uint8_t v_got_197_; uint8_t v_want_198_; uint8_t v___x_199_; 
v_got_197_ = lean_byte_array_fget(v_array_191_, v_idx_192_);
v_want_198_ = lean_byte_array_fget(v_arr_184_, v_idx_185_);
v___x_199_ = lean_uint8_dec_eq(v_got_197_, v_want_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
lean_dec(v_idx_185_);
v___x_200_ = ((lean_object*)(l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__0));
v___x_201_ = lean_uint8_to_nat(v_want_198_);
v___x_202_ = l_Nat_reprFast(v___x_201_);
v___x_203_ = lean_string_append(v___x_200_, v___x_202_);
lean_dec_ref(v___x_202_);
v___x_204_ = ((lean_object*)(l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___closed__1));
v___x_205_ = lean_string_append(v___x_203_, v___x_204_);
v___x_206_ = lean_uint8_to_nat(v_got_197_);
v___x_207_ = l_Nat_reprFast(v___x_206_);
v___x_208_ = lean_string_append(v___x_205_, v___x_207_);
lean_dec_ref(v___x_207_);
v___x_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
v___x_210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_210_, 0, v_it_186_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
return v___x_210_;
}
else
{
lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_221_; 
lean_inc(v_idx_192_);
lean_inc_ref(v_array_191_);
v_isSharedCheck_221_ = !lean_is_exclusive(v_it_186_);
if (v_isSharedCheck_221_ == 0)
{
lean_object* v_unused_222_; lean_object* v_unused_223_; 
v_unused_222_ = lean_ctor_get(v_it_186_, 1);
lean_dec(v_unused_222_);
v_unused_223_ = lean_ctor_get(v_it_186_, 0);
lean_dec(v_unused_223_);
v___x_212_ = v_it_186_;
v_isShared_213_ = v_isSharedCheck_221_;
goto v_resetjp_211_;
}
else
{
lean_dec(v_it_186_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_221_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_218_; 
v___x_214_ = lean_unsigned_to_nat(1u);
v___x_215_ = lean_nat_add(v_idx_185_, v___x_214_);
lean_dec(v_idx_185_);
v___x_216_ = lean_nat_add(v_idx_192_, v___x_214_);
lean_dec(v_idx_192_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 1, v___x_216_);
v___x_218_ = v___x_212_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_array_191_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v___x_216_);
v___x_218_ = v_reuseFailAlloc_220_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
v_idx_185_ = v___x_215_;
v_it_186_ = v___x_218_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go___boxed(lean_object* v_arr_224_, lean_object* v_idx_225_, lean_object* v_it_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go(v_arr_224_, v_idx_225_, v_it_226_);
lean_dec_ref(v_arr_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipBytes(lean_object* v_arr_228_, lean_object* v_it_229_){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_unsigned_to_nat(0u);
v___x_231_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipBytes_go(v_arr_228_, v___x_230_, v_it_229_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipBytes___boxed(lean_object* v_arr_232_, lean_object* v_it_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_arr_232_, v_it_233_);
lean_dec_ref(v_arr_232_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pstring(lean_object* v_s_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_utf8_237_; lean_object* v___x_238_; 
lean_inc_ref(v_s_235_);
v_utf8_237_ = lean_string_to_utf8(v_s_235_);
v___x_238_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_utf8_237_, v_a_236_);
lean_dec_ref(v_utf8_237_);
if (lean_ptr_tag(v___x_238_) == 0)
{
lean_object* v_pos_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_246_; 
v_pos_239_ = lean_ctor_get(v___x_238_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_238_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; 
v_unused_247_ = lean_ctor_get(v___x_238_, 1);
lean_dec(v_unused_247_);
v___x_241_ = v___x_238_;
v_isShared_242_ = v_isSharedCheck_246_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_pos_239_);
lean_dec(v___x_238_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_246_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_244_; 
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v_s_235_);
v___x_244_ = v___x_241_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_pos_239_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_s_235_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
else
{
lean_object* v_pos_248_; lean_object* v_err_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_256_; 
lean_dec_ref(v_s_235_);
v_pos_248_ = lean_ctor_get(v___x_238_, 0);
v_err_249_ = lean_ctor_get(v___x_238_, 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v___x_238_);
if (v_isSharedCheck_256_ == 0)
{
v___x_251_ = v___x_238_;
v_isShared_252_ = v_isSharedCheck_256_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_err_249_);
lean_inc(v_pos_248_);
lean_dec(v___x_238_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_256_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_254_; 
if (v_isShared_252_ == 0)
{
v___x_254_ = v___x_251_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_pos_248_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_err_249_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipString(lean_object* v_s_257_, lean_object* v_a_258_){
_start:
{
lean_object* v_utf8_259_; lean_object* v___x_260_; 
v_utf8_259_ = lean_string_to_utf8(v_s_257_);
v___x_260_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_utf8_259_, v_a_258_);
lean_dec_ref(v_utf8_259_);
if (lean_ptr_tag(v___x_260_) == 0)
{
lean_object* v_pos_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_269_; 
v_pos_261_ = lean_ctor_get(v___x_260_, 0);
v_isSharedCheck_269_ = !lean_is_exclusive(v___x_260_);
if (v_isSharedCheck_269_ == 0)
{
lean_object* v_unused_270_; 
v_unused_270_ = lean_ctor_get(v___x_260_, 1);
lean_dec(v_unused_270_);
v___x_263_ = v___x_260_;
v_isShared_264_ = v_isSharedCheck_269_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_pos_261_);
lean_dec(v___x_260_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_269_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; lean_object* v___x_267_; 
v___x_265_ = lean_box(0);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v___x_265_);
v___x_267_ = v___x_263_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_pos_261_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v___x_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
else
{
return v___x_260_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pByteChar(uint32_t v_c_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_array_274_; lean_object* v_idx_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_array_274_ = lean_ctor_get(v_a_273_, 0);
v_idx_275_ = lean_ctor_get(v_a_273_, 1);
v___x_276_ = lean_byte_array_size(v_array_274_);
v___x_277_ = lean_nat_dec_lt(v_idx_275_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = lean_box(0);
v___x_279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_279_, 0, v_a_273_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
return v___x_279_;
}
else
{
uint8_t v_c_280_; uint8_t v___x_281_; uint8_t v___x_282_; 
v_c_280_ = lean_byte_array_fget(v_array_274_, v_idx_275_);
v___x_281_ = lean_uint32_to_uint8(v_c_272_);
v___x_282_ = lean_uint8_dec_eq(v_c_280_, v___x_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_283_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__0));
v___x_284_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pByteChar___closed__0));
v___x_285_ = lean_string_push(v___x_284_, v_c_272_);
v___x_286_ = lean_string_append(v___x_283_, v___x_285_);
lean_dec_ref(v___x_285_);
v___x_287_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__1));
v___x_288_ = lean_string_append(v___x_286_, v___x_287_);
v___x_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
v___x_290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_290_, 0, v_a_273_);
lean_ctor_set(v___x_290_, 1, v___x_289_);
return v___x_290_;
}
else
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_301_; 
lean_inc(v_idx_275_);
lean_inc_ref(v_array_274_);
v_isSharedCheck_301_ = !lean_is_exclusive(v_a_273_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; lean_object* v_unused_303_; 
v_unused_302_ = lean_ctor_get(v_a_273_, 1);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_a_273_, 0);
lean_dec(v_unused_303_);
v___x_292_ = v_a_273_;
v_isShared_293_ = v_isSharedCheck_301_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_a_273_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_301_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v_it_x27_297_; 
v___x_294_ = lean_unsigned_to_nat(1u);
v___x_295_ = lean_nat_add(v_idx_275_, v___x_294_);
lean_dec(v_idx_275_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 1, v___x_295_);
v_it_x27_297_ = v___x_292_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_array_274_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v___x_295_);
v_it_x27_297_ = v_reuseFailAlloc_300_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = lean_box_uint32(v_c_272_);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v_it_x27_297_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
return v___x_299_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_pByteChar___boxed(lean_object* v_c_304_, lean_object* v_a_305_){
_start:
{
uint32_t v_c_boxed_306_; lean_object* v_res_307_; 
v_c_boxed_306_ = lean_unbox_uint32(v_c_304_);
lean_dec(v_c_304_);
v_res_307_ = l_Std_Internal_Parsec_ByteArray_pByteChar(v_c_boxed_306_, v_a_305_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByteChar(uint32_t v_c_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_array_310_; lean_object* v_idx_311_; lean_object* v___x_312_; uint8_t v___x_313_; 
v_array_310_ = lean_ctor_get(v_a_309_, 0);
v_idx_311_ = lean_ctor_get(v_a_309_, 1);
v___x_312_ = lean_byte_array_size(v_array_310_);
v___x_313_ = lean_nat_dec_lt(v_idx_311_, v___x_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = lean_box(0);
v___x_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_315_, 0, v_a_309_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
return v___x_315_;
}
else
{
uint8_t v___x_316_; uint8_t v_got_317_; uint8_t v___x_318_; 
v___x_316_ = lean_uint32_to_uint8(v_c_308_);
v_got_317_ = lean_byte_array_fget(v_array_310_, v_idx_311_);
v___x_318_ = lean_uint8_dec_eq(v_got_317_, v___x_316_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_319_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__0));
v___x_320_ = lean_uint8_to_nat(v___x_316_);
v___x_321_ = l_Nat_reprFast(v___x_320_);
v___x_322_ = lean_string_append(v___x_319_, v___x_321_);
lean_dec_ref(v___x_321_);
v___x_323_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_pbyte___closed__1));
v___x_324_ = lean_string_append(v___x_322_, v___x_323_);
v___x_325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_325_, 0, v___x_324_);
v___x_326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_326_, 0, v_a_309_);
lean_ctor_set(v___x_326_, 1, v___x_325_);
return v___x_326_;
}
else
{
lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_337_; 
lean_inc(v_idx_311_);
lean_inc_ref(v_array_310_);
v_isSharedCheck_337_ = !lean_is_exclusive(v_a_309_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; lean_object* v_unused_339_; 
v_unused_338_ = lean_ctor_get(v_a_309_, 1);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_a_309_, 0);
lean_dec(v_unused_339_);
v___x_328_ = v_a_309_;
v_isShared_329_ = v_isSharedCheck_337_;
goto v_resetjp_327_;
}
else
{
lean_dec(v_a_309_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_337_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_333_; 
v___x_330_ = lean_unsigned_to_nat(1u);
v___x_331_ = lean_nat_add(v_idx_311_, v___x_330_);
lean_dec(v_idx_311_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 1, v___x_331_);
v___x_333_ = v___x_328_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_array_310_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v___x_331_);
v___x_333_ = v_reuseFailAlloc_336_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_box(0);
v___x_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_333_);
lean_ctor_set(v___x_335_, 1, v___x_334_);
return v___x_335_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipByteChar___boxed(lean_object* v_c_340_, lean_object* v_a_341_){
_start:
{
uint32_t v_c_boxed_342_; lean_object* v_res_343_; 
v_c_boxed_342_ = lean_unbox_uint32(v_c_340_);
lean_dec(v_c_340_);
v_res_343_ = l_Std_Internal_Parsec_ByteArray_skipByteChar(v_c_boxed_342_, v_a_341_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_digit(lean_object* v_a_347_){
_start:
{
lean_object* v_array_351_; lean_object* v_idx_352_; lean_object* v___x_353_; uint8_t v___x_354_; 
v_array_351_ = lean_ctor_get(v_a_347_, 0);
v_idx_352_ = lean_ctor_get(v_a_347_, 1);
v___x_353_ = lean_byte_array_size(v_array_351_);
v___x_354_ = lean_nat_dec_lt(v_idx_352_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_355_ = lean_box(0);
v___x_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_356_, 0, v_a_347_);
lean_ctor_set(v___x_356_, 1, v___x_355_);
return v___x_356_;
}
else
{
uint8_t v_c_357_; uint8_t v___x_358_; uint8_t v___x_359_; 
v_c_357_ = lean_byte_array_fget(v_array_351_, v_idx_352_);
v___x_358_ = 48;
v___x_359_ = lean_uint8_dec_le(v___x_358_, v_c_357_);
if (v___x_359_ == 0)
{
goto v___jp_348_;
}
else
{
uint8_t v___x_360_; uint8_t v___x_361_; 
v___x_360_ = 57;
v___x_361_ = lean_uint8_dec_le(v_c_357_, v___x_360_);
if (v___x_361_ == 0)
{
goto v___jp_348_;
}
else
{
lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_373_; 
lean_inc(v_idx_352_);
lean_inc_ref(v_array_351_);
v_isSharedCheck_373_ = !lean_is_exclusive(v_a_347_);
if (v_isSharedCheck_373_ == 0)
{
lean_object* v_unused_374_; lean_object* v_unused_375_; 
v_unused_374_ = lean_ctor_get(v_a_347_, 1);
lean_dec(v_unused_374_);
v_unused_375_ = lean_ctor_get(v_a_347_, 0);
lean_dec(v_unused_375_);
v___x_363_ = v_a_347_;
v_isShared_364_ = v_isSharedCheck_373_;
goto v_resetjp_362_;
}
else
{
lean_dec(v_a_347_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_373_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v_it_x27_368_; 
v___x_365_ = lean_unsigned_to_nat(1u);
v___x_366_ = lean_nat_add(v_idx_352_, v___x_365_);
lean_dec(v_idx_352_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 1, v___x_366_);
v_it_x27_368_ = v___x_363_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v_array_351_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v___x_366_);
v_it_x27_368_ = v_reuseFailAlloc_372_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
uint32_t v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_369_ = lean_uint8_to_uint32(v_c_357_);
v___x_370_ = lean_box_uint32(v___x_369_);
v___x_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_371_, 0, v_it_x27_368_);
lean_ctor_set(v___x_371_, 1, v___x_370_);
return v___x_371_;
}
}
}
}
}
v___jp_348_:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_digit___closed__1));
v___x_350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_350_, 0, v_a_347_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitToNat(uint8_t v_b_376_){
_start:
{
uint8_t v___x_377_; uint8_t v___x_378_; lean_object* v___x_379_; 
v___x_377_ = 48;
v___x_378_ = lean_uint8_sub(v_b_376_, v___x_377_);
v___x_379_ = lean_uint8_to_nat(v___x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitToNat___boxed(lean_object* v_b_380_){
_start:
{
uint8_t v_b_boxed_381_; lean_object* v_res_382_; 
v_b_boxed_381_ = lean_unbox(v_b_380_);
v_res_382_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitToNat(v_b_boxed_381_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitsCore_go(lean_object* v_it_383_, lean_object* v_acc_384_){
_start:
{
lean_object* v_array_385_; lean_object* v_idx_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_array_385_ = lean_ctor_get(v_it_383_, 0);
v_idx_386_ = lean_ctor_get(v_it_383_, 1);
v___x_387_ = lean_byte_array_size(v_array_385_);
v___x_388_ = lean_nat_dec_lt(v_idx_386_, v___x_387_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; 
v___x_389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_389_, 0, v_acc_384_);
lean_ctor_set(v___x_389_, 1, v_it_383_);
return v___x_389_;
}
else
{
uint8_t v_candidate_390_; uint8_t v___x_391_; uint8_t v___x_392_; 
v_candidate_390_ = lean_byte_array_fget(v_array_385_, v_idx_386_);
v___x_391_ = 48;
v___x_392_ = lean_uint8_dec_le(v___x_391_, v_candidate_390_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
v___x_393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_393_, 0, v_acc_384_);
lean_ctor_set(v___x_393_, 1, v_it_383_);
return v___x_393_;
}
else
{
uint8_t v___x_394_; uint8_t v___x_395_; 
v___x_394_ = 57;
v___x_395_ = lean_uint8_dec_le(v_candidate_390_, v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; 
v___x_396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_396_, 0, v_acc_384_);
lean_ctor_set(v___x_396_, 1, v_it_383_);
return v___x_396_;
}
else
{
lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_411_; 
lean_inc(v_idx_386_);
lean_inc_ref(v_array_385_);
v_isSharedCheck_411_ = !lean_is_exclusive(v_it_383_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; lean_object* v_unused_413_; 
v_unused_412_ = lean_ctor_get(v_it_383_, 1);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_it_383_, 0);
lean_dec(v_unused_413_);
v___x_398_ = v_it_383_;
v_isShared_399_ = v_isSharedCheck_411_;
goto v_resetjp_397_;
}
else
{
lean_dec(v_it_383_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_411_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
uint8_t v___x_400_; lean_object* v_digit_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v_acc_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
v___x_400_ = lean_uint8_sub(v_candidate_390_, v___x_391_);
v_digit_401_ = lean_uint8_to_nat(v___x_400_);
v___x_402_ = lean_unsigned_to_nat(10u);
v___x_403_ = lean_nat_mul(v_acc_384_, v___x_402_);
lean_dec(v_acc_384_);
v_acc_404_ = lean_nat_add(v___x_403_, v_digit_401_);
lean_dec(v___x_403_);
v___x_405_ = lean_unsigned_to_nat(1u);
v___x_406_ = lean_nat_add(v_idx_386_, v___x_405_);
lean_dec(v_idx_386_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 1, v___x_406_);
v___x_408_ = v___x_398_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_array_385_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v___x_406_);
v___x_408_ = v_reuseFailAlloc_410_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
v_it_383_ = v___x_408_;
v_acc_384_ = v_acc_404_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitsCore(lean_object* v_acc_414_, lean_object* v_it_415_){
_start:
{
lean_object* v___x_416_; lean_object* v_fst_417_; lean_object* v_snd_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_425_; 
v___x_416_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitsCore_go(v_it_415_, v_acc_414_);
v_fst_417_ = lean_ctor_get(v___x_416_, 0);
v_snd_418_ = lean_ctor_get(v___x_416_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_416_);
if (v_isSharedCheck_425_ == 0)
{
v___x_420_ = v___x_416_;
v_isShared_421_ = v_isSharedCheck_425_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_snd_418_);
lean_inc(v_fst_417_);
lean_dec(v___x_416_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_425_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v___x_423_; 
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 1, v_fst_417_);
lean_ctor_set(v___x_420_, 0, v_snd_418_);
v___x_423_ = v___x_420_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_snd_418_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_fst_417_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_digits(lean_object* v_a_426_){
_start:
{
lean_object* v_array_430_; lean_object* v_idx_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
v_array_430_ = lean_ctor_get(v_a_426_, 0);
v_idx_431_ = lean_ctor_get(v_a_426_, 1);
v___x_432_ = lean_byte_array_size(v_array_430_);
v___x_433_ = lean_nat_dec_lt(v_idx_431_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = lean_box(0);
v___x_435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_435_, 0, v_a_426_);
lean_ctor_set(v___x_435_, 1, v___x_434_);
return v___x_435_;
}
else
{
uint8_t v_c_436_; uint8_t v___x_437_; uint8_t v___x_438_; 
v_c_436_ = lean_byte_array_fget(v_array_430_, v_idx_431_);
v___x_437_ = 48;
v___x_438_ = lean_uint8_dec_le(v___x_437_, v_c_436_);
if (v___x_438_ == 0)
{
goto v___jp_427_;
}
else
{
uint8_t v___x_439_; uint8_t v___x_440_; 
v___x_439_ = 57;
v___x_440_ = lean_uint8_dec_le(v_c_436_, v___x_439_);
if (v___x_440_ == 0)
{
goto v___jp_427_;
}
else
{
lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_463_; 
lean_inc(v_idx_431_);
lean_inc_ref(v_array_430_);
v_isSharedCheck_463_ = !lean_is_exclusive(v_a_426_);
if (v_isSharedCheck_463_ == 0)
{
lean_object* v_unused_464_; lean_object* v_unused_465_; 
v_unused_464_ = lean_ctor_get(v_a_426_, 1);
lean_dec(v_unused_464_);
v_unused_465_ = lean_ctor_get(v_a_426_, 0);
lean_dec(v_unused_465_);
v___x_442_ = v_a_426_;
v_isShared_443_ = v_isSharedCheck_463_;
goto v_resetjp_441_;
}
else
{
lean_dec(v_a_426_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_463_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v_it_x27_447_; 
v___x_444_ = lean_unsigned_to_nat(1u);
v___x_445_ = lean_nat_add(v_idx_431_, v___x_444_);
lean_dec(v_idx_431_);
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 1, v___x_445_);
v_it_x27_447_ = v___x_442_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_array_430_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v___x_445_);
v_it_x27_447_ = v_reuseFailAlloc_462_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
uint32_t v___x_448_; uint8_t v___x_449_; uint8_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v_fst_453_; lean_object* v_snd_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_461_; 
v___x_448_ = lean_uint8_to_uint32(v_c_436_);
v___x_449_ = lean_uint32_to_uint8(v___x_448_);
v___x_450_ = lean_uint8_sub(v___x_449_, v___x_437_);
v___x_451_ = lean_uint8_to_nat(v___x_450_);
v___x_452_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_digitsCore_go(v_it_x27_447_, v___x_451_);
v_fst_453_ = lean_ctor_get(v___x_452_, 0);
v_snd_454_ = lean_ctor_get(v___x_452_, 1);
v_isSharedCheck_461_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_461_ == 0)
{
v___x_456_ = v___x_452_;
v_isShared_457_ = v_isSharedCheck_461_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_snd_454_);
lean_inc(v_fst_453_);
lean_dec(v___x_452_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_461_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v___x_459_; 
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 1, v_fst_453_);
lean_ctor_set(v___x_456_, 0, v_snd_454_);
v___x_459_ = v___x_456_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_snd_454_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v_fst_453_);
v___x_459_ = v_reuseFailAlloc_460_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
return v___x_459_;
}
}
}
}
}
}
}
v___jp_427_:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_digit___closed__1));
v___x_429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_429_, 0, v_a_426_);
lean_ctor_set(v___x_429_, 1, v___x_428_);
return v___x_429_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_hexDigit(lean_object* v_a_469_){
_start:
{
lean_object* v_array_473_; lean_object* v_idx_474_; lean_object* v___x_475_; uint8_t v___x_476_; 
v_array_473_ = lean_ctor_get(v_a_469_, 0);
v_idx_474_ = lean_ctor_get(v_a_469_, 1);
v___x_475_ = lean_byte_array_size(v_array_473_);
v___x_476_ = lean_nat_dec_lt(v_idx_474_, v___x_475_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = lean_box(0);
v___x_478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_478_, 0, v_a_469_);
lean_ctor_set(v___x_478_, 1, v___x_477_);
return v___x_478_;
}
else
{
uint8_t v_c_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v_it_x27_482_; uint8_t v___x_497_; uint8_t v___x_498_; 
v_c_479_ = lean_byte_array_fget(v_array_473_, v_idx_474_);
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_add(v_idx_474_, v___x_480_);
lean_inc_ref(v_array_473_);
v_it_x27_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_482_, 0, v_array_473_);
lean_ctor_set(v_it_x27_482_, 1, v___x_481_);
v___x_497_ = 48;
v___x_498_ = lean_uint8_dec_le(v___x_497_, v_c_479_);
if (v___x_498_ == 0)
{
goto v___jp_492_;
}
else
{
uint8_t v___x_499_; uint8_t v___x_500_; 
v___x_499_ = 57;
v___x_500_ = lean_uint8_dec_le(v_c_479_, v___x_499_);
if (v___x_500_ == 0)
{
goto v___jp_492_;
}
else
{
lean_dec_ref(v_a_469_);
goto v___jp_483_;
}
}
v___jp_483_:
{
uint32_t v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_484_ = lean_uint8_to_uint32(v_c_479_);
v___x_485_ = lean_box_uint32(v___x_484_);
v___x_486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_486_, 0, v_it_x27_482_);
lean_ctor_set(v___x_486_, 1, v___x_485_);
return v___x_486_;
}
v___jp_487_:
{
uint8_t v___x_488_; uint8_t v___x_489_; 
v___x_488_ = 65;
v___x_489_ = lean_uint8_dec_le(v___x_488_, v_c_479_);
if (v___x_489_ == 0)
{
lean_dec_ref_known(v_it_x27_482_, 2);
goto v___jp_470_;
}
else
{
uint8_t v___x_490_; uint8_t v___x_491_; 
v___x_490_ = 70;
v___x_491_ = lean_uint8_dec_le(v_c_479_, v___x_490_);
if (v___x_491_ == 0)
{
lean_dec_ref_known(v_it_x27_482_, 2);
goto v___jp_470_;
}
else
{
lean_dec_ref(v_a_469_);
goto v___jp_483_;
}
}
}
v___jp_492_:
{
uint8_t v___x_493_; uint8_t v___x_494_; 
v___x_493_ = 97;
v___x_494_ = lean_uint8_dec_le(v___x_493_, v_c_479_);
if (v___x_494_ == 0)
{
goto v___jp_487_;
}
else
{
uint8_t v___x_495_; uint8_t v___x_496_; 
v___x_495_ = 102;
v___x_496_ = lean_uint8_dec_le(v_c_479_, v___x_495_);
if (v___x_496_ == 0)
{
goto v___jp_487_;
}
else
{
lean_dec_ref(v_a_469_);
goto v___jp_483_;
}
}
}
}
v___jp_470_:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_hexDigit___closed__1));
v___x_472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_472_, 0, v_a_469_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
return v___x_472_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_octDigit(lean_object* v_a_504_){
_start:
{
lean_object* v_array_508_; lean_object* v_idx_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v_array_508_ = lean_ctor_get(v_a_504_, 0);
v_idx_509_ = lean_ctor_get(v_a_504_, 1);
v___x_510_ = lean_byte_array_size(v_array_508_);
v___x_511_ = lean_nat_dec_lt(v_idx_509_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_box(0);
v___x_513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_513_, 0, v_a_504_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
return v___x_513_;
}
else
{
uint8_t v_c_514_; uint8_t v___x_515_; uint8_t v___x_516_; 
v_c_514_ = lean_byte_array_fget(v_array_508_, v_idx_509_);
v___x_515_ = 48;
v___x_516_ = lean_uint8_dec_le(v___x_515_, v_c_514_);
if (v___x_516_ == 0)
{
goto v___jp_505_;
}
else
{
uint8_t v___x_517_; uint8_t v___x_518_; 
v___x_517_ = 55;
v___x_518_ = lean_uint8_dec_le(v_c_514_, v___x_517_);
if (v___x_518_ == 0)
{
goto v___jp_505_;
}
else
{
lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_530_; 
lean_inc(v_idx_509_);
lean_inc_ref(v_array_508_);
v_isSharedCheck_530_ = !lean_is_exclusive(v_a_504_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; lean_object* v_unused_532_; 
v_unused_531_ = lean_ctor_get(v_a_504_, 1);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_a_504_, 0);
lean_dec(v_unused_532_);
v___x_520_ = v_a_504_;
v_isShared_521_ = v_isSharedCheck_530_;
goto v_resetjp_519_;
}
else
{
lean_dec(v_a_504_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_530_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v_it_x27_525_; 
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_nat_add(v_idx_509_, v___x_522_);
lean_dec(v_idx_509_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 1, v___x_523_);
v_it_x27_525_ = v___x_520_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_array_508_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_523_);
v_it_x27_525_ = v_reuseFailAlloc_529_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
uint32_t v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_526_ = lean_uint8_to_uint32(v_c_514_);
v___x_527_ = lean_box_uint32(v___x_526_);
v___x_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_528_, 0, v_it_x27_525_);
lean_ctor_set(v___x_528_, 1, v___x_527_);
return v___x_528_;
}
}
}
}
}
v___jp_505_:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_octDigit___closed__1));
v___x_507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_507_, 0, v_a_504_);
lean_ctor_set(v___x_507_, 1, v___x_506_);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_asciiLetter(lean_object* v_a_536_){
_start:
{
lean_object* v_array_540_; lean_object* v_idx_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v_array_540_ = lean_ctor_get(v_a_536_, 0);
v_idx_541_ = lean_ctor_get(v_a_536_, 1);
v___x_542_ = lean_byte_array_size(v_array_540_);
v___x_543_ = lean_nat_dec_lt(v_idx_541_, v___x_542_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = lean_box(0);
v___x_545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_545_, 0, v_a_536_);
lean_ctor_set(v___x_545_, 1, v___x_544_);
return v___x_545_;
}
else
{
uint8_t v_c_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v_it_x27_549_; uint8_t v___x_559_; uint8_t v___x_560_; 
v_c_546_ = lean_byte_array_fget(v_array_540_, v_idx_541_);
v___x_547_ = lean_unsigned_to_nat(1u);
v___x_548_ = lean_nat_add(v_idx_541_, v___x_547_);
lean_inc_ref(v_array_540_);
v_it_x27_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_549_, 0, v_array_540_);
lean_ctor_set(v_it_x27_549_, 1, v___x_548_);
v___x_559_ = 65;
v___x_560_ = lean_uint8_dec_le(v___x_559_, v_c_546_);
if (v___x_560_ == 0)
{
goto v___jp_554_;
}
else
{
uint8_t v___x_561_; uint8_t v___x_562_; 
v___x_561_ = 90;
v___x_562_ = lean_uint8_dec_le(v_c_546_, v___x_561_);
if (v___x_562_ == 0)
{
goto v___jp_554_;
}
else
{
lean_dec_ref(v_a_536_);
goto v___jp_550_;
}
}
v___jp_550_:
{
uint32_t v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_551_ = lean_uint8_to_uint32(v_c_546_);
v___x_552_ = lean_box_uint32(v___x_551_);
v___x_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_553_, 0, v_it_x27_549_);
lean_ctor_set(v___x_553_, 1, v___x_552_);
return v___x_553_;
}
v___jp_554_:
{
uint8_t v___x_555_; uint8_t v___x_556_; 
v___x_555_ = 97;
v___x_556_ = lean_uint8_dec_le(v___x_555_, v_c_546_);
if (v___x_556_ == 0)
{
lean_dec_ref_known(v_it_x27_549_, 2);
goto v___jp_537_;
}
else
{
uint8_t v___x_557_; uint8_t v___x_558_; 
v___x_557_ = 122;
v___x_558_ = lean_uint8_dec_le(v_c_546_, v___x_557_);
if (v___x_558_ == 0)
{
lean_dec_ref_known(v_it_x27_549_, 2);
goto v___jp_537_;
}
else
{
lean_dec_ref(v_a_536_);
goto v___jp_550_;
}
}
}
}
v___jp_537_:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_asciiLetter___closed__1));
v___x_539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_539_, 0, v_a_536_);
lean_ctor_set(v___x_539_, 1, v___x_538_);
return v___x_539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipWs(lean_object* v_it_563_){
_start:
{
lean_object* v_array_564_; lean_object* v_idx_565_; lean_object* v___x_571_; uint8_t v___x_572_; 
v_array_564_ = lean_ctor_get(v_it_563_, 0);
v_idx_565_ = lean_ctor_get(v_it_563_, 1);
v___x_571_ = lean_byte_array_size(v_array_564_);
v___x_572_ = lean_nat_dec_lt(v_idx_565_, v___x_571_);
if (v___x_572_ == 0)
{
return v_it_563_;
}
else
{
uint8_t v_b_573_; uint8_t v___x_574_; uint8_t v___x_575_; 
v_b_573_ = lean_byte_array_fget(v_array_564_, v_idx_565_);
v___x_574_ = 9;
v___x_575_ = lean_uint8_dec_eq(v_b_573_, v___x_574_);
if (v___x_575_ == 0)
{
uint8_t v___x_576_; uint8_t v___x_577_; 
v___x_576_ = 10;
v___x_577_ = lean_uint8_dec_eq(v_b_573_, v___x_576_);
if (v___x_577_ == 0)
{
uint8_t v___x_578_; uint8_t v___x_579_; 
v___x_578_ = 13;
v___x_579_ = lean_uint8_dec_eq(v_b_573_, v___x_578_);
if (v___x_579_ == 0)
{
uint8_t v___x_580_; uint8_t v___x_581_; 
v___x_580_ = 32;
v___x_581_ = lean_uint8_dec_eq(v_b_573_, v___x_580_);
if (v___x_581_ == 0)
{
return v_it_563_;
}
else
{
lean_inc(v_idx_565_);
lean_inc_ref(v_array_564_);
lean_dec_ref(v_it_563_);
goto v___jp_566_;
}
}
else
{
lean_inc(v_idx_565_);
lean_inc_ref(v_array_564_);
lean_dec_ref(v_it_563_);
goto v___jp_566_;
}
}
else
{
lean_inc(v_idx_565_);
lean_inc_ref(v_array_564_);
lean_dec_ref(v_it_563_);
goto v___jp_566_;
}
}
else
{
lean_inc(v_idx_565_);
lean_inc_ref(v_array_564_);
lean_dec_ref(v_it_563_);
goto v___jp_566_;
}
}
v___jp_566_:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = lean_unsigned_to_nat(1u);
v___x_568_ = lean_nat_add(v_idx_565_, v___x_567_);
lean_dec(v_idx_565_);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v_array_564_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
v_it_563_ = v___x_569_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_ws(lean_object* v_it_582_){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_583_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_skipWs(v_it_582_);
v___x_584_ = lean_box(0);
v___x_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_583_);
lean_ctor_set(v___x_585_, 1, v___x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_take(lean_object* v_n_586_, lean_object* v_it_587_){
_start:
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = l_ByteArray_Iterator_remainingBytes(v_it_587_);
v___x_589_ = lean_nat_dec_lt(v___x_588_, v_n_586_);
lean_dec(v___x_588_);
if (v___x_589_ == 0)
{
lean_object* v_array_590_; lean_object* v_idx_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_610_; 
v_array_590_ = lean_ctor_get(v_it_587_, 0);
v_idx_591_ = lean_ctor_get(v_it_587_, 1);
v_isSharedCheck_610_ = !lean_is_exclusive(v_it_587_);
if (v_isSharedCheck_610_ == 0)
{
v___x_593_ = v_it_587_;
v_isShared_594_ = v_isSharedCheck_610_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_idx_591_);
lean_inc(v_array_590_);
lean_dec(v_it_587_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_610_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_595_; lean_object* v___x_597_; 
v___x_595_ = lean_nat_add(v_idx_591_, v_n_586_);
lean_inc(v___x_595_);
lean_inc_ref(v_array_590_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 1, v___x_595_);
v___x_597_ = v___x_593_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_array_590_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v___x_595_);
v___x_597_ = v_reuseFailAlloc_609_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
lean_object* v_lower_599_; lean_object* v_upper_600_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___y_606_; uint8_t v___x_608_; 
v___x_603_ = lean_unsigned_to_nat(0u);
v___x_604_ = lean_byte_array_size(v_array_590_);
v___x_608_ = lean_nat_dec_le(v_idx_591_, v___x_603_);
if (v___x_608_ == 0)
{
v___y_606_ = v_idx_591_;
goto v___jp_605_;
}
else
{
lean_dec(v_idx_591_);
v___y_606_ = v___x_603_;
goto v___jp_605_;
}
v___jp_598_:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = l_ByteArray_toByteSlice(v_array_590_, v_lower_599_, v_upper_600_);
v___x_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_602_, 0, v___x_597_);
lean_ctor_set(v___x_602_, 1, v___x_601_);
return v___x_602_;
}
v___jp_605_:
{
uint8_t v___x_607_; 
v___x_607_ = lean_nat_dec_le(v___x_595_, v___x_604_);
if (v___x_607_ == 0)
{
lean_dec(v___x_595_);
v_lower_599_ = v___y_606_;
v_upper_600_ = v___x_604_;
goto v___jp_598_;
}
else
{
v_lower_599_ = v___y_606_;
v_upper_600_ = v___x_595_;
goto v___jp_598_;
}
}
}
}
}
else
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = lean_box(0);
v___x_612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_612_, 0, v_it_587_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
return v___x_612_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_take___boxed(lean_object* v_n_613_, lean_object* v_it_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Std_Internal_Parsec_ByteArray_take(v_n_613_, v_it_614_);
lean_dec(v_n_613_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(lean_object* v_pred_616_, lean_object* v_count_617_, lean_object* v_iter_618_){
_start:
{
lean_object* v_array_619_; lean_object* v_idx_620_; lean_object* v___x_621_; uint8_t v___x_622_; 
v_array_619_ = lean_ctor_get(v_iter_618_, 0);
v_idx_620_ = lean_ctor_get(v_iter_618_, 1);
v___x_621_ = lean_byte_array_size(v_array_619_);
v___x_622_ = lean_nat_dec_lt(v_idx_620_, v___x_621_);
if (v___x_622_ == 0)
{
uint8_t v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
lean_dec_ref(v_pred_616_);
v___x_623_ = 1;
v___x_624_ = lean_box(v___x_623_);
v___x_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_625_, 0, v_iter_618_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v_count_617_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
return v___x_626_;
}
else
{
uint8_t v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_627_ = lean_byte_array_fget(v_array_619_, v_idx_620_);
v___x_628_ = lean_box(v___x_627_);
lean_inc_ref(v_pred_616_);
v___x_629_ = lean_apply_1(v_pred_616_, v___x_628_);
v___x_630_ = lean_unbox(v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; 
lean_dec_ref(v_pred_616_);
v___x_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_631_, 0, v_iter_618_);
lean_ctor_set(v___x_631_, 1, v___x_629_);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v_count_617_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
return v___x_632_;
}
else
{
lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_643_; 
lean_inc(v_idx_620_);
lean_inc_ref(v_array_619_);
v_isSharedCheck_643_ = !lean_is_exclusive(v_iter_618_);
if (v_isSharedCheck_643_ == 0)
{
lean_object* v_unused_644_; lean_object* v_unused_645_; 
v_unused_644_ = lean_ctor_get(v_iter_618_, 1);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v_iter_618_, 0);
lean_dec(v_unused_645_);
v___x_634_ = v_iter_618_;
v_isShared_635_ = v_isSharedCheck_643_;
goto v_resetjp_633_;
}
else
{
lean_dec(v_iter_618_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_643_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_640_; 
v___x_636_ = lean_unsigned_to_nat(1u);
v___x_637_ = lean_nat_add(v_count_617_, v___x_636_);
lean_dec(v_count_617_);
v___x_638_ = lean_nat_add(v_idx_620_, v___x_636_);
lean_dec(v_idx_620_);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 1, v___x_638_);
v___x_640_ = v___x_634_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_array_619_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v___x_638_);
v___x_640_ = v_reuseFailAlloc_642_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
v_count_617_ = v___x_637_;
v_iter_618_ = v___x_640_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(lean_object* v_pred_646_, lean_object* v_limit_647_, lean_object* v_count_648_, lean_object* v_iter_649_){
_start:
{
uint8_t v___x_650_; 
v___x_650_ = lean_nat_dec_le(v_limit_647_, v_count_648_);
if (v___x_650_ == 0)
{
lean_object* v_array_651_; lean_object* v_idx_652_; lean_object* v___x_653_; uint8_t v___x_654_; 
v_array_651_ = lean_ctor_get(v_iter_649_, 0);
v_idx_652_ = lean_ctor_get(v_iter_649_, 1);
v___x_653_ = lean_byte_array_size(v_array_651_);
v___x_654_ = lean_nat_dec_lt(v_idx_652_, v___x_653_);
if (v___x_654_ == 0)
{
uint8_t v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
lean_dec_ref(v_pred_646_);
v___x_655_ = 1;
v___x_656_ = lean_box(v___x_655_);
v___x_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_657_, 0, v_iter_649_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
v___x_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_658_, 0, v_count_648_);
lean_ctor_set(v___x_658_, 1, v___x_657_);
return v___x_658_;
}
else
{
uint8_t v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v___x_659_ = lean_byte_array_fget(v_array_651_, v_idx_652_);
v___x_660_ = lean_box(v___x_659_);
lean_inc_ref(v_pred_646_);
v___x_661_ = lean_apply_1(v_pred_646_, v___x_660_);
v___x_662_ = lean_unbox(v___x_661_);
if (v___x_662_ == 0)
{
lean_object* v___x_663_; lean_object* v___x_664_; 
lean_dec_ref(v_pred_646_);
v___x_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_663_, 0, v_iter_649_);
lean_ctor_set(v___x_663_, 1, v___x_661_);
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v_count_648_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
return v___x_664_;
}
else
{
lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_675_; 
lean_inc(v_idx_652_);
lean_inc_ref(v_array_651_);
v_isSharedCheck_675_ = !lean_is_exclusive(v_iter_649_);
if (v_isSharedCheck_675_ == 0)
{
lean_object* v_unused_676_; lean_object* v_unused_677_; 
v_unused_676_ = lean_ctor_get(v_iter_649_, 1);
lean_dec(v_unused_676_);
v_unused_677_ = lean_ctor_get(v_iter_649_, 0);
lean_dec(v_unused_677_);
v___x_666_ = v_iter_649_;
v_isShared_667_ = v_isSharedCheck_675_;
goto v_resetjp_665_;
}
else
{
lean_dec(v_iter_649_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_675_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_668_ = lean_unsigned_to_nat(1u);
v___x_669_ = lean_nat_add(v_count_648_, v___x_668_);
lean_dec(v_count_648_);
v___x_670_ = lean_nat_add(v_idx_652_, v___x_668_);
lean_dec(v_idx_652_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 1, v___x_670_);
v___x_672_ = v___x_666_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_array_651_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___x_670_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
v_count_648_ = v___x_669_;
v_iter_649_ = v___x_672_;
goto _start;
}
}
}
}
}
else
{
uint8_t v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
lean_dec_ref(v_pred_646_);
v___x_678_ = 0;
v___x_679_ = lean_box(v___x_678_);
v___x_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_680_, 0, v_iter_649_);
lean_ctor_set(v___x_680_, 1, v___x_679_);
v___x_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_681_, 0, v_count_648_);
lean_ctor_set(v___x_681_, 1, v___x_680_);
return v___x_681_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo___boxed(lean_object* v_pred_682_, lean_object* v_limit_683_, lean_object* v_count_684_, lean_object* v_iter_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v_pred_682_, v_limit_683_, v_count_684_, v_iter_685_);
lean_dec(v_limit_683_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhile(lean_object* v_pred_687_, lean_object* v_it_688_){
_start:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v_snd_691_; lean_object* v_snd_692_; uint8_t v___x_693_; 
v___x_689_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_it_688_);
v___x_690_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v_pred_687_, v___x_689_, v_it_688_);
v_snd_691_ = lean_ctor_get(v___x_690_, 1);
lean_inc(v_snd_691_);
v_snd_692_ = lean_ctor_get(v_snd_691_, 1);
v___x_693_ = lean_unbox(v_snd_692_);
if (v___x_693_ == 0)
{
lean_object* v_fst_694_; lean_object* v_fst_695_; lean_object* v_array_696_; lean_object* v_idx_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_714_; 
v_fst_694_ = lean_ctor_get(v___x_690_, 0);
lean_inc(v_fst_694_);
lean_dec_ref(v___x_690_);
v_fst_695_ = lean_ctor_get(v_snd_691_, 0);
lean_inc(v_fst_695_);
lean_dec(v_snd_691_);
v_array_696_ = lean_ctor_get(v_it_688_, 0);
v_idx_697_ = lean_ctor_get(v_it_688_, 1);
v_isSharedCheck_714_ = !lean_is_exclusive(v_it_688_);
if (v_isSharedCheck_714_ == 0)
{
v___x_699_ = v_it_688_;
v_isShared_700_ = v_isSharedCheck_714_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_idx_697_);
lean_inc(v_array_696_);
lean_dec(v_it_688_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_714_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v_lower_702_; lean_object* v_upper_703_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___y_711_; uint8_t v___x_713_; 
v___x_708_ = lean_nat_add(v_idx_697_, v_fst_694_);
lean_dec(v_fst_694_);
v___x_709_ = lean_byte_array_size(v_array_696_);
v___x_713_ = lean_nat_dec_le(v_idx_697_, v___x_689_);
if (v___x_713_ == 0)
{
v___y_711_ = v_idx_697_;
goto v___jp_710_;
}
else
{
lean_dec(v_idx_697_);
v___y_711_ = v___x_689_;
goto v___jp_710_;
}
v___jp_701_:
{
lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_704_ = l_ByteArray_toByteSlice(v_array_696_, v_lower_702_, v_upper_703_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 1, v___x_704_);
lean_ctor_set(v___x_699_, 0, v_fst_695_);
v___x_706_ = v___x_699_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_fst_695_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v___x_704_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
v___jp_710_:
{
uint8_t v___x_712_; 
v___x_712_ = lean_nat_dec_le(v___x_708_, v___x_709_);
if (v___x_712_ == 0)
{
lean_dec(v___x_708_);
v_lower_702_ = v___y_711_;
v_upper_703_ = v___x_709_;
goto v___jp_701_;
}
else
{
v_lower_702_ = v___y_711_;
v_upper_703_ = v___x_708_;
goto v___jp_701_;
}
}
}
}
else
{
lean_object* v_fst_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_723_; 
lean_dec_ref(v___x_690_);
lean_dec_ref(v_it_688_);
v_fst_715_ = lean_ctor_get(v_snd_691_, 0);
v_isSharedCheck_723_ = !lean_is_exclusive(v_snd_691_);
if (v_isSharedCheck_723_ == 0)
{
lean_object* v_unused_724_; 
v_unused_724_ = lean_ctor_get(v_snd_691_, 1);
lean_dec(v_unused_724_);
v___x_717_ = v_snd_691_;
v_isShared_718_ = v_isSharedCheck_723_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_fst_715_);
lean_dec(v_snd_691_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_723_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; lean_object* v___x_721_; 
v___x_719_ = lean_box(0);
if (v_isShared_718_ == 0)
{
lean_ctor_set_tag(v___x_717_, 1);
lean_ctor_set(v___x_717_, 1, v___x_719_);
v___x_721_ = v___x_717_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_fst_715_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v___x_719_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0(lean_object* v_pred_725_, uint8_t v_b_726_){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v___x_727_ = lean_box(v_b_726_);
v___x_728_ = lean_apply_1(v_pred_725_, v___x_727_);
v___x_729_ = lean_unbox(v___x_728_);
if (v___x_729_ == 0)
{
uint8_t v___x_730_; 
v___x_730_ = 1;
return v___x_730_;
}
else
{
uint8_t v___x_731_; 
v___x_731_ = 0;
return v___x_731_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0___boxed(lean_object* v_pred_732_, lean_object* v_b_733_){
_start:
{
uint8_t v_b_boxed_734_; uint8_t v_res_735_; lean_object* v_r_736_; 
v_b_boxed_734_ = lean_unbox(v_b_733_);
v_res_735_ = l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0(v_pred_732_, v_b_boxed_734_);
v_r_736_ = lean_box(v_res_735_);
return v_r_736_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntil(lean_object* v_pred_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___f_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v_snd_742_; lean_object* v_snd_743_; uint8_t v___x_744_; 
v___f_739_ = lean_alloc_closure((void*)(l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0___boxed), 2, 1);
lean_closure_set(v___f_739_, 0, v_pred_737_);
v___x_740_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_738_);
v___x_741_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_739_, v___x_740_, v_a_738_);
v_snd_742_ = lean_ctor_get(v___x_741_, 1);
lean_inc(v_snd_742_);
v_snd_743_ = lean_ctor_get(v_snd_742_, 1);
v___x_744_ = lean_unbox(v_snd_743_);
if (v___x_744_ == 0)
{
lean_object* v_fst_745_; lean_object* v_fst_746_; lean_object* v_array_747_; lean_object* v_idx_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_765_; 
v_fst_745_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_fst_745_);
lean_dec_ref(v___x_741_);
v_fst_746_ = lean_ctor_get(v_snd_742_, 0);
lean_inc(v_fst_746_);
lean_dec(v_snd_742_);
v_array_747_ = lean_ctor_get(v_a_738_, 0);
v_idx_748_ = lean_ctor_get(v_a_738_, 1);
v_isSharedCheck_765_ = !lean_is_exclusive(v_a_738_);
if (v_isSharedCheck_765_ == 0)
{
v___x_750_ = v_a_738_;
v_isShared_751_ = v_isSharedCheck_765_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_idx_748_);
lean_inc(v_array_747_);
lean_dec(v_a_738_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_765_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v_lower_753_; lean_object* v_upper_754_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___y_762_; uint8_t v___x_764_; 
v___x_759_ = lean_nat_add(v_idx_748_, v_fst_745_);
lean_dec(v_fst_745_);
v___x_760_ = lean_byte_array_size(v_array_747_);
v___x_764_ = lean_nat_dec_le(v_idx_748_, v___x_740_);
if (v___x_764_ == 0)
{
v___y_762_ = v_idx_748_;
goto v___jp_761_;
}
else
{
lean_dec(v_idx_748_);
v___y_762_ = v___x_740_;
goto v___jp_761_;
}
v___jp_752_:
{
lean_object* v___x_755_; lean_object* v___x_757_; 
v___x_755_ = l_ByteArray_toByteSlice(v_array_747_, v_lower_753_, v_upper_754_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v___x_755_);
lean_ctor_set(v___x_750_, 0, v_fst_746_);
v___x_757_ = v___x_750_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_fst_746_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v___x_755_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
v___jp_761_:
{
uint8_t v___x_763_; 
v___x_763_ = lean_nat_dec_le(v___x_759_, v___x_760_);
if (v___x_763_ == 0)
{
lean_dec(v___x_759_);
v_lower_753_ = v___y_762_;
v_upper_754_ = v___x_760_;
goto v___jp_752_;
}
else
{
v_lower_753_ = v___y_762_;
v_upper_754_ = v___x_759_;
goto v___jp_752_;
}
}
}
}
else
{
lean_object* v_fst_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_774_; 
lean_dec_ref(v___x_741_);
lean_dec_ref(v_a_738_);
v_fst_766_ = lean_ctor_get(v_snd_742_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v_snd_742_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; 
v_unused_775_ = lean_ctor_get(v_snd_742_, 1);
lean_dec(v_unused_775_);
v___x_768_ = v_snd_742_;
v_isShared_769_ = v_isSharedCheck_774_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_fst_766_);
lean_dec(v_snd_742_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_774_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_770_; lean_object* v___x_772_; 
v___x_770_ = lean_box(0);
if (v_isShared_769_ == 0)
{
lean_ctor_set_tag(v___x_768_, 1);
lean_ctor_set(v___x_768_, 1, v___x_770_);
v___x_772_ = v___x_768_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_fst_766_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v___x_770_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipWhile(lean_object* v_pred_776_, lean_object* v_it_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v_snd_780_; lean_object* v_snd_781_; uint8_t v___x_782_; 
v___x_778_ = lean_unsigned_to_nat(0u);
v___x_779_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v_pred_776_, v___x_778_, v_it_777_);
v_snd_780_ = lean_ctor_get(v___x_779_, 1);
lean_inc(v_snd_780_);
lean_dec_ref(v___x_779_);
v_snd_781_ = lean_ctor_get(v_snd_780_, 1);
v___x_782_ = lean_unbox(v_snd_781_);
if (v___x_782_ == 0)
{
lean_object* v_fst_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_791_; 
v_fst_783_ = lean_ctor_get(v_snd_780_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v_snd_780_);
if (v_isSharedCheck_791_ == 0)
{
lean_object* v_unused_792_; 
v_unused_792_ = lean_ctor_get(v_snd_780_, 1);
lean_dec(v_unused_792_);
v___x_785_ = v_snd_780_;
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_fst_783_);
lean_dec(v_snd_780_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_787_; lean_object* v___x_789_; 
v___x_787_ = lean_box(0);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 1, v___x_787_);
v___x_789_ = v___x_785_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_fst_783_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v___x_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
}
else
{
lean_object* v_fst_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_801_; 
v_fst_793_ = lean_ctor_get(v_snd_780_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v_snd_780_);
if (v_isSharedCheck_801_ == 0)
{
lean_object* v_unused_802_; 
v_unused_802_ = lean_ctor_get(v_snd_780_, 1);
lean_dec(v_unused_802_);
v___x_795_ = v_snd_780_;
v_isShared_796_ = v_isSharedCheck_801_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_fst_793_);
lean_dec(v_snd_780_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_801_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_797_ = lean_box(0);
if (v_isShared_796_ == 0)
{
lean_ctor_set_tag(v___x_795_, 1);
lean_ctor_set(v___x_795_, 1, v___x_797_);
v___x_799_ = v___x_795_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_fst_793_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v___x_797_);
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
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipUntil(lean_object* v_pred_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___f_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v_snd_808_; lean_object* v_snd_809_; uint8_t v___x_810_; 
v___f_805_ = lean_alloc_closure((void*)(l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0___boxed), 2, 1);
lean_closure_set(v___f_805_, 0, v_pred_803_);
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_805_, v___x_806_, v_a_804_);
v_snd_808_ = lean_ctor_get(v___x_807_, 1);
lean_inc(v_snd_808_);
lean_dec_ref(v___x_807_);
v_snd_809_ = lean_ctor_get(v_snd_808_, 1);
v___x_810_ = lean_unbox(v_snd_809_);
if (v___x_810_ == 0)
{
lean_object* v_fst_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_819_; 
v_fst_811_ = lean_ctor_get(v_snd_808_, 0);
v_isSharedCheck_819_ = !lean_is_exclusive(v_snd_808_);
if (v_isSharedCheck_819_ == 0)
{
lean_object* v_unused_820_; 
v_unused_820_ = lean_ctor_get(v_snd_808_, 1);
lean_dec(v_unused_820_);
v___x_813_ = v_snd_808_;
v_isShared_814_ = v_isSharedCheck_819_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_fst_811_);
lean_dec(v_snd_808_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_819_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_815_; lean_object* v___x_817_; 
v___x_815_ = lean_box(0);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 1, v___x_815_);
v___x_817_ = v___x_813_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v_fst_811_);
lean_ctor_set(v_reuseFailAlloc_818_, 1, v___x_815_);
v___x_817_ = v_reuseFailAlloc_818_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
return v___x_817_;
}
}
}
else
{
lean_object* v_fst_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_829_; 
v_fst_821_ = lean_ctor_get(v_snd_808_, 0);
v_isSharedCheck_829_ = !lean_is_exclusive(v_snd_808_);
if (v_isSharedCheck_829_ == 0)
{
lean_object* v_unused_830_; 
v_unused_830_ = lean_ctor_get(v_snd_808_, 1);
lean_dec(v_unused_830_);
v___x_823_ = v_snd_808_;
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_fst_821_);
lean_dec(v_snd_808_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; lean_object* v___x_827_; 
v___x_825_ = lean_box(0);
if (v_isShared_824_ == 0)
{
lean_ctor_set_tag(v___x_823_, 1);
lean_ctor_set(v___x_823_, 1, v___x_825_);
v___x_827_ = v___x_823_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_fst_821_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v___x_825_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo(lean_object* v_pred_831_, lean_object* v_limit_832_, lean_object* v_it_833_){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v_snd_836_; lean_object* v_snd_837_; uint8_t v___x_838_; 
v___x_834_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_it_833_);
v___x_835_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v_pred_831_, v_limit_832_, v___x_834_, v_it_833_);
v_snd_836_ = lean_ctor_get(v___x_835_, 1);
lean_inc(v_snd_836_);
v_snd_837_ = lean_ctor_get(v_snd_836_, 1);
v___x_838_ = lean_unbox(v_snd_837_);
if (v___x_838_ == 0)
{
lean_object* v_fst_839_; lean_object* v_fst_840_; lean_object* v_array_841_; lean_object* v_idx_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_859_; 
v_fst_839_ = lean_ctor_get(v___x_835_, 0);
lean_inc(v_fst_839_);
lean_dec_ref(v___x_835_);
v_fst_840_ = lean_ctor_get(v_snd_836_, 0);
lean_inc(v_fst_840_);
lean_dec(v_snd_836_);
v_array_841_ = lean_ctor_get(v_it_833_, 0);
v_idx_842_ = lean_ctor_get(v_it_833_, 1);
v_isSharedCheck_859_ = !lean_is_exclusive(v_it_833_);
if (v_isSharedCheck_859_ == 0)
{
v___x_844_ = v_it_833_;
v_isShared_845_ = v_isSharedCheck_859_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_idx_842_);
lean_inc(v_array_841_);
lean_dec(v_it_833_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_859_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v_lower_847_; lean_object* v_upper_848_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___y_856_; uint8_t v___x_858_; 
v___x_853_ = lean_nat_add(v_idx_842_, v_fst_839_);
lean_dec(v_fst_839_);
v___x_854_ = lean_byte_array_size(v_array_841_);
v___x_858_ = lean_nat_dec_le(v_idx_842_, v___x_834_);
if (v___x_858_ == 0)
{
v___y_856_ = v_idx_842_;
goto v___jp_855_;
}
else
{
lean_dec(v_idx_842_);
v___y_856_ = v___x_834_;
goto v___jp_855_;
}
v___jp_846_:
{
lean_object* v___x_849_; lean_object* v___x_851_; 
v___x_849_ = l_ByteArray_toByteSlice(v_array_841_, v_lower_847_, v_upper_848_);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 1, v___x_849_);
lean_ctor_set(v___x_844_, 0, v_fst_840_);
v___x_851_ = v___x_844_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v_fst_840_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_852_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
return v___x_851_;
}
}
v___jp_855_:
{
uint8_t v___x_857_; 
v___x_857_ = lean_nat_dec_le(v___x_853_, v___x_854_);
if (v___x_857_ == 0)
{
lean_dec(v___x_853_);
v_lower_847_ = v___y_856_;
v_upper_848_ = v___x_854_;
goto v___jp_846_;
}
else
{
v_lower_847_ = v___y_856_;
v_upper_848_ = v___x_853_;
goto v___jp_846_;
}
}
}
}
else
{
lean_object* v_fst_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_868_; 
lean_dec_ref(v___x_835_);
lean_dec_ref(v_it_833_);
v_fst_860_ = lean_ctor_get(v_snd_836_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v_snd_836_);
if (v_isSharedCheck_868_ == 0)
{
lean_object* v_unused_869_; 
v_unused_869_ = lean_ctor_get(v_snd_836_, 1);
lean_dec(v_unused_869_);
v___x_862_ = v_snd_836_;
v_isShared_863_ = v_isSharedCheck_868_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_fst_860_);
lean_dec(v_snd_836_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_868_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v___x_864_; lean_object* v___x_866_; 
v___x_864_ = lean_box(0);
if (v_isShared_863_ == 0)
{
lean_ctor_set_tag(v___x_862_, 1);
lean_ctor_set(v___x_862_, 1, v___x_864_);
v___x_866_ = v___x_862_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_fst_860_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v___x_864_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo___boxed(lean_object* v_pred_870_, lean_object* v_limit_871_, lean_object* v_it_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Std_Internal_Parsec_ByteArray_takeWhileUpTo(v_pred_870_, v_limit_871_, v_it_872_);
lean_dec(v_limit_871_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1(lean_object* v_pred_877_, lean_object* v_limit_878_, lean_object* v_it_879_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v_snd_882_; lean_object* v_snd_883_; uint8_t v___x_884_; 
v___x_880_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_it_879_);
v___x_881_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v_pred_877_, v_limit_878_, v___x_880_, v_it_879_);
v_snd_882_ = lean_ctor_get(v___x_881_, 1);
lean_inc(v_snd_882_);
v_snd_883_ = lean_ctor_get(v_snd_882_, 1);
v___x_884_ = lean_unbox(v_snd_883_);
if (v___x_884_ == 0)
{
lean_object* v_fst_885_; lean_object* v_fst_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_914_; 
v_fst_885_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_fst_885_);
lean_dec_ref(v___x_881_);
v_fst_886_ = lean_ctor_get(v_snd_882_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v_snd_882_);
if (v_isSharedCheck_914_ == 0)
{
lean_object* v_unused_915_; 
v_unused_915_ = lean_ctor_get(v_snd_882_, 1);
lean_dec(v_unused_915_);
v___x_888_ = v_snd_882_;
v_isShared_889_ = v_isSharedCheck_914_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_fst_886_);
lean_dec(v_snd_882_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_914_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
uint8_t v___x_890_; 
v___x_890_ = lean_nat_dec_eq(v_fst_885_, v___x_880_);
if (v___x_890_ == 0)
{
lean_object* v_array_891_; lean_object* v_idx_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_909_; 
lean_del_object(v___x_888_);
v_array_891_ = lean_ctor_get(v_it_879_, 0);
v_idx_892_ = lean_ctor_get(v_it_879_, 1);
v_isSharedCheck_909_ = !lean_is_exclusive(v_it_879_);
if (v_isSharedCheck_909_ == 0)
{
v___x_894_ = v_it_879_;
v_isShared_895_ = v_isSharedCheck_909_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_idx_892_);
lean_inc(v_array_891_);
lean_dec(v_it_879_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_909_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v_lower_897_; lean_object* v_upper_898_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___y_906_; uint8_t v___x_908_; 
v___x_903_ = lean_nat_add(v_idx_892_, v_fst_885_);
lean_dec(v_fst_885_);
v___x_904_ = lean_byte_array_size(v_array_891_);
v___x_908_ = lean_nat_dec_le(v_idx_892_, v___x_880_);
if (v___x_908_ == 0)
{
v___y_906_ = v_idx_892_;
goto v___jp_905_;
}
else
{
lean_dec(v_idx_892_);
v___y_906_ = v___x_880_;
goto v___jp_905_;
}
v___jp_896_:
{
lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_899_ = l_ByteArray_toByteSlice(v_array_891_, v_lower_897_, v_upper_898_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 1, v___x_899_);
lean_ctor_set(v___x_894_, 0, v_fst_886_);
v___x_901_ = v___x_894_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_fst_886_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v___x_899_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
v___jp_905_:
{
uint8_t v___x_907_; 
v___x_907_ = lean_nat_dec_le(v___x_903_, v___x_904_);
if (v___x_907_ == 0)
{
lean_dec(v___x_903_);
v_lower_897_ = v___y_906_;
v_upper_898_ = v___x_904_;
goto v___jp_896_;
}
else
{
v_lower_897_ = v___y_906_;
v_upper_898_ = v___x_903_;
goto v___jp_896_;
}
}
}
}
else
{
lean_object* v___x_910_; lean_object* v___x_912_; 
lean_dec(v_fst_886_);
lean_dec(v_fst_885_);
v___x_910_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__1));
if (v_isShared_889_ == 0)
{
lean_ctor_set_tag(v___x_888_, 1);
lean_ctor_set(v___x_888_, 1, v___x_910_);
lean_ctor_set(v___x_888_, 0, v_it_879_);
v___x_912_ = v___x_888_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_it_879_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v___x_910_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
else
{
lean_object* v_fst_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_924_; 
lean_dec_ref(v___x_881_);
lean_dec_ref(v_it_879_);
v_fst_916_ = lean_ctor_get(v_snd_882_, 0);
v_isSharedCheck_924_ = !lean_is_exclusive(v_snd_882_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; 
v_unused_925_ = lean_ctor_get(v_snd_882_, 1);
lean_dec(v_unused_925_);
v___x_918_ = v_snd_882_;
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_fst_916_);
lean_dec(v_snd_882_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = lean_box(0);
if (v_isShared_919_ == 0)
{
lean_ctor_set_tag(v___x_918_, 1);
lean_ctor_set(v___x_918_, 1, v___x_920_);
v___x_922_ = v___x_918_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v_fst_916_);
lean_ctor_set(v_reuseFailAlloc_923_, 1, v___x_920_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___boxed(lean_object* v_pred_926_, lean_object* v_limit_927_, lean_object* v_it_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1(v_pred_926_, v_limit_927_, v_it_928_);
lean_dec(v_limit_927_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntilUpTo(lean_object* v_pred_930_, lean_object* v_limit_931_, lean_object* v_a_932_){
_start:
{
lean_object* v___f_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v_snd_936_; lean_object* v_snd_937_; uint8_t v___x_938_; 
v___f_933_ = lean_alloc_closure((void*)(l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0___boxed), 2, 1);
lean_closure_set(v___f_933_, 0, v_pred_930_);
v___x_934_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_932_);
v___x_935_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_933_, v_limit_931_, v___x_934_, v_a_932_);
v_snd_936_ = lean_ctor_get(v___x_935_, 1);
lean_inc(v_snd_936_);
v_snd_937_ = lean_ctor_get(v_snd_936_, 1);
v___x_938_ = lean_unbox(v_snd_937_);
if (v___x_938_ == 0)
{
lean_object* v_fst_939_; lean_object* v_fst_940_; lean_object* v_array_941_; lean_object* v_idx_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_959_; 
v_fst_939_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_fst_939_);
lean_dec_ref(v___x_935_);
v_fst_940_ = lean_ctor_get(v_snd_936_, 0);
lean_inc(v_fst_940_);
lean_dec(v_snd_936_);
v_array_941_ = lean_ctor_get(v_a_932_, 0);
v_idx_942_ = lean_ctor_get(v_a_932_, 1);
v_isSharedCheck_959_ = !lean_is_exclusive(v_a_932_);
if (v_isSharedCheck_959_ == 0)
{
v___x_944_ = v_a_932_;
v_isShared_945_ = v_isSharedCheck_959_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_idx_942_);
lean_inc(v_array_941_);
lean_dec(v_a_932_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_959_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v_lower_947_; lean_object* v_upper_948_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___y_956_; uint8_t v___x_958_; 
v___x_953_ = lean_nat_add(v_idx_942_, v_fst_939_);
lean_dec(v_fst_939_);
v___x_954_ = lean_byte_array_size(v_array_941_);
v___x_958_ = lean_nat_dec_le(v_idx_942_, v___x_934_);
if (v___x_958_ == 0)
{
v___y_956_ = v_idx_942_;
goto v___jp_955_;
}
else
{
lean_dec(v_idx_942_);
v___y_956_ = v___x_934_;
goto v___jp_955_;
}
v___jp_946_:
{
lean_object* v___x_949_; lean_object* v___x_951_; 
v___x_949_ = l_ByteArray_toByteSlice(v_array_941_, v_lower_947_, v_upper_948_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 1, v___x_949_);
lean_ctor_set(v___x_944_, 0, v_fst_940_);
v___x_951_ = v___x_944_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_fst_940_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v___x_949_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
}
v___jp_955_:
{
uint8_t v___x_957_; 
v___x_957_ = lean_nat_dec_le(v___x_953_, v___x_954_);
if (v___x_957_ == 0)
{
lean_dec(v___x_953_);
v_lower_947_ = v___y_956_;
v_upper_948_ = v___x_954_;
goto v___jp_946_;
}
else
{
v_lower_947_ = v___y_956_;
v_upper_948_ = v___x_953_;
goto v___jp_946_;
}
}
}
}
else
{
lean_object* v_fst_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_968_; 
lean_dec_ref(v___x_935_);
lean_dec_ref(v_a_932_);
v_fst_960_ = lean_ctor_get(v_snd_936_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v_snd_936_);
if (v_isSharedCheck_968_ == 0)
{
lean_object* v_unused_969_; 
v_unused_969_ = lean_ctor_get(v_snd_936_, 1);
lean_dec(v_unused_969_);
v___x_962_ = v_snd_936_;
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_fst_960_);
lean_dec(v_snd_936_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_966_; 
v___x_964_ = lean_box(0);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 1);
lean_ctor_set(v___x_962_, 1, v___x_964_);
v___x_966_ = v___x_962_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_fst_960_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v___x_964_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeUntilUpTo___boxed(lean_object* v_pred_970_, lean_object* v_limit_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Std_Internal_Parsec_ByteArray_takeUntilUpTo(v_pred_970_, v_limit_971_, v_a_972_);
lean_dec(v_limit_971_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileAtMost(lean_object* v_pred_974_, lean_object* v_limit_975_, lean_object* v_it_976_){
_start:
{
lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v_snd_979_; lean_object* v_fst_980_; lean_object* v_fst_981_; lean_object* v_array_982_; lean_object* v_idx_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_1000_; 
v___x_977_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_it_976_);
v___x_978_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v_pred_974_, v_limit_975_, v___x_977_, v_it_976_);
v_snd_979_ = lean_ctor_get(v___x_978_, 1);
lean_inc(v_snd_979_);
v_fst_980_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_fst_980_);
lean_dec_ref(v___x_978_);
v_fst_981_ = lean_ctor_get(v_snd_979_, 0);
lean_inc(v_fst_981_);
lean_dec(v_snd_979_);
v_array_982_ = lean_ctor_get(v_it_976_, 0);
v_idx_983_ = lean_ctor_get(v_it_976_, 1);
v_isSharedCheck_1000_ = !lean_is_exclusive(v_it_976_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_985_ = v_it_976_;
v_isShared_986_ = v_isSharedCheck_1000_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_idx_983_);
lean_inc(v_array_982_);
lean_dec(v_it_976_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_1000_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v_lower_988_; lean_object* v_upper_989_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___y_997_; uint8_t v___x_999_; 
v___x_994_ = lean_nat_add(v_idx_983_, v_fst_980_);
lean_dec(v_fst_980_);
v___x_995_ = lean_byte_array_size(v_array_982_);
v___x_999_ = lean_nat_dec_le(v_idx_983_, v___x_977_);
if (v___x_999_ == 0)
{
v___y_997_ = v_idx_983_;
goto v___jp_996_;
}
else
{
lean_dec(v_idx_983_);
v___y_997_ = v___x_977_;
goto v___jp_996_;
}
v___jp_987_:
{
lean_object* v___x_990_; lean_object* v___x_992_; 
v___x_990_ = l_ByteArray_toByteSlice(v_array_982_, v_lower_988_, v_upper_989_);
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 1, v___x_990_);
lean_ctor_set(v___x_985_, 0, v_fst_981_);
v___x_992_ = v___x_985_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_fst_981_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v___x_990_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
v___jp_996_:
{
uint8_t v___x_998_; 
v___x_998_ = lean_nat_dec_le(v___x_994_, v___x_995_);
if (v___x_998_ == 0)
{
lean_dec(v___x_994_);
v_lower_988_ = v___y_997_;
v_upper_989_ = v___x_995_;
goto v___jp_987_;
}
else
{
v_lower_988_ = v___y_997_;
v_upper_989_ = v___x_994_;
goto v___jp_987_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhileAtMost___boxed(lean_object* v_pred_1001_, lean_object* v_limit_1002_, lean_object* v_it_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_Std_Internal_Parsec_ByteArray_takeWhileAtMost(v_pred_1001_, v_limit_1002_, v_it_1003_);
lean_dec(v_limit_1002_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhile1AtMost(lean_object* v_pred_1005_, lean_object* v_limit_1006_, lean_object* v_it_1007_){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v_snd_1010_; lean_object* v_fst_1011_; lean_object* v_fst_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1040_; 
v___x_1008_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_it_1007_);
v___x_1009_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v_pred_1005_, v_limit_1006_, v___x_1008_, v_it_1007_);
v_snd_1010_ = lean_ctor_get(v___x_1009_, 1);
lean_inc(v_snd_1010_);
v_fst_1011_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_fst_1011_);
lean_dec_ref(v___x_1009_);
v_fst_1012_ = lean_ctor_get(v_snd_1010_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v_snd_1010_);
if (v_isSharedCheck_1040_ == 0)
{
lean_object* v_unused_1041_; 
v_unused_1041_ = lean_ctor_get(v_snd_1010_, 1);
lean_dec(v_unused_1041_);
v___x_1014_ = v_snd_1010_;
v_isShared_1015_ = v_isSharedCheck_1040_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_fst_1012_);
lean_dec(v_snd_1010_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1040_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
uint8_t v___x_1016_; 
v___x_1016_ = lean_nat_dec_eq(v_fst_1011_, v___x_1008_);
if (v___x_1016_ == 0)
{
lean_object* v_array_1017_; lean_object* v_idx_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1035_; 
lean_del_object(v___x_1014_);
v_array_1017_ = lean_ctor_get(v_it_1007_, 0);
v_idx_1018_ = lean_ctor_get(v_it_1007_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_it_1007_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1020_ = v_it_1007_;
v_isShared_1021_ = v_isSharedCheck_1035_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_idx_1018_);
lean_inc(v_array_1017_);
lean_dec(v_it_1007_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1035_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v_lower_1023_; lean_object* v_upper_1024_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___y_1032_; uint8_t v___x_1034_; 
v___x_1029_ = lean_nat_add(v_idx_1018_, v_fst_1011_);
lean_dec(v_fst_1011_);
v___x_1030_ = lean_byte_array_size(v_array_1017_);
v___x_1034_ = lean_nat_dec_le(v_idx_1018_, v___x_1008_);
if (v___x_1034_ == 0)
{
v___y_1032_ = v_idx_1018_;
goto v___jp_1031_;
}
else
{
lean_dec(v_idx_1018_);
v___y_1032_ = v___x_1008_;
goto v___jp_1031_;
}
v___jp_1022_:
{
lean_object* v___x_1025_; lean_object* v___x_1027_; 
v___x_1025_ = l_ByteArray_toByteSlice(v_array_1017_, v_lower_1023_, v_upper_1024_);
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 1, v___x_1025_);
lean_ctor_set(v___x_1020_, 0, v_fst_1012_);
v___x_1027_ = v___x_1020_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_fst_1012_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v___x_1025_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
v___jp_1031_:
{
uint8_t v___x_1033_; 
v___x_1033_ = lean_nat_dec_le(v___x_1029_, v___x_1030_);
if (v___x_1033_ == 0)
{
lean_dec(v___x_1029_);
v_lower_1023_ = v___y_1032_;
v_upper_1024_ = v___x_1030_;
goto v___jp_1022_;
}
else
{
v_lower_1023_ = v___y_1032_;
v_upper_1024_ = v___x_1029_;
goto v___jp_1022_;
}
}
}
}
else
{
lean_object* v___x_1036_; lean_object* v___x_1038_; 
lean_dec(v_fst_1012_);
lean_dec(v_fst_1011_);
v___x_1036_ = ((lean_object*)(l_Std_Internal_Parsec_ByteArray_takeWhileUpTo1___closed__1));
if (v_isShared_1015_ == 0)
{
lean_ctor_set_tag(v___x_1014_, 1);
lean_ctor_set(v___x_1014_, 1, v___x_1036_);
lean_ctor_set(v___x_1014_, 0, v_it_1007_);
v___x_1038_ = v___x_1014_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_it_1007_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_takeWhile1AtMost___boxed(lean_object* v_pred_1042_, lean_object* v_limit_1043_, lean_object* v_it_1044_){
_start:
{
lean_object* v_res_1045_; 
v_res_1045_ = l_Std_Internal_Parsec_ByteArray_takeWhile1AtMost(v_pred_1042_, v_limit_1043_, v_it_1044_);
lean_dec(v_limit_1043_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipWhileUpTo(lean_object* v_pred_1046_, lean_object* v_limit_1047_, lean_object* v_it_1048_){
_start:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v_snd_1051_; lean_object* v_snd_1052_; uint8_t v___x_1053_; 
v___x_1049_ = lean_unsigned_to_nat(0u);
v___x_1050_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v_pred_1046_, v_limit_1047_, v___x_1049_, v_it_1048_);
v_snd_1051_ = lean_ctor_get(v___x_1050_, 1);
lean_inc(v_snd_1051_);
lean_dec_ref(v___x_1050_);
v_snd_1052_ = lean_ctor_get(v_snd_1051_, 1);
v___x_1053_ = lean_unbox(v_snd_1052_);
if (v___x_1053_ == 0)
{
lean_object* v_fst_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1062_; 
v_fst_1054_ = lean_ctor_get(v_snd_1051_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_snd_1051_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; 
v_unused_1063_ = lean_ctor_get(v_snd_1051_, 1);
lean_dec(v_unused_1063_);
v___x_1056_ = v_snd_1051_;
v_isShared_1057_ = v_isSharedCheck_1062_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_fst_1054_);
lean_dec(v_snd_1051_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1062_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1058_; lean_object* v___x_1060_; 
v___x_1058_ = lean_box(0);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v___x_1058_);
v___x_1060_ = v___x_1056_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_fst_1054_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v___x_1058_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
}
else
{
lean_object* v_fst_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1072_; 
v_fst_1064_ = lean_ctor_get(v_snd_1051_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_snd_1051_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v_snd_1051_, 1);
lean_dec(v_unused_1073_);
v___x_1066_ = v_snd_1051_;
v_isShared_1067_ = v_isSharedCheck_1072_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_fst_1064_);
lean_dec(v_snd_1051_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1072_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1068_; lean_object* v___x_1070_; 
v___x_1068_ = lean_box(0);
if (v_isShared_1067_ == 0)
{
lean_ctor_set_tag(v___x_1066_, 1);
lean_ctor_set(v___x_1066_, 1, v___x_1068_);
v___x_1070_ = v___x_1066_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_fst_1064_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v___x_1068_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipWhileUpTo___boxed(lean_object* v_pred_1074_, lean_object* v_limit_1075_, lean_object* v_it_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l_Std_Internal_Parsec_ByteArray_skipWhileUpTo(v_pred_1074_, v_limit_1075_, v_it_1076_);
lean_dec(v_limit_1075_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipUntilUpTo(lean_object* v_pred_1078_, lean_object* v_limit_1079_, lean_object* v_a_1080_){
_start:
{
lean_object* v___f_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v_snd_1084_; lean_object* v_snd_1085_; uint8_t v___x_1086_; 
v___f_1081_ = lean_alloc_closure((void*)(l_Std_Internal_Parsec_ByteArray_takeUntil___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1081_, 0, v_pred_1078_);
v___x_1082_ = lean_unsigned_to_nat(0u);
v___x_1083_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_1081_, v_limit_1079_, v___x_1082_, v_a_1080_);
v_snd_1084_ = lean_ctor_get(v___x_1083_, 1);
lean_inc(v_snd_1084_);
lean_dec_ref(v___x_1083_);
v_snd_1085_ = lean_ctor_get(v_snd_1084_, 1);
v___x_1086_ = lean_unbox(v_snd_1085_);
if (v___x_1086_ == 0)
{
lean_object* v_fst_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1095_; 
v_fst_1087_ = lean_ctor_get(v_snd_1084_, 0);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_snd_1084_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; 
v_unused_1096_ = lean_ctor_get(v_snd_1084_, 1);
lean_dec(v_unused_1096_);
v___x_1089_ = v_snd_1084_;
v_isShared_1090_ = v_isSharedCheck_1095_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_fst_1087_);
lean_dec(v_snd_1084_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1095_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1091_; lean_object* v___x_1093_; 
v___x_1091_ = lean_box(0);
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 1, v___x_1091_);
v___x_1093_ = v___x_1089_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_fst_1087_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v___x_1091_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
return v___x_1093_;
}
}
}
else
{
lean_object* v_fst_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1105_; 
v_fst_1097_ = lean_ctor_get(v_snd_1084_, 0);
v_isSharedCheck_1105_ = !lean_is_exclusive(v_snd_1084_);
if (v_isSharedCheck_1105_ == 0)
{
lean_object* v_unused_1106_; 
v_unused_1106_ = lean_ctor_get(v_snd_1084_, 1);
lean_dec(v_unused_1106_);
v___x_1099_ = v_snd_1084_;
v_isShared_1100_ = v_isSharedCheck_1105_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_fst_1097_);
lean_dec(v_snd_1084_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1105_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1101_; lean_object* v___x_1103_; 
v___x_1101_ = lean_box(0);
if (v_isShared_1100_ == 0)
{
lean_ctor_set_tag(v___x_1099_, 1);
lean_ctor_set(v___x_1099_, 1, v___x_1101_);
v___x_1103_ = v___x_1099_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_fst_1097_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v___x_1101_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_ByteArray_skipUntilUpTo___boxed(lean_object* v_pred_1107_, lean_object* v_limit_1108_, lean_object* v_a_1109_){
_start:
{
lean_object* v_res_1110_; 
v_res_1110_ = l_Std_Internal_Parsec_ByteArray_skipUntilUpTo(v_pred_1107_, v_limit_1108_, v_a_1109_);
lean_dec(v_limit_1108_);
return v_res_1110_;
}
}
lean_object* runtime_initialize_Std_Internal_Parsec_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_ByteSlice(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_Parsec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_ByteSlice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_Parsec_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_ByteSlice(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_Parsec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_ByteSlice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_Parsec_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_Parsec_ByteArray(builtin);
}
#ifdef __cplusplus
}
#endif
