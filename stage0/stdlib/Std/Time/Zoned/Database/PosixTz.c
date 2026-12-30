// Lean compiler output
// Module: Std.Time.Zoned.Database.PosixTz
// Imports: public import Std.Internal.Parsec public import Std.Time.Zoned.ZoneRules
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
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run___redArg(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "digit expected"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__0 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__0_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__1_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__2 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__2_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " out of range"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__3 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '+'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__1_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__2 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__2_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '-'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__3 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__3_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__3_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__4 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__4_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__5;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS_spec__2(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hour "};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__0 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__0_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " out of range 0-"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__1_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "167"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__2 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__2_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__4;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: ':'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__6 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__6_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__6_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__7 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__7_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "second"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__9 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__9_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "minute"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__10 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__10_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseOffset(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "condition not satisfied"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName___closed__0 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ASCII letter expected"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '>'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__1_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__2 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___lam__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'M'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__0 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__0_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__1_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__2;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "month"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__3 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__3_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '.'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__4 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__4_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__4_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__5 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__5_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__7;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "week"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__8 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__8_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "day "};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__9 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__9_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " out of range 0-6"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__10 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__10_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__11;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec(lean_object*);
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'J'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__0 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__0_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__1_value;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Julian day"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__3 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__0 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__0_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "day"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseDstOffset(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseDstOffset___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSpec(lean_object*);
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__0;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__1;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '/'"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__2 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__2_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__2_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__3 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: ','"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__1 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__1_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__2 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__2_value;
static const lean_string_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "empty timezone name"};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__3 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__3_value;
static const lean_ctor_object l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__3_value)}};
static const lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__4 = (const lean_object*)&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__4_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_parsePosixTz(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_parsePosixTz___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(lean_object* v_lo_6_, lean_object* v_hi_7_, lean_object* v_name_8_, lean_object* v_extra_9_, lean_object* v_a_10_){
_start:
{
lean_object* v_fst_14_; lean_object* v_snd_15_; lean_object* v___x_16_; uint8_t v_decide_17_; 
v_fst_14_ = lean_ctor_get(v_a_10_, 0);
v_snd_15_ = lean_ctor_get(v_a_10_, 1);
v___x_16_ = lean_string_utf8_byte_size(v_fst_14_);
v_decide_17_ = lean_nat_dec_eq(v_snd_15_, v___x_16_);
if (v_decide_17_ == 0)
{
uint32_t v_c_18_; uint32_t v___x_19_; uint8_t v___x_20_; 
v_c_18_ = lean_string_utf8_get_fast(v_fst_14_, v_snd_15_);
v___x_19_ = 48;
v___x_20_ = lean_uint32_dec_le(v___x_19_, v_c_18_);
if (v___x_20_ == 0)
{
lean_dec_ref(v_extra_9_);
lean_dec_ref(v_name_8_);
goto v___jp_11_;
}
else
{
uint32_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 57;
v___x_22_ = lean_uint32_dec_le(v_c_18_, v___x_21_);
if (v___x_22_ == 0)
{
lean_dec_ref(v_extra_9_);
lean_dec_ref(v_name_8_);
goto v___jp_11_;
}
else
{
lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_65_; 
lean_inc(v_snd_15_);
lean_inc(v_fst_14_);
v_isSharedCheck_65_ = !lean_is_exclusive(v_a_10_);
if (v_isSharedCheck_65_ == 0)
{
lean_object* v_unused_66_; lean_object* v_unused_67_; 
v_unused_66_ = lean_ctor_get(v_a_10_, 1);
lean_dec(v_unused_66_);
v_unused_67_ = lean_ctor_get(v_a_10_, 0);
lean_dec(v_unused_67_);
v___x_24_ = v_a_10_;
v_isShared_25_ = v_isSharedCheck_65_;
goto v_resetjp_23_;
}
else
{
lean_dec(v_a_10_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_65_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v_fst_31_; lean_object* v_snd_32_; lean_object* v___x_34_; uint8_t v_isShared_35_; uint8_t v_isSharedCheck_64_; 
v___x_26_ = lean_string_utf8_next_fast(v_fst_14_, v_snd_15_);
lean_dec(v_snd_15_);
v___x_27_ = lean_uint32_to_nat(v_c_18_);
v___x_28_ = lean_unsigned_to_nat(48u);
v___x_29_ = lean_nat_sub(v___x_27_, v___x_28_);
lean_dec(v___x_27_);
v___x_30_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(v_fst_14_, v___x_26_, v___x_29_);
v_fst_31_ = lean_ctor_get(v___x_30_, 0);
v_snd_32_ = lean_ctor_get(v___x_30_, 1);
v_isSharedCheck_64_ = !lean_is_exclusive(v___x_30_);
if (v_isSharedCheck_64_ == 0)
{
v___x_34_ = v___x_30_;
v_isShared_35_ = v_isSharedCheck_64_;
goto v_resetjp_33_;
}
else
{
lean_inc(v_snd_32_);
lean_inc(v_fst_31_);
lean_dec(v___x_30_);
v___x_34_ = lean_box(0);
v_isShared_35_ = v_isSharedCheck_64_;
goto v_resetjp_33_;
}
v_resetjp_33_:
{
lean_object* v___x_37_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 1, v_snd_32_);
v___x_37_ = v___x_24_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v_fst_14_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_snd_32_);
v___x_37_ = v_reuseFailAlloc_63_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
lean_object* v___x_38_; lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_38_ = lean_nat_to_int(v_fst_31_);
lean_inc(v___x_38_);
v___x_50_ = lean_apply_1(v_extra_9_, v___x_38_);
v___x_51_ = lean_unbox(v___x_50_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
lean_del_object(v___x_34_);
v___x_52_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__2));
v___x_53_ = lean_string_append(v_name_8_, v___x_52_);
v___x_54_ = l_Int_repr(v___x_38_);
lean_dec(v___x_38_);
v___x_55_ = lean_string_append(v___x_53_, v___x_54_);
lean_dec_ref(v___x_54_);
v___x_56_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__3));
v___x_57_ = lean_string_append(v___x_55_, v___x_56_);
v___x_58_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
v___x_59_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_37_);
lean_ctor_set(v___x_59_, 1, v___x_58_);
return v___x_59_;
}
else
{
uint8_t v___x_60_; 
v___x_60_ = lean_int_dec_le(v_lo_6_, v___x_38_);
if (v___x_60_ == 0)
{
goto v___jp_39_;
}
else
{
uint8_t v___x_61_; 
v___x_61_ = lean_int_dec_le(v___x_38_, v_hi_7_);
if (v___x_61_ == 0)
{
goto v___jp_39_;
}
else
{
lean_object* v___x_62_; 
lean_del_object(v___x_34_);
lean_dec_ref(v_name_8_);
v___x_62_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_37_);
lean_ctor_set(v___x_62_, 1, v___x_38_);
return v___x_62_;
}
}
}
v___jp_39_:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_40_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__2));
v___x_41_ = lean_string_append(v_name_8_, v___x_40_);
v___x_42_ = l_Int_repr(v___x_38_);
lean_dec(v___x_38_);
v___x_43_ = lean_string_append(v___x_41_, v___x_42_);
lean_dec_ref(v___x_42_);
v___x_44_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__3));
v___x_45_ = lean_string_append(v___x_43_, v___x_44_);
v___x_46_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
if (v_isShared_35_ == 0)
{
lean_ctor_set_tag(v___x_34_, 1);
lean_ctor_set(v___x_34_, 1, v___x_46_);
lean_ctor_set(v___x_34_, 0, v___x_37_);
v___x_48_ = v___x_34_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v___x_37_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v___x_46_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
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
lean_object* v___x_68_; lean_object* v___x_69_; 
lean_dec_ref(v_extra_9_);
lean_dec_ref(v_name_8_);
v___x_68_ = lean_box(0);
v___x_69_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_69_, 0, v_a_10_);
lean_ctor_set(v___x_69_, 1, v___x_68_);
return v___x_69_;
}
v___jp_11_:
{
lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_12_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__1));
v___x_13_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_13_, 0, v_a_10_);
lean_ctor_set(v___x_13_, 1, v___x_12_);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___boxed(lean_object* v_lo_70_, lean_object* v_hi_71_, lean_object* v_name_72_, lean_object* v_extra_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v_lo_70_, v_hi_71_, v_name_72_, v_extra_73_, v_a_74_);
lean_dec(v_hi_71_);
lean_dec(v_lo_70_);
return v_res_75_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = lean_unsigned_to_nat(1u);
v___x_77_ = lean_nat_to_int(v___x_76_);
return v___x_77_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__5(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0);
v___x_85_ = lean_int_neg(v___x_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign(lean_object* v_a_86_){
_start:
{
lean_object* v_fst_87_; lean_object* v_snd_88_; lean_object* v_err_90_; lean_object* v_err_96_; lean_object* v___x_118_; uint8_t v_decide_119_; 
v_fst_87_ = lean_ctor_get(v_a_86_, 0);
v_snd_88_ = lean_ctor_get(v_a_86_, 1);
v___x_118_ = lean_string_utf8_byte_size(v_fst_87_);
v_decide_119_ = lean_nat_dec_eq(v_snd_88_, v___x_118_);
if (v_decide_119_ == 0)
{
uint32_t v___x_120_; uint32_t v_c_121_; uint8_t v___x_122_; 
v___x_120_ = 45;
v_c_121_ = lean_string_utf8_get_fast(v_fst_87_, v_snd_88_);
v___x_122_ = lean_uint32_dec_eq(v_c_121_, v___x_120_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; 
v___x_123_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__4));
v_err_96_ = v___x_123_;
goto v___jp_95_;
}
else
{
lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_133_; 
lean_inc(v_snd_88_);
lean_inc(v_fst_87_);
v_isSharedCheck_133_ = !lean_is_exclusive(v_a_86_);
if (v_isSharedCheck_133_ == 0)
{
lean_object* v_unused_134_; lean_object* v_unused_135_; 
v_unused_134_ = lean_ctor_get(v_a_86_, 1);
lean_dec(v_unused_134_);
v_unused_135_ = lean_ctor_get(v_a_86_, 0);
lean_dec(v_unused_135_);
v___x_125_ = v_a_86_;
v_isShared_126_ = v_isSharedCheck_133_;
goto v_resetjp_124_;
}
else
{
lean_dec(v_a_86_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_133_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v_it_x27_129_; 
v___x_127_ = lean_string_utf8_next_fast(v_fst_87_, v_snd_88_);
lean_dec(v_snd_88_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 1, v___x_127_);
v_it_x27_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_fst_87_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v___x_127_);
v_it_x27_129_ = v_reuseFailAlloc_132_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__5, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__5_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__5);
v___x_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_131_, 0, v_it_x27_129_);
lean_ctor_set(v___x_131_, 1, v___x_130_);
return v___x_131_;
}
}
}
}
else
{
lean_object* v___x_136_; 
v___x_136_ = lean_box(0);
v_err_96_ = v___x_136_;
goto v___jp_95_;
}
v___jp_89_:
{
uint8_t v_decide_91_; 
v_decide_91_ = lean_nat_dec_eq(v_snd_88_, v_snd_88_);
if (v_decide_91_ == 0)
{
lean_object* v___x_92_; 
lean_inc(v_err_90_);
v___x_92_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_92_, 0, v_a_86_);
lean_ctor_set(v___x_92_, 1, v_err_90_);
return v___x_92_;
}
else
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0);
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v_a_86_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
return v___x_94_;
}
}
v___jp_95_:
{
uint8_t v_decide_97_; 
v_decide_97_ = lean_nat_dec_eq(v_snd_88_, v_snd_88_);
if (v_decide_97_ == 0)
{
lean_object* v___x_98_; 
lean_inc(v_err_96_);
v___x_98_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_98_, 0, v_a_86_);
lean_ctor_set(v___x_98_, 1, v_err_96_);
return v___x_98_;
}
else
{
lean_object* v___x_99_; uint8_t v_decide_100_; 
v___x_99_ = lean_string_utf8_byte_size(v_fst_87_);
v_decide_100_ = lean_nat_dec_eq(v_snd_88_, v___x_99_);
if (v_decide_100_ == 0)
{
uint32_t v___x_101_; uint32_t v_c_102_; uint8_t v___x_103_; 
v___x_101_ = 43;
v_c_102_ = lean_string_utf8_get_fast(v_fst_87_, v_snd_88_);
v___x_103_ = lean_uint32_dec_eq(v_c_102_, v___x_101_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; 
v___x_104_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__2));
v_err_90_ = v___x_104_;
goto v___jp_89_;
}
else
{
lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_114_; 
lean_inc(v_snd_88_);
lean_inc(v_fst_87_);
v_isSharedCheck_114_ = !lean_is_exclusive(v_a_86_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; lean_object* v_unused_116_; 
v_unused_115_ = lean_ctor_get(v_a_86_, 1);
lean_dec(v_unused_115_);
v_unused_116_ = lean_ctor_get(v_a_86_, 0);
lean_dec(v_unused_116_);
v___x_106_ = v_a_86_;
v_isShared_107_ = v_isSharedCheck_114_;
goto v_resetjp_105_;
}
else
{
lean_dec(v_a_86_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_114_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v___x_108_; lean_object* v_it_x27_110_; 
v___x_108_ = lean_string_utf8_next_fast(v_fst_87_, v_snd_88_);
lean_dec(v_snd_88_);
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 1, v___x_108_);
v_it_x27_110_ = v___x_106_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v_fst_87_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v___x_108_);
v_it_x27_110_ = v_reuseFailAlloc_113_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0);
v___x_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_112_, 0, v_it_x27_110_);
lean_ctor_set(v___x_112_, 1, v___x_111_);
return v___x_112_;
}
}
}
}
else
{
lean_object* v___x_117_; 
v___x_117_ = lean_box(0);
v_err_90_ = v___x_117_;
goto v___jp_89_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS_spec__0(lean_object* v_a_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = lean_nat_to_int(v_a_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS_spec__2(lean_object* v_a_139_){
_start:
{
lean_object* v___x_140_; 
v___x_140_ = l_Rat_ofInt(v_a_139_);
return v___x_140_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0(uint8_t v___x_141_, lean_object* v_x_142_){
_start:
{
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0___boxed(lean_object* v___x_143_, lean_object* v_x_144_){
_start:
{
uint8_t v___x_3242__boxed_145_; uint8_t v_res_146_; lean_object* v_r_147_; 
v___x_3242__boxed_145_ = lean_unbox(v___x_143_);
v_res_146_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0(v___x_3242__boxed_145_, v_x_144_);
lean_dec(v_x_144_);
v_r_147_ = lean_box(v_res_146_);
return v_r_147_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_unsigned_to_nat(3600u);
v___x_152_ = lean_nat_to_int(v___x_151_);
return v___x_152_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__4(void){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_unsigned_to_nat(60u);
v___x_154_ = lean_nat_to_int(v___x_153_);
return v___x_154_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_155_ = lean_unsigned_to_nat(0u);
v___x_156_ = lean_nat_to_int(v___x_155_);
return v___x_156_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_160_ = lean_unsigned_to_nat(59u);
v___x_161_ = lean_nat_to_int(v___x_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS(lean_object* v_maxHour_164_, lean_object* v_a_165_){
_start:
{
lean_object* v_fst_169_; lean_object* v_snd_170_; lean_object* v___x_171_; uint8_t v_decide_172_; 
v_fst_169_ = lean_ctor_get(v_a_165_, 0);
v_snd_170_ = lean_ctor_get(v_a_165_, 1);
v___x_171_ = lean_string_utf8_byte_size(v_fst_169_);
v_decide_172_ = lean_nat_dec_eq(v_snd_170_, v___x_171_);
if (v_decide_172_ == 0)
{
uint32_t v_c_173_; uint32_t v___x_174_; uint8_t v___x_175_; 
v_c_173_ = lean_string_utf8_get_fast(v_fst_169_, v_snd_170_);
v___x_174_ = 48;
v___x_175_ = lean_uint32_dec_le(v___x_174_, v_c_173_);
if (v___x_175_ == 0)
{
goto v___jp_166_;
}
else
{
uint32_t v___x_176_; uint8_t v___x_177_; 
v___x_176_ = 57;
v___x_177_ = lean_uint32_dec_le(v_c_173_, v___x_176_);
if (v___x_177_ == 0)
{
goto v___jp_166_;
}
else
{
lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_288_; 
lean_inc(v_snd_170_);
lean_inc(v_fst_169_);
v_isSharedCheck_288_ = !lean_is_exclusive(v_a_165_);
if (v_isSharedCheck_288_ == 0)
{
lean_object* v_unused_289_; lean_object* v_unused_290_; 
v_unused_289_ = lean_ctor_get(v_a_165_, 1);
lean_dec(v_unused_289_);
v_unused_290_ = lean_ctor_get(v_a_165_, 0);
lean_dec(v_unused_290_);
v___x_179_ = v_a_165_;
v_isShared_180_ = v_isSharedCheck_288_;
goto v_resetjp_178_;
}
else
{
lean_dec(v_a_165_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_288_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v_fst_186_; lean_object* v_snd_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_287_; 
v___x_181_ = lean_string_utf8_next_fast(v_fst_169_, v_snd_170_);
lean_dec(v_snd_170_);
v___x_182_ = lean_uint32_to_nat(v_c_173_);
v___x_183_ = lean_unsigned_to_nat(48u);
v___x_184_ = lean_nat_sub(v___x_182_, v___x_183_);
lean_dec(v___x_182_);
v___x_185_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(v_fst_169_, v___x_181_, v___x_184_);
v_fst_186_ = lean_ctor_get(v___x_185_, 0);
v_snd_187_ = lean_ctor_get(v___x_185_, 1);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_185_);
if (v_isSharedCheck_287_ == 0)
{
v___x_189_ = v___x_185_;
v_isShared_190_ = v_isSharedCheck_287_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_snd_187_);
lean_inc(v_fst_186_);
lean_dec(v___x_185_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_287_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_192_; 
lean_inc(v_snd_187_);
lean_inc(v_fst_169_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v_snd_187_);
v___x_192_ = v___x_179_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_fst_169_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_snd_187_);
v___x_192_ = v_reuseFailAlloc_286_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
uint8_t v___x_193_; 
v___x_193_ = lean_nat_dec_lt(v_maxHour_164_, v_fst_186_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_194_ = lean_unsigned_to_nat(167u);
v___x_195_ = lean_nat_dec_le(v_fst_186_, v___x_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
lean_dec(v_snd_187_);
lean_dec(v_fst_169_);
v___x_196_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__0));
v___x_197_ = l_Nat_reprFast(v_fst_186_);
lean_dec(v_fst_186_);
v___x_198_ = lean_string_append(v___x_196_, v___x_197_);
lean_dec_ref(v___x_197_);
v___x_199_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__1));
v___x_200_ = lean_string_append(v___x_198_, v___x_199_);
v___x_201_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__2));
v___x_202_ = lean_string_append(v___x_200_, v___x_201_);
v___x_203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_203_, 0, v___x_202_);
if (v_isShared_190_ == 0)
{
lean_ctor_set_tag(v___x_189_, 1);
lean_ctor_set(v___x_189_, 1, v___x_203_);
lean_ctor_set(v___x_189_, 0, v___x_192_);
v___x_205_ = v___x_189_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
else
{
lean_object* v___x_207_; lean_object* v___y_209_; lean_object* v_pos_210_; lean_object* v_res_211_; lean_object* v___y_222_; lean_object* v_snd_223_; lean_object* v___y_224_; lean_object* v_err_225_; uint32_t v___x_229_; lean_object* v_pos_231_; lean_object* v_fst_232_; lean_object* v_snd_233_; lean_object* v_res_234_; lean_object* v_err_253_; uint8_t v_decide_257_; 
v___x_207_ = lean_nat_to_int(v_fst_186_);
v___x_229_ = 58;
v_decide_257_ = lean_nat_dec_eq(v_snd_187_, v___x_171_);
if (v_decide_257_ == 0)
{
uint32_t v_c_258_; uint8_t v___x_259_; 
v_c_258_ = lean_string_utf8_get_fast(v_fst_169_, v_snd_187_);
v___x_259_ = lean_uint32_dec_eq(v_c_258_, v___x_229_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; 
v___x_260_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__7));
v_err_253_ = v___x_260_;
goto v___jp_252_;
}
else
{
lean_object* v___x_261_; lean_object* v___f_262_; lean_object* v___x_263_; lean_object* v_it_x27_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_261_ = lean_box(v___x_259_);
v___f_262_ = lean_alloc_closure((void*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0___boxed), 2, 1);
lean_closure_set(v___f_262_, 0, v___x_261_);
v___x_263_ = lean_string_utf8_next_fast(v_fst_169_, v_snd_187_);
lean_inc(v_fst_169_);
v_it_x27_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_264_, 0, v_fst_169_);
lean_ctor_set(v_it_x27_264_, 1, v___x_263_);
v___x_265_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5);
v___x_266_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8);
v___x_267_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__10));
v___x_268_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v___x_265_, v___x_266_, v___x_267_, v___f_262_, v_it_x27_264_);
if (lean_ptr_tag(v___x_268_) == 0)
{
lean_object* v_pos_269_; lean_object* v_res_270_; lean_object* v_fst_271_; lean_object* v_snd_272_; 
lean_dec_ref(v___x_192_);
lean_dec(v_snd_187_);
lean_dec(v_fst_169_);
v_pos_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc(v_pos_269_);
v_res_270_ = lean_ctor_get(v___x_268_, 1);
lean_inc(v_res_270_);
lean_dec_ref_known(v___x_268_, 2);
v_fst_271_ = lean_ctor_get(v_pos_269_, 0);
lean_inc(v_fst_271_);
v_snd_272_ = lean_ctor_get(v_pos_269_, 1);
lean_inc(v_snd_272_);
v_pos_231_ = v_pos_269_;
v_fst_232_ = v_fst_271_;
v_snd_233_ = v_snd_272_;
v_res_234_ = v_res_270_;
goto v___jp_230_;
}
else
{
lean_object* v_err_273_; 
v_err_273_ = lean_ctor_get(v___x_268_, 1);
lean_inc(v_err_273_);
lean_dec_ref_known(v___x_268_, 2);
v_err_253_ = v_err_273_;
goto v___jp_252_;
}
}
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_box(0);
v_err_253_ = v___x_274_;
goto v___jp_252_;
}
v___jp_208_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_212_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3);
v___x_213_ = lean_int_mul(v___x_207_, v___x_212_);
lean_dec(v___x_207_);
v___x_214_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__4, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__4_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__4);
v___x_215_ = lean_int_mul(v___y_209_, v___x_214_);
lean_dec(v___y_209_);
v___x_216_ = lean_int_add(v___x_213_, v___x_215_);
lean_dec(v___x_215_);
lean_dec(v___x_213_);
v___x_217_ = lean_int_add(v___x_216_, v_res_211_);
lean_dec(v_res_211_);
lean_dec(v___x_216_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 1, v___x_217_);
lean_ctor_set(v___x_189_, 0, v_pos_210_);
v___x_219_ = v___x_189_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_pos_210_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v___x_217_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
v___jp_221_:
{
uint8_t v_decide_226_; 
v_decide_226_ = lean_nat_dec_eq(v_snd_223_, v_snd_223_);
lean_dec(v_snd_223_);
if (v_decide_226_ == 0)
{
lean_object* v___x_227_; 
lean_dec(v___y_224_);
lean_dec(v___x_207_);
lean_del_object(v___x_189_);
v___x_227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_227_, 0, v___y_222_);
lean_ctor_set(v___x_227_, 1, v_err_225_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; 
lean_dec(v_err_225_);
v___x_228_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5);
v___y_209_ = v___y_224_;
v_pos_210_ = v___y_222_;
v_res_211_ = v___x_228_;
goto v___jp_208_;
}
}
v___jp_230_:
{
lean_object* v___x_235_; uint8_t v_decide_236_; 
v___x_235_ = lean_string_utf8_byte_size(v_fst_232_);
v_decide_236_ = lean_nat_dec_eq(v_snd_233_, v___x_235_);
if (v_decide_236_ == 0)
{
uint32_t v_c_237_; uint8_t v___x_238_; 
v_c_237_ = lean_string_utf8_get_fast(v_fst_232_, v_snd_233_);
v___x_238_ = lean_uint32_dec_eq(v_c_237_, v___x_229_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; 
lean_dec(v_fst_232_);
v___x_239_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__7));
v___y_222_ = v_pos_231_;
v_snd_223_ = v_snd_233_;
v___y_224_ = v_res_234_;
v_err_225_ = v___x_239_;
goto v___jp_221_;
}
else
{
lean_object* v___x_240_; lean_object* v___f_241_; lean_object* v___x_242_; lean_object* v_it_x27_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_240_ = lean_box(v___x_238_);
v___f_241_ = lean_alloc_closure((void*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0___boxed), 2, 1);
lean_closure_set(v___f_241_, 0, v___x_240_);
v___x_242_ = lean_string_utf8_next_fast(v_fst_232_, v_snd_233_);
v_it_x27_243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_243_, 0, v_fst_232_);
lean_ctor_set(v_it_x27_243_, 1, v___x_242_);
v___x_244_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5);
v___x_245_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__8);
v___x_246_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__9));
v___x_247_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v___x_244_, v___x_245_, v___x_246_, v___f_241_, v_it_x27_243_);
if (lean_ptr_tag(v___x_247_) == 0)
{
lean_object* v_pos_248_; lean_object* v_res_249_; 
lean_dec(v_snd_233_);
lean_dec_ref(v_pos_231_);
v_pos_248_ = lean_ctor_get(v___x_247_, 0);
lean_inc(v_pos_248_);
v_res_249_ = lean_ctor_get(v___x_247_, 1);
lean_inc(v_res_249_);
lean_dec_ref_known(v___x_247_, 2);
v___y_209_ = v_res_234_;
v_pos_210_ = v_pos_248_;
v_res_211_ = v_res_249_;
goto v___jp_208_;
}
else
{
lean_object* v_err_250_; 
v_err_250_ = lean_ctor_get(v___x_247_, 1);
lean_inc(v_err_250_);
lean_dec_ref_known(v___x_247_, 2);
v___y_222_ = v_pos_231_;
v_snd_223_ = v_snd_233_;
v___y_224_ = v_res_234_;
v_err_225_ = v_err_250_;
goto v___jp_221_;
}
}
}
else
{
lean_object* v___x_251_; 
lean_dec(v_fst_232_);
v___x_251_ = lean_box(0);
v___y_222_ = v_pos_231_;
v_snd_223_ = v_snd_233_;
v___y_224_ = v_res_234_;
v_err_225_ = v___x_251_;
goto v___jp_221_;
}
}
v___jp_252_:
{
uint8_t v_decide_254_; 
v_decide_254_ = lean_nat_dec_eq(v_snd_187_, v_snd_187_);
if (v_decide_254_ == 0)
{
lean_object* v___x_255_; 
lean_dec(v___x_207_);
lean_del_object(v___x_189_);
lean_dec(v_snd_187_);
lean_dec(v_fst_169_);
v___x_255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_255_, 0, v___x_192_);
lean_ctor_set(v___x_255_, 1, v_err_253_);
return v___x_255_;
}
else
{
lean_object* v___x_256_; 
lean_dec(v_err_253_);
v___x_256_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5);
v_pos_231_ = v___x_192_;
v_fst_232_ = v_fst_169_;
v_snd_233_ = v_snd_187_;
v_res_234_ = v___x_256_;
goto v___jp_230_;
}
}
}
}
else
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_284_; 
lean_dec(v_snd_187_);
lean_dec(v_fst_169_);
v___x_275_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__0));
v___x_276_ = l_Nat_reprFast(v_fst_186_);
lean_dec(v_fst_186_);
v___x_277_ = lean_string_append(v___x_275_, v___x_276_);
lean_dec_ref(v___x_276_);
v___x_278_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__1));
v___x_279_ = lean_string_append(v___x_277_, v___x_278_);
v___x_280_ = l_Nat_reprFast(v_maxHour_164_);
v___x_281_ = lean_string_append(v___x_279_, v___x_280_);
lean_dec_ref(v___x_280_);
v___x_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
if (v_isShared_190_ == 0)
{
lean_ctor_set_tag(v___x_189_, 1);
lean_ctor_set(v___x_189_, 1, v___x_282_);
lean_ctor_set(v___x_189_, 0, v___x_192_);
v___x_284_ = v___x_189_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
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
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = lean_box(0);
v___x_292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_292_, 0, v_a_165_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
return v___x_292_;
}
v___jp_166_:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__1));
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v_a_165_);
lean_ctor_set(v___x_168_, 1, v___x_167_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___boxed(lean_object* v_maxHour_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS(v_maxHour_293_, v_a_294_);
lean_dec(v_maxHour_293_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS_spec__1(lean_object* v_a_296_){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_nat_to_int(v_a_296_);
v___x_298_ = l_Rat_ofInt(v___x_297_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseOffset(lean_object* v_a_299_){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign(v_a_299_);
if (lean_ptr_tag(v___x_300_) == 0)
{
lean_object* v_pos_301_; lean_object* v_res_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v_pos_301_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_pos_301_);
v_res_302_ = lean_ctor_get(v___x_300_, 1);
lean_inc(v_res_302_);
lean_dec_ref_known(v___x_300_, 2);
v___x_303_ = lean_unsigned_to_nat(24u);
v___x_304_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS(v___x_303_, v_pos_301_);
if (lean_ptr_tag(v___x_304_) == 0)
{
lean_object* v_pos_305_; lean_object* v_res_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_315_; 
v_pos_305_ = lean_ctor_get(v___x_304_, 0);
v_res_306_ = lean_ctor_get(v___x_304_, 1);
v_isSharedCheck_315_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_315_ == 0)
{
v___x_308_ = v___x_304_;
v_isShared_309_ = v_isSharedCheck_315_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_res_306_);
lean_inc(v_pos_305_);
lean_dec(v___x_304_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_315_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_310_ = lean_int_neg(v_res_302_);
lean_dec(v_res_302_);
v___x_311_ = lean_int_mul(v___x_310_, v_res_306_);
lean_dec(v_res_306_);
lean_dec(v___x_310_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 1, v___x_311_);
v___x_313_ = v___x_308_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_pos_305_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
else
{
lean_object* v_pos_316_; lean_object* v_err_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_324_; 
lean_dec(v_res_302_);
v_pos_316_ = lean_ctor_get(v___x_304_, 0);
v_err_317_ = lean_ctor_get(v___x_304_, 1);
v_isSharedCheck_324_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_324_ == 0)
{
v___x_319_ = v___x_304_;
v_isShared_320_ = v_isSharedCheck_324_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_err_317_);
lean_inc(v_pos_316_);
lean_dec(v___x_304_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_324_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_322_; 
if (v_isShared_320_ == 0)
{
v___x_322_ = v___x_319_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_pos_316_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_err_317_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
}
else
{
lean_object* v_pos_325_; lean_object* v_err_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_333_; 
v_pos_325_ = lean_ctor_get(v___x_300_, 0);
v_err_326_ = lean_ctor_get(v___x_300_, 1);
v_isSharedCheck_333_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_333_ == 0)
{
v___x_328_ = v___x_300_;
v_isShared_329_ = v_isSharedCheck_333_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_err_326_);
lean_inc(v_pos_325_);
lean_dec(v___x_300_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_333_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_331_; 
if (v_isShared_329_ == 0)
{
v___x_331_ = v___x_328_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_pos_325_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_err_326_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0(lean_object* v_acc_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_pos_340_; uint32_t v_res_341_; lean_object* v_fst_344_; lean_object* v_snd_345_; lean_object* v_pos_347_; lean_object* v_snd_348_; lean_object* v_err_349_; lean_object* v___x_353_; uint8_t v_decide_354_; 
v_fst_344_ = lean_ctor_get(v_a_338_, 0);
v_snd_345_ = lean_ctor_get(v_a_338_, 1);
lean_inc(v_snd_345_);
v___x_353_ = lean_string_utf8_byte_size(v_fst_344_);
v_decide_354_ = lean_nat_dec_eq(v_snd_345_, v___x_353_);
if (v_decide_354_ == 0)
{
uint32_t v_c_355_; lean_object* v___x_356_; lean_object* v_it_x27_357_; uint32_t v___x_374_; uint8_t v___x_375_; 
v_c_355_ = lean_string_utf8_get_fast(v_fst_344_, v_snd_345_);
v___x_356_ = lean_string_utf8_next_fast(v_fst_344_, v_snd_345_);
lean_inc(v_fst_344_);
v_it_x27_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_357_, 0, v_fst_344_);
lean_ctor_set(v_it_x27_357_, 1, v___x_356_);
v___x_374_ = 65;
v___x_375_ = lean_uint32_dec_le(v___x_374_, v_c_355_);
if (v___x_375_ == 0)
{
goto v___jp_369_;
}
else
{
uint32_t v___x_376_; uint8_t v___x_377_; 
v___x_376_ = 90;
v___x_377_ = lean_uint32_dec_le(v_c_355_, v___x_376_);
if (v___x_377_ == 0)
{
goto v___jp_369_;
}
else
{
lean_dec(v_snd_345_);
lean_dec_ref(v_a_338_);
v_pos_340_ = v_it_x27_357_;
v_res_341_ = v_c_355_;
goto v___jp_339_;
}
}
v___jp_358_:
{
uint32_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = 43;
v___x_360_ = lean_uint32_dec_eq(v_c_355_, v___x_359_);
if (v___x_360_ == 0)
{
uint32_t v___x_361_; uint8_t v___x_362_; 
v___x_361_ = 45;
v___x_362_ = lean_uint32_dec_eq(v_c_355_, v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
lean_dec_ref_known(v_it_x27_357_, 2);
v___x_363_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0___closed__1));
lean_inc(v_snd_345_);
v_pos_347_ = v_a_338_;
v_snd_348_ = v_snd_345_;
v_err_349_ = v___x_363_;
goto v___jp_346_;
}
else
{
lean_dec(v_snd_345_);
lean_dec_ref(v_a_338_);
v_pos_340_ = v_it_x27_357_;
v_res_341_ = v_c_355_;
goto v___jp_339_;
}
}
else
{
lean_dec(v_snd_345_);
lean_dec_ref(v_a_338_);
v_pos_340_ = v_it_x27_357_;
v_res_341_ = v_c_355_;
goto v___jp_339_;
}
}
v___jp_364_:
{
uint32_t v___x_365_; uint8_t v___x_366_; 
v___x_365_ = 48;
v___x_366_ = lean_uint32_dec_le(v___x_365_, v_c_355_);
if (v___x_366_ == 0)
{
goto v___jp_358_;
}
else
{
uint32_t v___x_367_; uint8_t v___x_368_; 
v___x_367_ = 57;
v___x_368_ = lean_uint32_dec_le(v_c_355_, v___x_367_);
if (v___x_368_ == 0)
{
goto v___jp_358_;
}
else
{
lean_dec(v_snd_345_);
lean_dec_ref(v_a_338_);
v_pos_340_ = v_it_x27_357_;
v_res_341_ = v_c_355_;
goto v___jp_339_;
}
}
}
v___jp_369_:
{
uint32_t v___x_370_; uint8_t v___x_371_; 
v___x_370_ = 97;
v___x_371_ = lean_uint32_dec_le(v___x_370_, v_c_355_);
if (v___x_371_ == 0)
{
goto v___jp_364_;
}
else
{
uint32_t v___x_372_; uint8_t v___x_373_; 
v___x_372_ = 122;
v___x_373_ = lean_uint32_dec_le(v_c_355_, v___x_372_);
if (v___x_373_ == 0)
{
goto v___jp_364_;
}
else
{
lean_dec(v_snd_345_);
lean_dec_ref(v_a_338_);
v_pos_340_ = v_it_x27_357_;
v_res_341_ = v_c_355_;
goto v___jp_339_;
}
}
}
}
else
{
lean_object* v___x_378_; 
v___x_378_ = lean_box(0);
lean_inc(v_snd_345_);
v_pos_347_ = v_a_338_;
v_snd_348_ = v_snd_345_;
v_err_349_ = v___x_378_;
goto v___jp_346_;
}
v___jp_339_:
{
lean_object* v___x_342_; 
v___x_342_ = lean_string_push(v_acc_337_, v_res_341_);
v_acc_337_ = v___x_342_;
v_a_338_ = v_pos_340_;
goto _start;
}
v___jp_346_:
{
uint8_t v_decide_350_; 
v_decide_350_ = lean_nat_dec_eq(v_snd_345_, v_snd_348_);
lean_dec(v_snd_348_);
lean_dec(v_snd_345_);
if (v_decide_350_ == 0)
{
lean_object* v___x_351_; 
lean_dec_ref(v_acc_337_);
lean_inc(v_err_349_);
v___x_351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_351_, 0, v_pos_347_);
lean_ctor_set(v___x_351_, 1, v_err_349_);
return v___x_351_;
}
else
{
lean_object* v___x_352_; 
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v_pos_347_);
lean_ctor_set(v___x_352_, 1, v_acc_337_);
return v___x_352_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName(lean_object* v_a_380_){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_381_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName___closed__0));
v___x_382_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName_spec__0(v___x_381_, v_a_380_);
return v___x_382_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0(lean_object* v_x_383_, lean_object* v_x_384_){
_start:
{
if (!lean_is_scalar(v_x_383_))
{
if (!lean_is_scalar(v_x_384_))
{
lean_object* v_val_388_; lean_object* v_val_389_; uint32_t v___x_390_; uint32_t v___x_391_; uint8_t v___x_392_; 
v_val_388_ = lean_ctor_get(v_x_383_, 0);
v_val_389_ = lean_ctor_get(v_x_384_, 0);
v___x_390_ = lean_unbox_uint32(v_val_388_);
v___x_391_ = lean_unbox_uint32(v_val_389_);
v___x_392_ = lean_uint32_dec_eq(v___x_390_, v___x_391_);
return v___x_392_;
}
else
{
uint8_t v___x_387_; 
v___x_387_ = 0;
return v___x_387_;
}
}
else
{
if (!lean_is_scalar(v_x_384_))
{
uint8_t v___x_386_; 
v___x_386_ = 0;
return v___x_386_;
}
else
{
uint8_t v___x_385_; 
v___x_385_ = 1;
return v___x_385_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0___boxed(lean_object* v_x_393_, lean_object* v_x_394_){
_start:
{
uint8_t v_res_395_; lean_object* v_r_396_; 
v_res_395_ = l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0(v_x_393_, v_x_394_);
lean_dec(v_x_394_);
lean_dec(v_x_393_);
v_r_396_ = lean_box(v_res_395_);
return v_r_396_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1(lean_object* v_acc_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_pos_403_; uint32_t v_res_404_; lean_object* v_fst_407_; lean_object* v_snd_408_; lean_object* v_pos_410_; lean_object* v_snd_411_; lean_object* v_err_412_; lean_object* v___x_418_; uint8_t v_decide_419_; 
v_fst_407_ = lean_ctor_get(v_a_401_, 0);
v_snd_408_ = lean_ctor_get(v_a_401_, 1);
lean_inc(v_snd_408_);
v___x_418_ = lean_string_utf8_byte_size(v_fst_407_);
v_decide_419_ = lean_nat_dec_eq(v_snd_408_, v___x_418_);
if (v_decide_419_ == 0)
{
uint32_t v_c_420_; lean_object* v___x_421_; lean_object* v_it_x27_422_; uint32_t v___x_428_; uint8_t v___x_429_; 
v_c_420_ = lean_string_utf8_get_fast(v_fst_407_, v_snd_408_);
v___x_421_ = lean_string_utf8_next_fast(v_fst_407_, v_snd_408_);
lean_inc(v_fst_407_);
v_it_x27_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_422_, 0, v_fst_407_);
lean_ctor_set(v_it_x27_422_, 1, v___x_421_);
v___x_428_ = 65;
v___x_429_ = lean_uint32_dec_le(v___x_428_, v_c_420_);
if (v___x_429_ == 0)
{
goto v___jp_423_;
}
else
{
uint32_t v___x_430_; uint8_t v___x_431_; 
v___x_430_ = 90;
v___x_431_ = lean_uint32_dec_le(v_c_420_, v___x_430_);
if (v___x_431_ == 0)
{
goto v___jp_423_;
}
else
{
lean_dec(v_snd_408_);
lean_dec_ref(v_a_401_);
v_pos_403_ = v_it_x27_422_;
v_res_404_ = v_c_420_;
goto v___jp_402_;
}
}
v___jp_423_:
{
uint32_t v___x_424_; uint8_t v___x_425_; 
v___x_424_ = 97;
v___x_425_ = lean_uint32_dec_le(v___x_424_, v_c_420_);
if (v___x_425_ == 0)
{
lean_dec_ref_known(v_it_x27_422_, 2);
goto v___jp_416_;
}
else
{
uint32_t v___x_426_; uint8_t v___x_427_; 
v___x_426_ = 122;
v___x_427_ = lean_uint32_dec_le(v_c_420_, v___x_426_);
if (v___x_427_ == 0)
{
lean_dec_ref_known(v_it_x27_422_, 2);
goto v___jp_416_;
}
else
{
lean_dec(v_snd_408_);
lean_dec_ref(v_a_401_);
v_pos_403_ = v_it_x27_422_;
v_res_404_ = v_c_420_;
goto v___jp_402_;
}
}
}
}
else
{
lean_object* v___x_432_; 
v___x_432_ = lean_box(0);
lean_inc(v_snd_408_);
v_pos_410_ = v_a_401_;
v_snd_411_ = v_snd_408_;
v_err_412_ = v___x_432_;
goto v___jp_409_;
}
v___jp_402_:
{
lean_object* v___x_405_; 
v___x_405_ = lean_string_push(v_acc_400_, v_res_404_);
v_acc_400_ = v___x_405_;
v_a_401_ = v_pos_403_;
goto _start;
}
v___jp_409_:
{
uint8_t v_decide_413_; 
v_decide_413_ = lean_nat_dec_eq(v_snd_408_, v_snd_411_);
lean_dec(v_snd_411_);
lean_dec(v_snd_408_);
if (v_decide_413_ == 0)
{
lean_object* v___x_414_; 
lean_dec_ref(v_acc_400_);
lean_inc(v_err_412_);
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v_pos_410_);
lean_ctor_set(v___x_414_, 1, v_err_412_);
return v___x_414_;
}
else
{
lean_object* v___x_415_; 
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v_pos_410_);
lean_ctor_set(v___x_415_, 1, v_acc_400_);
return v___x_415_;
}
}
v___jp_416_:
{
lean_object* v___x_417_; 
v___x_417_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1___closed__1));
lean_inc(v_snd_408_);
v_pos_410_ = v_a_401_;
v_snd_411_ = v_snd_408_;
v_err_412_ = v___x_417_;
goto v___jp_409_;
}
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_433_; lean_object* v___x_434_; 
v___x_433_ = 60;
v___x_434_ = lean_box_uint32(v___x_433_);
return v___x_434_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1;
v___x_436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName(lean_object* v_a_440_){
_start:
{
lean_object* v_pos_442_; lean_object* v_res_443_; lean_object* v_fst_499_; lean_object* v_snd_500_; lean_object* v___x_501_; uint8_t v_decide_502_; 
v_fst_499_ = lean_ctor_get(v_a_440_, 0);
v_snd_500_ = lean_ctor_get(v_a_440_, 1);
v___x_501_ = lean_string_utf8_byte_size(v_fst_499_);
v_decide_502_ = lean_nat_dec_eq(v_snd_500_, v___x_501_);
if (v_decide_502_ == 0)
{
uint32_t v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_503_ = lean_string_utf8_get_fast(v_fst_499_, v_snd_500_);
v___x_504_ = lean_box_uint32(v___x_503_);
v___x_505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
v_pos_442_ = v_a_440_;
v_res_443_ = v___x_505_;
goto v___jp_441_;
}
else
{
lean_object* v___x_506_; 
v___x_506_ = lean_box(0);
v_pos_442_ = v_a_440_;
v_res_443_ = v___x_506_;
goto v___jp_441_;
}
v___jp_441_:
{
lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_444_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0);
v___x_445_ = l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0(v_res_443_, v___x_444_);
lean_dec(v_res_443_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName___closed__0));
v___x_447_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__1(v___x_446_, v_pos_442_);
return v___x_447_;
}
else
{
lean_object* v_fst_448_; lean_object* v_snd_449_; lean_object* v___x_450_; uint8_t v_decide_451_; 
v_fst_448_ = lean_ctor_get(v_pos_442_, 0);
v_snd_449_ = lean_ctor_get(v_pos_442_, 1);
v___x_450_ = lean_string_utf8_byte_size(v_fst_448_);
v_decide_451_ = lean_nat_dec_eq(v_snd_449_, v___x_450_);
if (v_decide_451_ == 0)
{
lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_494_; 
lean_inc(v_snd_449_);
lean_inc(v_fst_448_);
v_isSharedCheck_494_ = !lean_is_exclusive(v_pos_442_);
if (v_isSharedCheck_494_ == 0)
{
lean_object* v_unused_495_; lean_object* v_unused_496_; 
v_unused_495_ = lean_ctor_get(v_pos_442_, 1);
lean_dec(v_unused_495_);
v_unused_496_ = lean_ctor_get(v_pos_442_, 0);
lean_dec(v_unused_496_);
v___x_453_ = v_pos_442_;
v_isShared_454_ = v_isSharedCheck_494_;
goto v_resetjp_452_;
}
else
{
lean_dec(v_pos_442_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_494_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_455_ = lean_string_utf8_next_fast(v_fst_448_, v_snd_449_);
lean_dec(v_snd_449_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v___x_455_);
v___x_457_ = v___x_453_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_fst_448_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v___x_455_);
v___x_457_ = v_reuseFailAlloc_493_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_458_; 
v___x_458_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_quotedName(v___x_457_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_object* v_pos_459_; lean_object* v_res_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_492_; 
v_pos_459_ = lean_ctor_get(v___x_458_, 0);
v_res_460_ = lean_ctor_get(v___x_458_, 1);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_492_ == 0)
{
v___x_462_ = v___x_458_;
v_isShared_463_ = v_isSharedCheck_492_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_res_460_);
lean_inc(v_pos_459_);
lean_dec(v___x_458_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_492_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v_fst_464_; lean_object* v_snd_465_; lean_object* v___x_466_; uint8_t v_decide_467_; 
v_fst_464_ = lean_ctor_get(v_pos_459_, 0);
v_snd_465_ = lean_ctor_get(v_pos_459_, 1);
v___x_466_ = lean_string_utf8_byte_size(v_fst_464_);
v_decide_467_ = lean_nat_dec_eq(v_snd_465_, v___x_466_);
if (v_decide_467_ == 0)
{
uint32_t v___x_468_; uint32_t v_c_469_; uint8_t v___x_470_; 
v___x_468_ = 62;
v_c_469_ = lean_string_utf8_get_fast(v_fst_464_, v_snd_465_);
v___x_470_ = lean_uint32_dec_eq(v_c_469_, v___x_468_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; lean_object* v___x_473_; 
lean_dec(v_res_460_);
v___x_471_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__2));
if (v_isShared_463_ == 0)
{
lean_ctor_set_tag(v___x_462_, 1);
lean_ctor_set(v___x_462_, 1, v___x_471_);
v___x_473_ = v___x_462_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_pos_459_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v___x_471_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
else
{
lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_485_; 
lean_inc(v_snd_465_);
lean_inc(v_fst_464_);
v_isSharedCheck_485_ = !lean_is_exclusive(v_pos_459_);
if (v_isSharedCheck_485_ == 0)
{
lean_object* v_unused_486_; lean_object* v_unused_487_; 
v_unused_486_ = lean_ctor_get(v_pos_459_, 1);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_pos_459_, 0);
lean_dec(v_unused_487_);
v___x_476_ = v_pos_459_;
v_isShared_477_ = v_isSharedCheck_485_;
goto v_resetjp_475_;
}
else
{
lean_dec(v_pos_459_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_485_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_478_; lean_object* v_it_x27_480_; 
v___x_478_ = lean_string_utf8_next_fast(v_fst_464_, v_snd_465_);
lean_dec(v_snd_465_);
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 1, v___x_478_);
v_it_x27_480_ = v___x_476_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_fst_464_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v___x_478_);
v_it_x27_480_ = v_reuseFailAlloc_484_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
lean_object* v___x_482_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 0, v_it_x27_480_);
v___x_482_ = v___x_462_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_it_x27_480_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_res_460_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
}
}
else
{
lean_object* v___x_488_; lean_object* v___x_490_; 
lean_dec(v_res_460_);
v___x_488_ = lean_box(0);
if (v_isShared_463_ == 0)
{
lean_ctor_set_tag(v___x_462_, 1);
lean_ctor_set(v___x_462_, 1, v___x_488_);
v___x_490_ = v___x_462_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_pos_459_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v___x_488_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
}
else
{
return v___x_458_;
}
}
}
}
else
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_box(0);
v___x_498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_498_, 0, v_pos_442_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
return v___x_498_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___lam__1(lean_object* v___x_507_, lean_object* v_x_508_){
_start:
{
uint8_t v___x_509_; 
v___x_509_ = lean_int_dec_le(v_x_508_, v___x_507_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___lam__1___boxed(lean_object* v___x_510_, lean_object* v_x_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___lam__1(v___x_510_, v_x_511_);
lean_dec(v_x_511_);
lean_dec(v___x_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__2(void){
_start:
{
lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_517_ = lean_unsigned_to_nat(12u);
v___x_518_ = lean_nat_to_int(v___x_517_);
return v___x_518_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_unsigned_to_nat(5u);
v___x_524_ = lean_nat_to_int(v___x_523_);
return v___x_524_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__7(void){
_start:
{
lean_object* v___x_525_; lean_object* v___f_526_; 
v___x_525_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6);
v___f_526_ = lean_alloc_closure((void*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___lam__1___boxed), 2, 1);
lean_closure_set(v___f_526_, 0, v___x_525_);
return v___f_526_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__11(void){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = lean_unsigned_to_nat(7u);
v___x_531_ = lean_nat_to_int(v___x_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec(lean_object* v_a_532_){
_start:
{
lean_object* v_fst_533_; lean_object* v_snd_534_; lean_object* v___x_535_; uint8_t v_decide_536_; 
v_fst_533_ = lean_ctor_get(v_a_532_, 0);
v_snd_534_ = lean_ctor_get(v_a_532_, 1);
v___x_535_ = lean_string_utf8_byte_size(v_fst_533_);
v_decide_536_ = lean_nat_dec_eq(v_snd_534_, v___x_535_);
if (v_decide_536_ == 0)
{
uint32_t v___x_537_; uint32_t v_c_538_; uint8_t v___x_539_; 
v___x_537_ = 77;
v_c_538_ = lean_string_utf8_get_fast(v_fst_533_, v_snd_534_);
v___x_539_ = lean_uint32_dec_eq(v_c_538_, v___x_537_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__1));
v___x_541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_541_, 0, v_a_532_);
lean_ctor_set(v___x_541_, 1, v___x_540_);
return v___x_541_;
}
else
{
lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_696_; 
lean_inc(v_snd_534_);
lean_inc(v_fst_533_);
v_isSharedCheck_696_ = !lean_is_exclusive(v_a_532_);
if (v_isSharedCheck_696_ == 0)
{
lean_object* v_unused_697_; lean_object* v_unused_698_; 
v_unused_697_ = lean_ctor_get(v_a_532_, 1);
lean_dec(v_unused_697_);
v_unused_698_ = lean_ctor_get(v_a_532_, 0);
lean_dec(v_unused_698_);
v___x_543_ = v_a_532_;
v_isShared_544_ = v_isSharedCheck_696_;
goto v_resetjp_542_;
}
else
{
lean_dec(v_a_532_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_696_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; lean_object* v___f_546_; lean_object* v___x_547_; lean_object* v_it_x27_549_; 
v___x_545_ = lean_box(v___x_539_);
v___f_546_ = lean_alloc_closure((void*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0___boxed), 2, 1);
lean_closure_set(v___f_546_, 0, v___x_545_);
v___x_547_ = lean_string_utf8_next_fast(v_fst_533_, v_snd_534_);
lean_dec(v_snd_534_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 1, v___x_547_);
v_it_x27_549_ = v___x_543_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_fst_533_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v___x_547_);
v_it_x27_549_ = v_reuseFailAlloc_695_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_550_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0);
v___x_551_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__2, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__2_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__2);
v___x_552_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__3));
v___x_553_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v___x_550_, v___x_551_, v___x_552_, v___f_546_, v_it_x27_549_);
if (lean_ptr_tag(v___x_553_) == 0)
{
lean_object* v_pos_554_; lean_object* v_res_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_685_; 
v_pos_554_ = lean_ctor_get(v___x_553_, 0);
v_res_555_ = lean_ctor_get(v___x_553_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_553_);
if (v_isSharedCheck_685_ == 0)
{
v___x_557_ = v___x_553_;
v_isShared_558_ = v_isSharedCheck_685_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_res_555_);
lean_inc(v_pos_554_);
lean_dec(v___x_553_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_685_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v_fst_559_; lean_object* v_snd_560_; lean_object* v___x_561_; uint8_t v_decide_562_; 
v_fst_559_ = lean_ctor_get(v_pos_554_, 0);
v_snd_560_ = lean_ctor_get(v_pos_554_, 1);
v___x_561_ = lean_string_utf8_byte_size(v_fst_559_);
v_decide_562_ = lean_nat_dec_eq(v_snd_560_, v___x_561_);
if (v_decide_562_ == 0)
{
uint32_t v___x_563_; uint32_t v_c_564_; uint8_t v___x_565_; 
v___x_563_ = 46;
v_c_564_ = lean_string_utf8_get_fast(v_fst_559_, v_snd_560_);
v___x_565_ = lean_uint32_dec_eq(v_c_564_, v___x_563_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_568_; 
lean_dec(v_res_555_);
v___x_566_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__5));
if (v_isShared_558_ == 0)
{
lean_ctor_set_tag(v___x_557_, 1);
lean_ctor_set(v___x_557_, 1, v___x_566_);
v___x_568_ = v___x_557_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_pos_554_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
else
{
lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_678_; 
lean_inc(v_snd_560_);
lean_inc(v_fst_559_);
v_isSharedCheck_678_ = !lean_is_exclusive(v_pos_554_);
if (v_isSharedCheck_678_ == 0)
{
lean_object* v_unused_679_; lean_object* v_unused_680_; 
v_unused_679_ = lean_ctor_get(v_pos_554_, 1);
lean_dec(v_unused_679_);
v_unused_680_ = lean_ctor_get(v_pos_554_, 0);
lean_dec(v_unused_680_);
v___x_571_ = v_pos_554_;
v_isShared_572_ = v_isSharedCheck_678_;
goto v_resetjp_570_;
}
else
{
lean_dec(v_pos_554_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_678_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v___x_573_; lean_object* v_it_x27_575_; 
v___x_573_ = lean_string_utf8_next_fast(v_fst_559_, v_snd_560_);
lean_dec(v_snd_560_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 1, v___x_573_);
v_it_x27_575_ = v___x_571_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_fst_559_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v___x_573_);
v_it_x27_575_ = v_reuseFailAlloc_677_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
lean_object* v___x_576_; lean_object* v___f_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_576_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__6);
v___f_577_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__7, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__7_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__7);
v___x_578_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__8));
v___x_579_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v___x_550_, v___x_576_, v___x_578_, v___f_577_, v_it_x27_575_);
if (lean_ptr_tag(v___x_579_) == 0)
{
lean_object* v_pos_580_; lean_object* v_res_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_667_; 
v_pos_580_ = lean_ctor_get(v___x_579_, 0);
v_res_581_ = lean_ctor_get(v___x_579_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_667_ == 0)
{
v___x_583_ = v___x_579_;
v_isShared_584_ = v_isSharedCheck_667_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_res_581_);
lean_inc(v_pos_580_);
lean_dec(v___x_579_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_667_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v_fst_585_; lean_object* v_snd_586_; lean_object* v___x_587_; uint8_t v_decide_588_; 
v_fst_585_ = lean_ctor_get(v_pos_580_, 0);
v_snd_586_ = lean_ctor_get(v_pos_580_, 1);
v___x_587_ = lean_string_utf8_byte_size(v_fst_585_);
v_decide_588_ = lean_nat_dec_eq(v_snd_586_, v___x_587_);
if (v_decide_588_ == 0)
{
uint32_t v_c_589_; uint8_t v___x_590_; 
v_c_589_ = lean_string_utf8_get_fast(v_fst_585_, v_snd_586_);
v___x_590_ = lean_uint32_dec_eq(v_c_589_, v___x_563_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_593_; 
lean_dec(v_res_581_);
lean_del_object(v___x_557_);
lean_dec(v_res_555_);
v___x_591_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__5));
if (v_isShared_584_ == 0)
{
lean_ctor_set_tag(v___x_583_, 1);
lean_ctor_set(v___x_583_, 1, v___x_591_);
v___x_593_ = v___x_583_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_pos_580_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v___x_591_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
else
{
lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_660_; 
lean_inc(v_snd_586_);
lean_inc(v_fst_585_);
v_isSharedCheck_660_ = !lean_is_exclusive(v_pos_580_);
if (v_isSharedCheck_660_ == 0)
{
lean_object* v_unused_661_; lean_object* v_unused_662_; 
v_unused_661_ = lean_ctor_get(v_pos_580_, 1);
lean_dec(v_unused_661_);
v_unused_662_ = lean_ctor_get(v_pos_580_, 0);
lean_dec(v_unused_662_);
v___x_596_ = v_pos_580_;
v_isShared_597_ = v_isSharedCheck_660_;
goto v_resetjp_595_;
}
else
{
lean_dec(v_pos_580_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_660_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v_it_x27_600_; 
v___x_598_ = lean_string_utf8_next_fast(v_fst_585_, v_snd_586_);
lean_dec(v_snd_586_);
lean_inc(v_fst_585_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v___x_598_);
v_it_x27_600_ = v___x_596_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_fst_585_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v___x_598_);
v_it_x27_600_ = v_reuseFailAlloc_659_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
uint8_t v_decide_606_; 
v_decide_606_ = lean_nat_dec_eq(v___x_598_, v___x_587_);
if (v_decide_606_ == 0)
{
uint32_t v_c_607_; uint32_t v___x_608_; uint8_t v___x_609_; 
v_c_607_ = lean_string_utf8_get_fast(v_fst_585_, v___x_598_);
v___x_608_ = 48;
v___x_609_ = lean_uint32_dec_le(v___x_608_, v_c_607_);
if (v___x_609_ == 0)
{
lean_dec(v_fst_585_);
lean_dec(v_res_581_);
lean_del_object(v___x_557_);
lean_dec(v_res_555_);
goto v___jp_601_;
}
else
{
uint32_t v___x_610_; uint8_t v___x_611_; 
v___x_610_ = 57;
v___x_611_ = lean_uint32_dec_le(v_c_607_, v___x_610_);
if (v___x_611_ == 0)
{
lean_dec(v_fst_585_);
lean_dec(v_res_581_);
lean_del_object(v___x_557_);
lean_dec(v_res_555_);
goto v___jp_601_;
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v_fst_617_; lean_object* v_snd_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_654_; 
lean_dec_ref(v_it_x27_600_);
lean_del_object(v___x_583_);
v___x_612_ = lean_string_utf8_next_fast(v_fst_585_, v___x_598_);
v___x_613_ = lean_uint32_to_nat(v_c_607_);
v___x_614_ = lean_unsigned_to_nat(48u);
v___x_615_ = lean_nat_sub(v___x_613_, v___x_614_);
lean_dec(v___x_613_);
v___x_616_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(v_fst_585_, v___x_612_, v___x_615_);
v_fst_617_ = lean_ctor_get(v___x_616_, 0);
v_snd_618_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_654_ == 0)
{
v___x_620_ = v___x_616_;
v_isShared_621_ = v_isSharedCheck_654_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_snd_618_);
lean_inc(v_fst_617_);
lean_dec(v___x_616_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_654_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_623_; 
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 0, v_fst_585_);
v___x_623_ = v___x_620_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_fst_585_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_snd_618_);
v___x_623_ = v_reuseFailAlloc_653_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_634_ = lean_unsigned_to_nat(6u);
v___x_635_ = lean_nat_dec_lt(v___x_634_, v_fst_617_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___y_638_; lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_636_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__11, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__11_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__11);
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = lean_nat_dec_eq(v_fst_617_, v___x_643_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; 
lean_inc(v_fst_617_);
v___x_645_ = lean_nat_to_int(v_fst_617_);
v___y_638_ = v___x_645_;
goto v___jp_637_;
}
else
{
v___y_638_ = v___x_636_;
goto v___jp_637_;
}
v___jp_637_:
{
uint8_t v___x_639_; 
v___x_639_ = lean_int_dec_le(v___x_550_, v___y_638_);
if (v___x_639_ == 0)
{
lean_dec(v___y_638_);
lean_dec(v_res_581_);
lean_dec(v_res_555_);
goto v___jp_624_;
}
else
{
uint8_t v___x_640_; 
v___x_640_ = lean_int_dec_le(v___y_638_, v___x_636_);
if (v___x_640_ == 0)
{
lean_dec(v___y_638_);
lean_dec(v_res_581_);
lean_dec(v_res_555_);
goto v___jp_624_;
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; 
lean_dec(v_fst_617_);
lean_del_object(v___x_557_);
v___x_641_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_641_, 0, v_res_555_);
lean_ctor_set(v___x_641_, 1, v_res_581_);
lean_ctor_set(v___x_641_, 2, v___y_638_);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v___x_623_);
lean_ctor_set(v___x_642_, 1, v___x_641_);
return v___x_642_;
}
}
}
}
else
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
lean_dec(v_res_581_);
lean_del_object(v___x_557_);
lean_dec(v_res_555_);
v___x_646_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__9));
v___x_647_ = l_Nat_reprFast(v_fst_617_);
lean_dec(v_fst_617_);
v___x_648_ = lean_string_append(v___x_646_, v___x_647_);
lean_dec_ref(v___x_647_);
v___x_649_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__10));
v___x_650_ = lean_string_append(v___x_648_, v___x_649_);
v___x_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
v___x_652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_623_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
return v___x_652_;
}
v___jp_624_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_625_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__9));
v___x_626_ = l_Nat_reprFast(v_fst_617_);
lean_dec(v_fst_617_);
v___x_627_ = lean_string_append(v___x_625_, v___x_626_);
lean_dec_ref(v___x_626_);
v___x_628_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec___closed__10));
v___x_629_ = lean_string_append(v___x_627_, v___x_628_);
v___x_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
if (v_isShared_558_ == 0)
{
lean_ctor_set_tag(v___x_557_, 1);
lean_ctor_set(v___x_557_, 1, v___x_630_);
lean_ctor_set(v___x_557_, 0, v___x_623_);
v___x_632_ = v___x_557_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_623_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_630_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_655_; lean_object* v___x_657_; 
lean_dec(v_fst_585_);
lean_del_object(v___x_583_);
lean_dec(v_res_581_);
lean_dec(v_res_555_);
v___x_655_ = lean_box(0);
if (v_isShared_558_ == 0)
{
lean_ctor_set_tag(v___x_557_, 1);
lean_ctor_set(v___x_557_, 1, v___x_655_);
lean_ctor_set(v___x_557_, 0, v_it_x27_600_);
v___x_657_ = v___x_557_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_it_x27_600_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v___x_655_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
v___jp_601_:
{
lean_object* v___x_602_; lean_object* v___x_604_; 
v___x_602_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat___closed__1));
if (v_isShared_584_ == 0)
{
lean_ctor_set_tag(v___x_583_, 1);
lean_ctor_set(v___x_583_, 1, v___x_602_);
lean_ctor_set(v___x_583_, 0, v_it_x27_600_);
v___x_604_ = v___x_583_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v_it_x27_600_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v___x_602_);
v___x_604_ = v_reuseFailAlloc_605_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
return v___x_604_;
}
}
}
}
}
}
else
{
lean_object* v___x_663_; lean_object* v___x_665_; 
lean_dec(v_res_581_);
lean_del_object(v___x_557_);
lean_dec(v_res_555_);
v___x_663_ = lean_box(0);
if (v_isShared_584_ == 0)
{
lean_ctor_set_tag(v___x_583_, 1);
lean_ctor_set(v___x_583_, 1, v___x_663_);
v___x_665_ = v___x_583_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_pos_580_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v___x_663_);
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
else
{
lean_object* v_pos_668_; lean_object* v_err_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_676_; 
lean_del_object(v___x_557_);
lean_dec(v_res_555_);
v_pos_668_ = lean_ctor_get(v___x_579_, 0);
v_err_669_ = lean_ctor_get(v___x_579_, 1);
v_isSharedCheck_676_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_676_ == 0)
{
v___x_671_ = v___x_579_;
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_err_669_);
lean_inc(v_pos_668_);
lean_dec(v___x_579_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_pos_668_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_err_669_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_681_; lean_object* v___x_683_; 
lean_dec(v_res_555_);
v___x_681_ = lean_box(0);
if (v_isShared_558_ == 0)
{
lean_ctor_set_tag(v___x_557_, 1);
lean_ctor_set(v___x_557_, 1, v___x_681_);
v___x_683_ = v___x_557_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_pos_554_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v___x_681_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
}
else
{
lean_object* v_pos_686_; lean_object* v_err_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_694_; 
v_pos_686_ = lean_ctor_get(v___x_553_, 0);
v_err_687_ = lean_ctor_get(v___x_553_, 1);
v_isSharedCheck_694_ = !lean_is_exclusive(v___x_553_);
if (v_isSharedCheck_694_ == 0)
{
v___x_689_ = v___x_553_;
v_isShared_690_ = v_isSharedCheck_694_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_err_687_);
lean_inc(v_pos_686_);
lean_dec(v___x_553_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_694_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_692_; 
if (v_isShared_690_ == 0)
{
v___x_692_ = v___x_689_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_pos_686_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_err_687_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = lean_box(0);
v___x_700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_700_, 0, v_a_532_);
lean_ctor_set(v___x_700_, 1, v___x_699_);
return v___x_700_;
}
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = lean_unsigned_to_nat(365u);
v___x_705_ = lean_nat_to_int(v___x_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec(lean_object* v_a_707_){
_start:
{
lean_object* v_fst_708_; lean_object* v_snd_709_; lean_object* v___x_710_; uint8_t v_decide_711_; 
v_fst_708_ = lean_ctor_get(v_a_707_, 0);
v_snd_709_ = lean_ctor_get(v_a_707_, 1);
v___x_710_ = lean_string_utf8_byte_size(v_fst_708_);
v_decide_711_ = lean_nat_dec_eq(v_snd_709_, v___x_710_);
if (v_decide_711_ == 0)
{
uint32_t v___x_712_; uint32_t v_c_713_; uint8_t v___x_714_; 
v___x_712_ = 74;
v_c_713_ = lean_string_utf8_get_fast(v_fst_708_, v_snd_709_);
v___x_714_ = lean_uint32_dec_eq(v_c_713_, v___x_712_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__1));
v___x_716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_716_, 0, v_a_707_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
return v___x_716_;
}
else
{
lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_749_; 
lean_inc(v_snd_709_);
lean_inc(v_fst_708_);
v_isSharedCheck_749_ = !lean_is_exclusive(v_a_707_);
if (v_isSharedCheck_749_ == 0)
{
lean_object* v_unused_750_; lean_object* v_unused_751_; 
v_unused_750_ = lean_ctor_get(v_a_707_, 1);
lean_dec(v_unused_750_);
v_unused_751_ = lean_ctor_get(v_a_707_, 0);
lean_dec(v_unused_751_);
v___x_718_ = v_a_707_;
v_isShared_719_ = v_isSharedCheck_749_;
goto v_resetjp_717_;
}
else
{
lean_dec(v_a_707_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_749_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_720_; lean_object* v___f_721_; lean_object* v___x_722_; lean_object* v_it_x27_724_; 
v___x_720_ = lean_box(v___x_714_);
v___f_721_ = lean_alloc_closure((void*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___lam__0___boxed), 2, 1);
lean_closure_set(v___f_721_, 0, v___x_720_);
v___x_722_ = lean_string_utf8_next_fast(v_fst_708_, v_snd_709_);
lean_dec(v_snd_709_);
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 1, v___x_722_);
v_it_x27_724_ = v___x_718_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_fst_708_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v___x_722_);
v_it_x27_724_ = v_reuseFailAlloc_748_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_725_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign___closed__0);
v___x_726_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2);
v___x_727_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__3));
v___x_728_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v___x_725_, v___x_726_, v___x_727_, v___f_721_, v_it_x27_724_);
if (lean_ptr_tag(v___x_728_) == 0)
{
lean_object* v_pos_729_; lean_object* v_res_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_738_; 
v_pos_729_ = lean_ctor_get(v___x_728_, 0);
v_res_730_ = lean_ctor_get(v___x_728_, 1);
v_isSharedCheck_738_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_738_ == 0)
{
v___x_732_ = v___x_728_;
v_isShared_733_ = v_isSharedCheck_738_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_res_730_);
lean_inc(v_pos_729_);
lean_dec(v___x_728_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_738_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v___x_734_; lean_object* v___x_736_; 
v___x_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_734_, 0, v_res_730_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 1, v___x_734_);
v___x_736_ = v___x_732_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_pos_729_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v___x_734_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
else
{
lean_object* v_pos_739_; lean_object* v_err_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_747_; 
v_pos_739_ = lean_ctor_get(v___x_728_, 0);
v_err_740_ = lean_ctor_get(v___x_728_, 1);
v_isSharedCheck_747_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_747_ == 0)
{
v___x_742_ = v___x_728_;
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_err_740_);
lean_inc(v_pos_739_);
lean_dec(v___x_728_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_745_; 
if (v_isShared_743_ == 0)
{
v___x_745_ = v___x_742_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_pos_739_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v_err_740_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = lean_box(0);
v___x_753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_753_, 0, v_a_707_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
return v___x_753_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___lam__0(lean_object* v_x_754_){
_start:
{
uint8_t v___x_755_; 
v___x_755_ = 1;
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___lam__0___boxed(lean_object* v_x_756_){
_start:
{
uint8_t v_res_757_; lean_object* v_r_758_; 
v_res_757_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___lam__0(v_x_756_);
lean_dec(v_x_756_);
v_r_758_ = lean_box(v_res_757_);
return v_r_758_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec(lean_object* v_a_761_){
_start:
{
lean_object* v___f_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v___f_762_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__0));
v___x_763_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__5);
v___x_764_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec___closed__2);
v___x_765_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec___closed__1));
v___x_766_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parseBoundedNat(v___x_763_, v___x_764_, v___x_765_, v___f_762_, v_a_761_);
if (lean_ptr_tag(v___x_766_) == 0)
{
lean_object* v_pos_767_; lean_object* v_res_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_776_; 
v_pos_767_ = lean_ctor_get(v___x_766_, 0);
v_res_768_ = lean_ctor_get(v___x_766_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_776_ == 0)
{
v___x_770_ = v___x_766_;
v_isShared_771_ = v_isSharedCheck_776_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_res_768_);
lean_inc(v_pos_767_);
lean_dec(v___x_766_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_776_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_772_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_772_, 0, v_res_768_);
if (v_isShared_771_ == 0)
{
lean_ctor_set(v___x_770_, 1, v___x_772_);
v___x_774_ = v___x_770_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_pos_767_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v___x_772_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
else
{
lean_object* v_pos_777_; lean_object* v_err_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_785_; 
v_pos_777_ = lean_ctor_get(v___x_766_, 0);
v_err_778_ = lean_ctor_get(v___x_766_, 1);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_785_ == 0)
{
v___x_780_ = v___x_766_;
v_isShared_781_ = v_isSharedCheck_785_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_err_778_);
lean_inc(v_pos_777_);
lean_dec(v___x_766_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_785_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_783_; 
if (v_isShared_781_ == 0)
{
v___x_783_ = v___x_780_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_pos_777_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_err_778_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseDstOffset(lean_object* v_stdOffset_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_fst_788_; lean_object* v_snd_789_; lean_object* v___x_790_; uint8_t v_decide_791_; 
v_fst_788_ = lean_ctor_get(v_a_787_, 0);
v_snd_789_ = lean_ctor_get(v_a_787_, 1);
v___x_790_ = lean_string_utf8_byte_size(v_fst_788_);
v_decide_791_ = lean_nat_dec_eq(v_snd_789_, v___x_790_);
if (v_decide_791_ == 0)
{
uint32_t v___x_792_; uint32_t v___x_803_; uint8_t v___x_804_; 
v___x_792_ = lean_string_utf8_get_fast(v_fst_788_, v_snd_789_);
v___x_803_ = 48;
v___x_804_ = lean_uint32_dec_le(v___x_803_, v___x_792_);
if (v___x_804_ == 0)
{
goto v___jp_793_;
}
else
{
uint32_t v___x_805_; uint8_t v___x_806_; 
v___x_805_ = 57;
v___x_806_ = lean_uint32_dec_le(v___x_792_, v___x_805_);
if (v___x_806_ == 0)
{
goto v___jp_793_;
}
else
{
lean_object* v___x_807_; 
v___x_807_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseOffset(v_a_787_);
return v___x_807_;
}
}
v___jp_793_:
{
uint32_t v___x_794_; uint8_t v___x_795_; 
v___x_794_ = 43;
v___x_795_ = lean_uint32_dec_eq(v___x_792_, v___x_794_);
if (v___x_795_ == 0)
{
uint32_t v___x_796_; uint8_t v___x_797_; 
v___x_796_ = 45;
v___x_797_ = lean_uint32_dec_eq(v___x_792_, v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_798_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3);
v___x_799_ = lean_int_add(v_stdOffset_786_, v___x_798_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v_a_787_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
return v___x_800_;
}
else
{
lean_object* v___x_801_; 
v___x_801_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseOffset(v_a_787_);
return v___x_801_;
}
}
else
{
lean_object* v___x_802_; 
v___x_802_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseOffset(v_a_787_);
return v___x_802_;
}
}
}
else
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_808_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3);
v___x_809_ = lean_int_add(v_stdOffset_786_, v___x_808_);
v___x_810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_810_, 0, v_a_787_);
lean_ctor_set(v___x_810_, 1, v___x_809_);
return v___x_810_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseDstOffset___boxed(lean_object* v_stdOffset_811_, lean_object* v_a_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseDstOffset(v_stdOffset_811_, v_a_812_);
lean_dec(v_stdOffset_811_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSpec(lean_object* v_a_814_){
_start:
{
lean_object* v___x_815_; 
lean_inc_ref(v_a_814_);
v___x_815_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseMwdSpec(v_a_814_);
if (lean_ptr_tag(v___x_815_) == 0)
{
lean_dec_ref(v_a_814_);
return v___x_815_;
}
else
{
lean_object* v_err_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_827_; 
v_err_816_ = lean_ctor_get(v___x_815_, 1);
v_isSharedCheck_827_ = !lean_is_exclusive(v___x_815_);
if (v_isSharedCheck_827_ == 0)
{
lean_object* v_unused_828_; 
v_unused_828_ = lean_ctor_get(v___x_815_, 0);
lean_dec(v_unused_828_);
v___x_818_ = v___x_815_;
v_isShared_819_ = v_isSharedCheck_827_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_err_816_);
lean_dec(v___x_815_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_827_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v_snd_820_; uint8_t v_decide_821_; 
v_snd_820_ = lean_ctor_get(v_a_814_, 1);
v_decide_821_ = lean_nat_dec_eq(v_snd_820_, v_snd_820_);
if (v_decide_821_ == 0)
{
lean_object* v___x_823_; 
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 0, v_a_814_);
v___x_823_ = v___x_818_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_a_814_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v_err_816_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
else
{
lean_object* v___x_825_; 
lean_del_object(v___x_818_);
lean_dec(v_err_816_);
lean_inc_ref(v_a_814_);
v___x_825_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulianSpec(v_a_814_);
if (lean_ptr_tag(v___x_825_) == 0)
{
lean_dec_ref(v_a_814_);
return v___x_825_;
}
else
{
lean_object* v___x_826_; 
lean_dec_ref_known(v___x_825_, 2);
v___x_826_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseJulian0Spec(v_a_814_);
return v___x_826_;
}
}
}
}
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__0(void){
_start:
{
lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_829_ = lean_unsigned_to_nat(2u);
v___x_830_ = lean_nat_to_int(v___x_829_);
return v___x_830_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__1(void){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_831_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS___closed__3);
v___x_832_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__0);
v___x_833_ = lean_int_mul(v___x_832_, v___x_831_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule(uint8_t v_extended_837_, lean_object* v_a_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSpec(v_a_838_);
if (lean_ptr_tag(v___x_839_) == 0)
{
lean_object* v_pos_840_; lean_object* v_res_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_883_; 
v_pos_840_ = lean_ctor_get(v___x_839_, 0);
v_res_841_ = lean_ctor_get(v___x_839_, 1);
v_isSharedCheck_883_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_883_ == 0)
{
v___x_843_ = v___x_839_;
v_isShared_844_ = v_isSharedCheck_883_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_res_841_);
lean_inc(v_pos_840_);
lean_dec(v___x_839_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_883_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v_pos_846_; lean_object* v_res_847_; lean_object* v_fst_852_; lean_object* v_snd_853_; lean_object* v_pos_855_; lean_object* v_snd_856_; lean_object* v_err_857_; lean_object* v___x_861_; uint8_t v_decide_862_; 
v_fst_852_ = lean_ctor_get(v_pos_840_, 0);
v_snd_853_ = lean_ctor_get(v_pos_840_, 1);
lean_inc(v_snd_853_);
v___x_861_ = lean_string_utf8_byte_size(v_fst_852_);
v_decide_862_ = lean_nat_dec_eq(v_snd_853_, v___x_861_);
if (v_decide_862_ == 0)
{
uint32_t v___x_863_; uint32_t v_c_864_; uint8_t v___x_865_; 
v___x_863_ = 47;
v_c_864_ = lean_string_utf8_get_fast(v_fst_852_, v_snd_853_);
v___x_865_ = lean_uint32_dec_eq(v_c_864_, v___x_863_);
if (v___x_865_ == 0)
{
lean_object* v___x_866_; 
v___x_866_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__3));
lean_inc(v_snd_853_);
v_pos_855_ = v_pos_840_;
v_snd_856_ = v_snd_853_;
v_err_857_ = v___x_866_;
goto v___jp_854_;
}
else
{
lean_object* v___x_867_; lean_object* v_it_x27_868_; lean_object* v___x_869_; 
v___x_867_ = lean_string_utf8_next_fast(v_fst_852_, v_snd_853_);
lean_inc(v_fst_852_);
v_it_x27_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_868_, 0, v_fst_852_);
lean_ctor_set(v_it_x27_868_, 1, v___x_867_);
v___x_869_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseSign(v_it_x27_868_);
if (lean_ptr_tag(v___x_869_) == 0)
{
lean_object* v_pos_870_; lean_object* v_res_871_; lean_object* v___y_873_; 
v_pos_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc(v_pos_870_);
v_res_871_ = lean_ctor_get(v___x_869_, 1);
lean_inc(v_res_871_);
lean_dec_ref_known(v___x_869_, 2);
if (v_extended_837_ == 0)
{
lean_object* v___x_879_; 
v___x_879_ = lean_unsigned_to_nat(24u);
v___y_873_ = v___x_879_;
goto v___jp_872_;
}
else
{
lean_object* v___x_880_; 
v___x_880_ = lean_unsigned_to_nat(167u);
v___y_873_ = v___x_880_;
goto v___jp_872_;
}
v___jp_872_:
{
lean_object* v___x_874_; 
v___x_874_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseHMS(v___y_873_, v_pos_870_);
if (lean_ptr_tag(v___x_874_) == 0)
{
lean_object* v_pos_875_; lean_object* v_res_876_; lean_object* v___x_877_; 
lean_dec(v_snd_853_);
lean_dec(v_pos_840_);
v_pos_875_ = lean_ctor_get(v___x_874_, 0);
lean_inc(v_pos_875_);
v_res_876_ = lean_ctor_get(v___x_874_, 1);
lean_inc(v_res_876_);
lean_dec_ref_known(v___x_874_, 2);
v___x_877_ = lean_int_mul(v_res_871_, v_res_876_);
lean_dec(v_res_876_);
lean_dec(v_res_871_);
v_pos_846_ = v_pos_875_;
v_res_847_ = v___x_877_;
goto v___jp_845_;
}
else
{
lean_object* v_err_878_; 
lean_dec(v_res_871_);
v_err_878_ = lean_ctor_get(v___x_874_, 1);
lean_inc(v_err_878_);
lean_dec_ref_known(v___x_874_, 2);
lean_inc(v_snd_853_);
v_pos_855_ = v_pos_840_;
v_snd_856_ = v_snd_853_;
v_err_857_ = v_err_878_;
goto v___jp_854_;
}
}
}
else
{
lean_object* v_err_881_; 
v_err_881_ = lean_ctor_get(v___x_869_, 1);
lean_inc(v_err_881_);
lean_dec_ref_known(v___x_869_, 2);
lean_inc(v_snd_853_);
v_pos_855_ = v_pos_840_;
v_snd_856_ = v_snd_853_;
v_err_857_ = v_err_881_;
goto v___jp_854_;
}
}
}
else
{
lean_object* v___x_882_; 
v___x_882_ = lean_box(0);
lean_inc(v_snd_853_);
v_pos_855_ = v_pos_840_;
v_snd_856_ = v_snd_853_;
v_err_857_ = v___x_882_;
goto v___jp_854_;
}
v___jp_845_:
{
lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v_res_841_);
lean_ctor_set(v___x_848_, 1, v_res_847_);
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 1, v___x_848_);
lean_ctor_set(v___x_843_, 0, v_pos_846_);
v___x_850_ = v___x_843_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_pos_846_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v___x_848_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
v___jp_854_:
{
uint8_t v_decide_858_; 
v_decide_858_ = lean_nat_dec_eq(v_snd_853_, v_snd_856_);
lean_dec(v_snd_856_);
lean_dec(v_snd_853_);
if (v_decide_858_ == 0)
{
lean_object* v___x_859_; 
lean_del_object(v___x_843_);
lean_dec(v_res_841_);
v___x_859_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_859_, 0, v_pos_855_);
lean_ctor_set(v___x_859_, 1, v_err_857_);
return v___x_859_;
}
else
{
lean_object* v___x_860_; 
lean_dec(v_err_857_);
v___x_860_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__1, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__1_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___closed__1);
v_pos_846_ = v_pos_855_;
v_res_847_ = v___x_860_;
goto v___jp_845_;
}
}
}
}
else
{
lean_object* v_pos_884_; lean_object* v_err_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_892_; 
v_pos_884_ = lean_ctor_get(v___x_839_, 0);
v_err_885_ = lean_ctor_get(v___x_839_, 1);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_892_ == 0)
{
v___x_887_ = v___x_839_;
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_err_885_);
lean_inc(v_pos_884_);
lean_dec(v___x_839_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_888_ == 0)
{
v___x_890_ = v___x_887_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_pos_884_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_err_885_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
return v___x_890_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule___boxed(lean_object* v_extended_893_, lean_object* v_a_894_){
_start:
{
uint8_t v_extended_boxed_895_; lean_object* v_res_896_; 
v_extended_boxed_895_ = lean_unbox(v_extended_893_);
v_res_896_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule(v_extended_boxed_895_, v_a_894_);
return v_res_896_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_897_; lean_object* v___x_898_; 
v___x_897_ = 44;
v___x_898_ = lean_box_uint32(v___x_897_);
return v___x_898_;
}
}
static lean_object* _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1;
v___x_900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP(uint8_t v_extended_907_, lean_object* v_a_908_){
_start:
{
lean_object* v___x_909_; 
v___x_909_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName(v_a_908_);
if (lean_ptr_tag(v___x_909_) == 0)
{
lean_object* v_pos_910_; lean_object* v_res_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_1089_; 
v_pos_910_ = lean_ctor_get(v___x_909_, 0);
v_res_911_ = lean_ctor_get(v___x_909_, 1);
v_isSharedCheck_1089_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_913_ = v___x_909_;
v_isShared_914_ = v_isSharedCheck_1089_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_res_911_);
lean_inc(v_pos_910_);
lean_dec(v___x_909_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_1089_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; lean_object* v___x_916_; uint8_t v___x_917_; 
v___x_915_ = lean_string_utf8_byte_size(v_res_911_);
v___x_916_ = lean_unsigned_to_nat(0u);
v___x_917_ = lean_nat_dec_eq(v___x_915_, v___x_916_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; 
lean_del_object(v___x_913_);
v___x_918_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseOffset(v_pos_910_);
if (lean_ptr_tag(v___x_918_) == 0)
{
lean_object* v_pos_919_; lean_object* v_res_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_1075_; 
v_pos_919_ = lean_ctor_get(v___x_918_, 0);
v_res_920_ = lean_ctor_get(v___x_918_, 1);
v_isSharedCheck_1075_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_922_ = v___x_918_;
v_isShared_923_ = v_isSharedCheck_1075_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_res_920_);
lean_inc(v_pos_919_);
lean_dec(v___x_918_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_1075_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v_fst_924_; lean_object* v_snd_925_; lean_object* v___x_926_; uint8_t v_decide_927_; 
v_fst_924_ = lean_ctor_get(v_pos_919_, 0);
v_snd_925_ = lean_ctor_get(v_pos_919_, 1);
v___x_926_ = lean_string_utf8_byte_size(v_fst_924_);
v_decide_927_ = lean_nat_dec_eq(v_snd_925_, v___x_926_);
if (v_decide_927_ == 0)
{
lean_object* v___x_928_; 
lean_del_object(v___x_922_);
v___x_928_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName(v_pos_919_);
if (lean_ptr_tag(v___x_928_) == 0)
{
lean_object* v_pos_929_; lean_object* v_res_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_1060_; 
v_pos_929_ = lean_ctor_get(v___x_928_, 0);
v_res_930_ = lean_ctor_get(v___x_928_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v___x_928_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_932_ = v___x_928_;
v_isShared_933_ = v_isSharedCheck_1060_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_res_930_);
lean_inc(v_pos_929_);
lean_dec(v___x_928_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_1060_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_934_; uint8_t v___x_935_; 
v___x_934_ = lean_string_utf8_byte_size(v_res_930_);
v___x_935_ = lean_nat_dec_eq(v___x_934_, v___x_916_);
if (v___x_935_ == 0)
{
lean_object* v___x_936_; 
lean_del_object(v___x_932_);
v___x_936_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseDstOffset(v_res_920_, v_pos_929_);
if (lean_ptr_tag(v___x_936_) == 0)
{
lean_object* v_pos_937_; lean_object* v_res_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_1045_; 
v_pos_937_ = lean_ctor_get(v___x_936_, 0);
v_res_938_ = lean_ctor_get(v___x_936_, 1);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_936_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_940_ = v___x_936_;
v_isShared_941_ = v_isSharedCheck_1045_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_res_938_);
lean_inc(v_pos_937_);
lean_dec(v___x_936_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_1045_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v_pos_943_; lean_object* v_res_944_; lean_object* v_fst_1037_; lean_object* v_snd_1038_; lean_object* v___x_1039_; uint8_t v_decide_1040_; 
v_fst_1037_ = lean_ctor_get(v_pos_937_, 0);
v_snd_1038_ = lean_ctor_get(v_pos_937_, 1);
v___x_1039_ = lean_string_utf8_byte_size(v_fst_1037_);
v_decide_1040_ = lean_nat_dec_eq(v_snd_1038_, v___x_1039_);
if (v_decide_1040_ == 0)
{
uint32_t v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1041_ = lean_string_utf8_get_fast(v_fst_1037_, v_snd_1038_);
v___x_1042_ = lean_box_uint32(v___x_1041_);
v___x_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1042_);
v_pos_943_ = v_pos_937_;
v_res_944_ = v___x_1043_;
goto v___jp_942_;
}
else
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_box(0);
v_pos_943_ = v_pos_937_;
v_res_944_ = v___x_1044_;
goto v___jp_942_;
}
v___jp_942_:
{
uint32_t v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v___x_945_ = 44;
v___x_946_ = lean_obj_once(&l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0, &l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0_once, _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0);
v___x_947_ = l_instBEqOption_beq___at___00__private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName_spec__0(v_res_944_, v___x_946_);
lean_dec(v_res_944_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_953_; 
v___x_948_ = lean_box(0);
v___x_949_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_949_, 0, v_res_930_);
lean_ctor_set(v___x_949_, 1, v_res_938_);
lean_ctor_set(v___x_949_, 2, v___x_948_);
lean_ctor_set(v___x_949_, 3, v___x_948_);
v___x_950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
v___x_951_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_951_, 0, v_res_911_);
lean_ctor_set(v___x_951_, 1, v_res_920_);
lean_ctor_set(v___x_951_, 2, v___x_950_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 1, v___x_951_);
lean_ctor_set(v___x_940_, 0, v_pos_943_);
v___x_953_ = v___x_940_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_pos_943_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v___x_951_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
else
{
lean_object* v_fst_955_; lean_object* v_snd_956_; lean_object* v___x_957_; uint8_t v_decide_958_; 
v_fst_955_ = lean_ctor_get(v_pos_943_, 0);
v_snd_956_ = lean_ctor_get(v_pos_943_, 1);
v___x_957_ = lean_string_utf8_byte_size(v_fst_955_);
v_decide_958_ = lean_nat_dec_eq(v_snd_956_, v___x_957_);
if (v_decide_958_ == 0)
{
lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_1030_; 
lean_inc(v_snd_956_);
lean_inc(v_fst_955_);
lean_del_object(v___x_940_);
v_isSharedCheck_1030_ = !lean_is_exclusive(v_pos_943_);
if (v_isSharedCheck_1030_ == 0)
{
lean_object* v_unused_1031_; lean_object* v_unused_1032_; 
v_unused_1031_ = lean_ctor_get(v_pos_943_, 1);
lean_dec(v_unused_1031_);
v_unused_1032_ = lean_ctor_get(v_pos_943_, 0);
lean_dec(v_unused_1032_);
v___x_960_ = v_pos_943_;
v_isShared_961_ = v_isSharedCheck_1030_;
goto v_resetjp_959_;
}
else
{
lean_dec(v_pos_943_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_1030_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_962_; lean_object* v___x_964_; 
v___x_962_ = lean_string_utf8_next_fast(v_fst_955_, v_snd_956_);
lean_dec(v_snd_956_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 1, v___x_962_);
v___x_964_ = v___x_960_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v_fst_955_);
lean_ctor_set(v_reuseFailAlloc_1029_, 1, v___x_962_);
v___x_964_ = v_reuseFailAlloc_1029_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_965_; 
v___x_965_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule(v_extended_907_, v___x_964_);
if (lean_ptr_tag(v___x_965_) == 0)
{
lean_object* v_pos_966_; lean_object* v_res_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_1019_; 
v_pos_966_ = lean_ctor_get(v___x_965_, 0);
v_res_967_ = lean_ctor_get(v___x_965_, 1);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_969_ = v___x_965_;
v_isShared_970_ = v_isSharedCheck_1019_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_res_967_);
lean_inc(v_pos_966_);
lean_dec(v___x_965_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_1019_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v_fst_971_; lean_object* v_snd_972_; lean_object* v___x_973_; uint8_t v_decide_974_; 
v_fst_971_ = lean_ctor_get(v_pos_966_, 0);
v_snd_972_ = lean_ctor_get(v_pos_966_, 1);
v___x_973_ = lean_string_utf8_byte_size(v_fst_971_);
v_decide_974_ = lean_nat_dec_eq(v_snd_972_, v___x_973_);
if (v_decide_974_ == 0)
{
uint32_t v_c_975_; uint8_t v___x_976_; 
v_c_975_ = lean_string_utf8_get_fast(v_fst_971_, v_snd_972_);
v___x_976_ = lean_uint32_dec_eq(v_c_975_, v___x_945_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; lean_object* v___x_979_; 
lean_dec(v_res_967_);
lean_dec(v_res_938_);
lean_dec(v_res_930_);
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v___x_977_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__2));
if (v_isShared_970_ == 0)
{
lean_ctor_set_tag(v___x_969_, 1);
lean_ctor_set(v___x_969_, 1, v___x_977_);
v___x_979_ = v___x_969_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_pos_966_);
lean_ctor_set(v_reuseFailAlloc_980_, 1, v___x_977_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
return v___x_979_;
}
}
else
{
lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_1012_; 
lean_inc(v_snd_972_);
lean_inc(v_fst_971_);
lean_del_object(v___x_969_);
v_isSharedCheck_1012_ = !lean_is_exclusive(v_pos_966_);
if (v_isSharedCheck_1012_ == 0)
{
lean_object* v_unused_1013_; lean_object* v_unused_1014_; 
v_unused_1013_ = lean_ctor_get(v_pos_966_, 1);
lean_dec(v_unused_1013_);
v_unused_1014_ = lean_ctor_get(v_pos_966_, 0);
lean_dec(v_unused_1014_);
v___x_982_ = v_pos_966_;
v_isShared_983_ = v_isSharedCheck_1012_;
goto v_resetjp_981_;
}
else
{
lean_dec(v_pos_966_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_1012_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_984_; lean_object* v_it_x27_986_; 
v___x_984_ = lean_string_utf8_next_fast(v_fst_971_, v_snd_972_);
lean_dec(v_snd_972_);
if (v_isShared_983_ == 0)
{
lean_ctor_set(v___x_982_, 1, v___x_984_);
v_it_x27_986_ = v___x_982_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_fst_971_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v___x_984_);
v_it_x27_986_ = v_reuseFailAlloc_1011_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_987_; 
v___x_987_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseRule(v_extended_907_, v_it_x27_986_);
if (lean_ptr_tag(v___x_987_) == 0)
{
lean_object* v_pos_988_; lean_object* v_res_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1001_; 
v_pos_988_ = lean_ctor_get(v___x_987_, 0);
v_res_989_ = lean_ctor_get(v___x_987_, 1);
v_isSharedCheck_1001_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_1001_ == 0)
{
v___x_991_ = v___x_987_;
v_isShared_992_ = v_isSharedCheck_1001_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_res_989_);
lean_inc(v_pos_988_);
lean_dec(v___x_987_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1001_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_999_; 
v___x_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_993_, 0, v_res_967_);
v___x_994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_994_, 0, v_res_989_);
v___x_995_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_995_, 0, v_res_930_);
lean_ctor_set(v___x_995_, 1, v_res_938_);
lean_ctor_set(v___x_995_, 2, v___x_993_);
lean_ctor_set(v___x_995_, 3, v___x_994_);
v___x_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
v___x_997_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_997_, 0, v_res_911_);
lean_ctor_set(v___x_997_, 1, v_res_920_);
lean_ctor_set(v___x_997_, 2, v___x_996_);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 1, v___x_997_);
v___x_999_ = v___x_991_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_pos_988_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v___x_997_);
v___x_999_ = v_reuseFailAlloc_1000_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
return v___x_999_;
}
}
}
else
{
lean_object* v_pos_1002_; lean_object* v_err_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1010_; 
lean_dec(v_res_967_);
lean_dec(v_res_938_);
lean_dec(v_res_930_);
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v_pos_1002_ = lean_ctor_get(v___x_987_, 0);
v_err_1003_ = lean_ctor_get(v___x_987_, 1);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1005_ = v___x_987_;
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_err_1003_);
lean_inc(v_pos_1002_);
lean_dec(v___x_987_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1008_; 
if (v_isShared_1006_ == 0)
{
v___x_1008_ = v___x_1005_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_pos_1002_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_err_1003_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1017_; 
lean_dec(v_res_967_);
lean_dec(v_res_938_);
lean_dec(v_res_930_);
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v___x_1015_ = lean_box(0);
if (v_isShared_970_ == 0)
{
lean_ctor_set_tag(v___x_969_, 1);
lean_ctor_set(v___x_969_, 1, v___x_1015_);
v___x_1017_ = v___x_969_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_pos_966_);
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
lean_dec(v_res_938_);
lean_dec(v_res_930_);
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v_pos_1020_ = lean_ctor_get(v___x_965_, 0);
v_err_1021_ = lean_ctor_get(v___x_965_, 1);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1023_ = v___x_965_;
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_err_1021_);
lean_inc(v_pos_1020_);
lean_dec(v___x_965_);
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
lean_object* v___x_1033_; lean_object* v___x_1035_; 
lean_dec(v_res_938_);
lean_dec(v_res_930_);
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v___x_1033_ = lean_box(0);
if (v_isShared_941_ == 0)
{
lean_ctor_set_tag(v___x_940_, 1);
lean_ctor_set(v___x_940_, 1, v___x_1033_);
lean_ctor_set(v___x_940_, 0, v_pos_943_);
v___x_1035_ = v___x_940_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_pos_943_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v___x_1033_);
v___x_1035_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
return v___x_1035_;
}
}
}
}
}
}
else
{
lean_object* v_pos_1046_; lean_object* v_err_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1054_; 
lean_dec(v_res_930_);
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v_pos_1046_ = lean_ctor_get(v___x_936_, 0);
v_err_1047_ = lean_ctor_get(v___x_936_, 1);
v_isSharedCheck_1054_ = !lean_is_exclusive(v___x_936_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1049_ = v___x_936_;
v_isShared_1050_ = v_isSharedCheck_1054_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_err_1047_);
lean_inc(v_pos_1046_);
lean_dec(v___x_936_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1054_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v___x_1052_; 
if (v_isShared_1050_ == 0)
{
v___x_1052_ = v___x_1049_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v_pos_1046_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_err_1047_);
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
else
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
lean_dec(v_res_930_);
v___x_1055_ = lean_box(0);
v___x_1056_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1056_, 0, v_res_911_);
lean_ctor_set(v___x_1056_, 1, v_res_920_);
lean_ctor_set(v___x_1056_, 2, v___x_1055_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v___x_1056_);
v___x_1058_ = v___x_932_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v_pos_929_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
else
{
lean_object* v_pos_1061_; lean_object* v_err_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1069_; 
lean_dec(v_res_920_);
lean_dec(v_res_911_);
v_pos_1061_ = lean_ctor_get(v___x_928_, 0);
v_err_1062_ = lean_ctor_get(v___x_928_, 1);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_928_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1064_ = v___x_928_;
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_err_1062_);
lean_inc(v_pos_1061_);
lean_dec(v___x_928_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1065_ == 0)
{
v___x_1067_ = v___x_1064_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_pos_1061_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_err_1062_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
else
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1073_; 
v___x_1070_ = lean_box(0);
v___x_1071_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1071_, 0, v_res_911_);
lean_ctor_set(v___x_1071_, 1, v_res_920_);
lean_ctor_set(v___x_1071_, 2, v___x_1070_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 1, v___x_1071_);
v___x_1073_ = v___x_922_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_pos_919_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v___x_1071_);
v___x_1073_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
return v___x_1073_;
}
}
}
}
else
{
lean_object* v_pos_1076_; lean_object* v_err_1077_; lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1084_; 
lean_dec(v_res_911_);
v_pos_1076_ = lean_ctor_get(v___x_918_, 0);
v_err_1077_ = lean_ctor_get(v___x_918_, 1);
v_isSharedCheck_1084_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1079_ = v___x_918_;
v_isShared_1080_ = v_isSharedCheck_1084_;
goto v_resetjp_1078_;
}
else
{
lean_inc(v_err_1077_);
lean_inc(v_pos_1076_);
lean_dec(v___x_918_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1084_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
lean_object* v___x_1082_; 
if (v_isShared_1080_ == 0)
{
v___x_1082_ = v___x_1079_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v_pos_1076_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v_err_1077_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
}
else
{
lean_object* v___x_1085_; lean_object* v___x_1087_; 
lean_dec(v_res_911_);
v___x_1085_ = ((lean_object*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__4));
if (v_isShared_914_ == 0)
{
lean_ctor_set_tag(v___x_913_, 1);
lean_ctor_set(v___x_913_, 1, v___x_1085_);
v___x_1087_ = v___x_913_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_pos_910_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
return v___x_1087_;
}
}
}
}
else
{
lean_object* v_pos_1090_; lean_object* v_err_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1098_; 
v_pos_1090_ = lean_ctor_get(v___x_909_, 0);
v_err_1091_ = lean_ctor_get(v___x_909_, 1);
v_isSharedCheck_1098_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1093_ = v___x_909_;
v_isShared_1094_ = v_isSharedCheck_1098_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_err_1091_);
lean_inc(v_pos_1090_);
lean_dec(v___x_909_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1098_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1096_; 
if (v_isShared_1094_ == 0)
{
v___x_1096_ = v___x_1093_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_pos_1090_);
lean_ctor_set(v_reuseFailAlloc_1097_, 1, v_err_1091_);
v___x_1096_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
return v___x_1096_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___boxed(lean_object* v_extended_1099_, lean_object* v_a_1100_){
_start:
{
uint8_t v_extended_boxed_1101_; lean_object* v_res_1102_; 
v_extended_boxed_1101_ = lean_unbox(v_extended_1099_);
v_res_1102_ = l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP(v_extended_boxed_1101_, v_a_1100_);
return v_res_1102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_parsePosixTz(lean_object* v_s_1103_, uint8_t v_extended_1104_){
_start:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1105_ = lean_box(v_extended_1104_);
v___x_1106_ = lean_alloc_closure((void*)(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___boxed), 2, 1);
lean_closure_set(v___x_1106_, 0, v___x_1105_);
return l_Std_Internal_Parsec_String_Parser_run___redArg(v___x_1106_, v_s_1103_);
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_parsePosixTz___boxed(lean_object* v_s_1109_, lean_object* v_extended_1110_){
_start:
{
uint8_t v_extended_boxed_1111_; lean_object* v_res_1112_; 
v_extended_boxed_1111_ = lean_unbox(v_extended_1110_);
{
struct lean_results_1 _res = l_Std_Time_TimeZone_parsePosixTz(v_s_1109_, v_extended_boxed_1111_);
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
return v_res_1112_;
}
}
lean_object* runtime_initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_ZoneRules(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Zoned_Database_PosixTz(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_ZoneRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1 = _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1);
l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1 = _init_l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Zoned_Database_PosixTz(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_ZoneRules(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Zoned_Database_PosixTz(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_ZoneRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_PosixTz(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Zoned_Database_PosixTz(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Zoned_Database_PosixTz(builtin);
}
#ifdef __cplusplus
}
#endif
