// Lean compiler output
// Module: LeanExport.Scan.Writer
// Imports: public import LeanExport.Scan.Records public import Init.Data.ByteArray.Basic import Init.Omega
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
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_uint8_of_nat(lean_object*);
uint8_t lean_uint8_add(uint8_t, uint8_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_div(uint64_t, uint64_t);
uint64_t lean_uint64_mod(uint64_t, uint64_t);
uint8_t lean_uint64_to_uint8(uint64_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
uint8_t lean_uint8_mod(uint8_t, uint8_t);
uint8_t lean_uint8_shift_right(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigits64(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigits64___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigitsNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigitsNat___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_LeanExport_Scan_pushNat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushNat___closed__0;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNat___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_LeanExport_Scan_pushBool___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushBool___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBool___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushBool___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBool___closed__2;
static const lean_string_object l_LeanExport_Scan_pushBool___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_LeanExport_Scan_pushBool___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushBool___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushBool___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBool___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushBool___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBool___closed__5;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBool(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBool___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_LeanExport_Scan_hexDigit(uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_hexDigit___boxed(lean_object*);
static const lean_string_object l_LeanExport_Scan_pushEscaped___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\\u00"};
static const lean_object* l_LeanExport_Scan_pushEscaped___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushEscaped___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushEscaped___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushEscaped___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushEscaped___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushEscaped___closed__2;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushEscaped(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushEscaped___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushStr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushStr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatListRest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatListRest___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushNatList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_LeanExport_Scan_pushNatList___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushNatList___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushNatList___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushNatList___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushNatList___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushNatList___closed__2;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatList___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_BinderInfoRec_spelling___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___closed__0 = (const lean_object*)&l_LeanExport_Scan_BinderInfoRec_spelling___closed__0_value;
static const lean_string_object l_LeanExport_Scan_BinderInfoRec_spelling___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "implicit"};
static const lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___closed__1 = (const lean_object*)&l_LeanExport_Scan_BinderInfoRec_spelling___closed__1_value;
static const lean_string_object l_LeanExport_Scan_BinderInfoRec_spelling___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "strictImplicit"};
static const lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___closed__2 = (const lean_object*)&l_LeanExport_Scan_BinderInfoRec_spelling___closed__2_value;
static const lean_string_object l_LeanExport_Scan_BinderInfoRec_spelling___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instImplicit"};
static const lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___closed__3 = (const lean_object*)&l_LeanExport_Scan_BinderInfoRec_spelling___closed__3_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_spelling(uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___boxed(lean_object*);
static const lean_string_object l_LeanExport_Scan_pushHints___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\"abbrev\""};
static const lean_object* l_LeanExport_Scan_pushHints___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushHints___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushHints___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushHints___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushHints___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushHints___closed__2;
static const lean_string_object l_LeanExport_Scan_pushHints___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\"opaque\""};
static const lean_object* l_LeanExport_Scan_pushHints___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushHints___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushHints___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushHints___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushHints___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushHints___closed__5;
static const lean_string_object l_LeanExport_Scan_pushHints___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "{\"regular\":"};
static const lean_object* l_LeanExport_Scan_pushHints___closed__6 = (const lean_object*)&l_LeanExport_Scan_pushHints___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_pushHints___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushHints___closed__7;
static lean_once_cell_t l_LeanExport_Scan_pushHints___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushHints___closed__8;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHints(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHints___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushRule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "{\"ctor\":"};
static const lean_object* l_LeanExport_Scan_pushRule___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushRule___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushRule___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushRule___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushRule___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushRule___closed__2;
static const lean_string_object l_LeanExport_Scan_pushRule___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ",\"nfields\":"};
static const lean_object* l_LeanExport_Scan_pushRule___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushRule___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushRule___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushRule___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushRule___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushRule___closed__5;
static const lean_string_object l_LeanExport_Scan_pushRule___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ",\"rhs\":"};
static const lean_object* l_LeanExport_Scan_pushRule___closed__6 = (const lean_object*)&l_LeanExport_Scan_pushRule___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_pushRule___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushRule___closed__7;
static lean_once_cell_t l_LeanExport_Scan_pushRule___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushRule___closed__8;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRule___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRulesRest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRulesRest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRules(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRules___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushLevelParamsName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\"levelParams\":"};
static const lean_object* l_LeanExport_Scan_pushLevelParamsName___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushLevelParamsName___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushLevelParamsName___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushLevelParamsName___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushLevelParamsName___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushLevelParamsName___closed__2;
static const lean_string_object l_LeanExport_Scan_pushLevelParamsName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"name\":"};
static const lean_object* l_LeanExport_Scan_pushLevelParamsName___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushLevelParamsName___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushLevelParamsName___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushLevelParamsName___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushLevelParamsName___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushLevelParamsName___closed__5;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLevelParamsName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLevelParamsName___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ",\"numIndices\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__2;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ",\"numNested\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__5;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ",\"numParams\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__6 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__7;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__8;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"type\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__9 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__10;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__11;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ",\"isUnsafe\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__12 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__12_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__13;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__14;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"isRec\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__15 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__15_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__16;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__17;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ",\"isK\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__18 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__18_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__19;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__20;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = ",\"isImpredicative\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__21 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__21_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__22;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__23;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = ",\"hasProjections\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__24 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__24_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__25;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__26;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = ",\"hasLargeElim\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__27 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__27_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__28;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__29;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "{\"all\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__30 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__30_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__31;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__32;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"ctors\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__33 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__33_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__34;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__35;
static const lean_string_object l_LeanExport_Scan_pushIndType___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"hasEta\":"};
static const lean_object* l_LeanExport_Scan_pushIndType___closed__36 = (const lean_object*)&l_LeanExport_Scan_pushIndType___closed__36_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__37;
static lean_once_cell_t l_LeanExport_Scan_pushIndType___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndType___closed__38;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndType(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndType___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushIndCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ",\"numFields\":"};
static const lean_object* l_LeanExport_Scan_pushIndCtor___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushIndCtor___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndCtor___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndCtor___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushIndCtor___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndCtor___closed__2;
static const lean_string_object l_LeanExport_Scan_pushIndCtor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "{\"cidx\":"};
static const lean_object* l_LeanExport_Scan_pushIndCtor___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushIndCtor___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndCtor___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndCtor___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushIndCtor___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndCtor___closed__5;
static const lean_string_object l_LeanExport_Scan_pushIndCtor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"induct\":"};
static const lean_object* l_LeanExport_Scan_pushIndCtor___closed__6 = (const lean_object*)&l_LeanExport_Scan_pushIndCtor___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndCtor___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndCtor___closed__7;
static lean_once_cell_t l_LeanExport_Scan_pushIndCtor___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndCtor___closed__8;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndCtor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndCtor___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushIndRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ",\"numMinors\":"};
static const lean_object* l_LeanExport_Scan_pushIndRec___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushIndRec___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__2;
static const lean_string_object l_LeanExport_Scan_pushIndRec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ",\"numMotives\":"};
static const lean_object* l_LeanExport_Scan_pushIndRec___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushIndRec___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__5;
static const lean_string_object l_LeanExport_Scan_pushIndRec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"rules\":"};
static const lean_object* l_LeanExport_Scan_pushIndRec___closed__6 = (const lean_object*)&l_LeanExport_Scan_pushIndRec___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__7;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__8;
static const lean_string_object l_LeanExport_Scan_pushIndRec___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ",\"k\":"};
static const lean_object* l_LeanExport_Scan_pushIndRec___closed__9 = (const lean_object*)&l_LeanExport_Scan_pushIndRec___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__10;
static lean_once_cell_t l_LeanExport_Scan_pushIndRec___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushIndRec___closed__11;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndRec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndRec___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_LeanExport_Scan_pushIndCtor___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0(lean_object*, lean_object*);
static const lean_closure_object l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_LeanExport_Scan_pushIndRec___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_LeanExport_Scan_pushIndType___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "{\"axiom\":{\"isUnsafe\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__2;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "{\"def\":{\"all\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__5;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"hints\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__6 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__7;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__8;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"safety\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__9 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__10;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__11;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"value\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__12 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__12_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__13;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__14;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "{\"thm\":{\"all\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__15 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__15_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__16;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__17;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "{\"opaque\":{\"all\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__18 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__18_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__19;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__20;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "{\"quot\":{\"kind\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__21 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__21_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__22;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__23;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "{\"inductive\":{\"ctors\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__24 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__24_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__25;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__26;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"recs\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__27 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__27_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__28;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__29;
static const lean_string_object l_LeanExport_Scan_pushDecl___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"types\":"};
static const lean_object* l_LeanExport_Scan_pushDecl___closed__30 = (const lean_object*)&l_LeanExport_Scan_pushDecl___closed__30_value;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__31;
static lean_once_cell_t l_LeanExport_Scan_pushDecl___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushDecl___closed__32;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDecl(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_writeMdataLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "{\"ie\":"};
static const lean_object* l_LeanExport_Scan_writeMdataLine___closed__0 = (const lean_object*)&l_LeanExport_Scan_writeMdataLine___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__1;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__2;
static const lean_string_object l_LeanExport_Scan_writeMdataLine___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ",\"mdata\":{\"data\":"};
static const lean_object* l_LeanExport_Scan_writeMdataLine___closed__3 = (const lean_object*)&l_LeanExport_Scan_writeMdataLine___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__4;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__5;
static const lean_string_object l_LeanExport_Scan_writeMdataLine___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"expr\":"};
static const lean_object* l_LeanExport_Scan_writeMdataLine___closed__6 = (const lean_object*)&l_LeanExport_Scan_writeMdataLine___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__7;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__8;
static const lean_string_object l_LeanExport_Scan_writeMdataLine___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "}}\n"};
static const lean_object* l_LeanExport_Scan_writeMdataLine___closed__9 = (const lean_object*)&l_LeanExport_Scan_writeMdataLine___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__10;
static lean_once_cell_t l_LeanExport_Scan_writeMdataLine___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeMdataLine___closed__11;
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeMdataLine(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeMdataLine___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_writeHeaderLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "{\"meta\":"};
static const lean_object* l_LeanExport_Scan_writeHeaderLine___closed__0 = (const lean_object*)&l_LeanExport_Scan_writeHeaderLine___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_writeHeaderLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeHeaderLine___closed__1;
static lean_once_cell_t l_LeanExport_Scan_writeHeaderLine___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeHeaderLine___closed__2;
static const lean_string_object l_LeanExport_Scan_writeHeaderLine___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "}\n"};
static const lean_object* l_LeanExport_Scan_writeHeaderLine___closed__3 = (const lean_object*)&l_LeanExport_Scan_writeHeaderLine___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_writeHeaderLine___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeHeaderLine___closed__4;
static lean_once_cell_t l_LeanExport_Scan_writeHeaderLine___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeHeaderLine___closed__5;
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeHeaderLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeHeaderLine___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_writeNameLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "{\"in\":"};
static const lean_object* l_LeanExport_Scan_writeNameLine___closed__0 = (const lean_object*)&l_LeanExport_Scan_writeNameLine___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__1;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__2;
static const lean_string_object l_LeanExport_Scan_writeNameLine___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ",\"str\":{\"pre\":"};
static const lean_object* l_LeanExport_Scan_writeNameLine___closed__3 = (const lean_object*)&l_LeanExport_Scan_writeNameLine___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__4;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__5;
static const lean_string_object l_LeanExport_Scan_writeNameLine___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ",\"str\":"};
static const lean_object* l_LeanExport_Scan_writeNameLine___closed__6 = (const lean_object*)&l_LeanExport_Scan_writeNameLine___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__7;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__8;
static const lean_string_object l_LeanExport_Scan_writeNameLine___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ",\"num\":{\"i\":"};
static const lean_object* l_LeanExport_Scan_writeNameLine___closed__9 = (const lean_object*)&l_LeanExport_Scan_writeNameLine___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__10;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__11;
static const lean_string_object l_LeanExport_Scan_writeNameLine___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ",\"pre\":"};
static const lean_object* l_LeanExport_Scan_writeNameLine___closed__12 = (const lean_object*)&l_LeanExport_Scan_writeNameLine___closed__12_value;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__13;
static lean_once_cell_t l_LeanExport_Scan_writeNameLine___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeNameLine___closed__14;
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeNameLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeNameLine___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_writeLevelLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "{\"il\":"};
static const lean_object* l_LeanExport_Scan_writeLevelLine___closed__0 = (const lean_object*)&l_LeanExport_Scan_writeLevelLine___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__1;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__2;
static const lean_string_object l_LeanExport_Scan_writeLevelLine___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"succ\":"};
static const lean_object* l_LeanExport_Scan_writeLevelLine___closed__3 = (const lean_object*)&l_LeanExport_Scan_writeLevelLine___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__4;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__5;
static const lean_string_object l_LeanExport_Scan_writeLevelLine___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ",\"max\":"};
static const lean_object* l_LeanExport_Scan_writeLevelLine___closed__6 = (const lean_object*)&l_LeanExport_Scan_writeLevelLine___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__7;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__8;
static const lean_string_object l_LeanExport_Scan_writeLevelLine___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"imax\":"};
static const lean_object* l_LeanExport_Scan_writeLevelLine___closed__9 = (const lean_object*)&l_LeanExport_Scan_writeLevelLine___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__10;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__11;
static const lean_string_object l_LeanExport_Scan_writeLevelLine___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"param\":"};
static const lean_object* l_LeanExport_Scan_writeLevelLine___closed__12 = (const lean_object*)&l_LeanExport_Scan_writeLevelLine___closed__12_value;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__13;
static lean_once_cell_t l_LeanExport_Scan_writeLevelLine___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLevelLine___closed__14;
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLevelLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLevelLine___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_pushBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "{\"binderInfo\":"};
static const lean_object* l_LeanExport_Scan_pushBinder___closed__0 = (const lean_object*)&l_LeanExport_Scan_pushBinder___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_pushBinder___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBinder___closed__1;
static lean_once_cell_t l_LeanExport_Scan_pushBinder___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBinder___closed__2;
static const lean_string_object l_LeanExport_Scan_pushBinder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"body\":"};
static const lean_object* l_LeanExport_Scan_pushBinder___closed__3 = (const lean_object*)&l_LeanExport_Scan_pushBinder___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_pushBinder___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBinder___closed__4;
static lean_once_cell_t l_LeanExport_Scan_pushBinder___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_pushBinder___closed__5;
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBinder(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "{\"bvar\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__0 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__1;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__2;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ",\"ie\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__3 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__3_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__4;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__5;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"sort\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__6 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__6_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__7;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__8;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "{\"const\":{\"name\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__9 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__9_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__10;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__11;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ",\"us\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__12 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__12_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__13;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__14;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "},\"ie\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__15 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__15_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__16;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__17;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "{\"app\":{\"arg\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__18 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__18_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__19;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__20;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ",\"fn\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__21 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__21_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__22;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__23;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ",\"lam\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__24 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__24_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__25;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__26;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "{\"forallE\":{\"binderInfo\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__27 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__27_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__28;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__29;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = ",\"letE\":{\"body\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__30 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__30_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__31;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__32;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"nondep\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__33 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__33_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__34;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__35;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = ",\"proj\":{\"idx\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__36 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__36_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__37;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__38;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"struct\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__39 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__39_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__40;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__41;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ",\"typeName\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__42 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__42_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__43;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__44;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ",\"natVal\":\""};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__45 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__45_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__46;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__47;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\"}\n"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__48 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__48_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__49;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__50;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"strVal\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__51 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__51_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__52;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__53;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{}"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__54 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__54_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeExprLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeExprLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeDeclLine(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_writeLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "{\"meta\":{}}\n"};
static const lean_object* l_LeanExport_Scan_writeLine___closed__0 = (const lean_object*)&l_LeanExport_Scan_writeLine___closed__0_value;
static lean_once_cell_t l_LeanExport_Scan_writeLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLine___closed__1;
static lean_once_cell_t l_LeanExport_Scan_writeLine___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeLine___closed__2;
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLit(lean_object* v_b_1_, lean_object* v_s_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; 
v___x_3_ = lean_string_to_utf8(v_s_2_);
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = lean_byte_array_size(v_b_1_);
v___x_6_ = lean_byte_array_size(v___x_3_);
v___x_7_ = 0;
v___x_8_ = lean_byte_array_copy_slice(v___x_3_, v___x_4_, v_b_1_, v___x_5_, v___x_6_, v___x_7_);
lean_dec_ref(v___x_3_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigits64(lean_object* v_b_9_, uint64_t v_n_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_zero_12_; uint8_t v_isZero_13_; 
v_zero_12_ = lean_unsigned_to_nat(0u);
v_isZero_13_ = lean_nat_dec_eq(v_x_11_, v_zero_12_);
if (v_isZero_13_ == 1)
{
return v_b_9_;
}
else
{
uint64_t v___x_14_; uint8_t v___x_15_; 
v___x_14_ = 10ULL;
v___x_15_ = lean_uint64_dec_lt(v_n_10_, v___x_14_);
if (v___x_15_ == 0)
{
lean_object* v_one_16_; lean_object* v_n_17_; uint64_t v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; uint64_t v___x_21_; uint8_t v___x_22_; uint8_t v___x_23_; lean_object* v___x_24_; 
v_one_16_ = lean_unsigned_to_nat(1u);
v_n_17_ = lean_nat_sub(v_x_11_, v_one_16_);
v___x_18_ = lean_uint64_div(v_n_10_, v___x_14_);
v___x_19_ = l_LeanExport_Scan_pushDigits64(v_b_9_, v___x_18_, v_n_17_);
lean_dec(v_n_17_);
v___x_20_ = 48;
v___x_21_ = lean_uint64_mod(v_n_10_, v___x_14_);
v___x_22_ = lean_uint64_to_uint8(v___x_21_);
v___x_23_ = lean_uint8_add(v___x_20_, v___x_22_);
v___x_24_ = lean_byte_array_push(v___x_19_, v___x_23_);
return v___x_24_;
}
else
{
uint8_t v___x_25_; uint8_t v___x_26_; uint8_t v___x_27_; lean_object* v___x_28_; 
v___x_25_ = 48;
v___x_26_ = lean_uint64_to_uint8(v_n_10_);
v___x_27_ = lean_uint8_add(v___x_25_, v___x_26_);
v___x_28_ = lean_byte_array_push(v_b_9_, v___x_27_);
return v___x_28_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigits64___boxed(lean_object* v_b_29_, lean_object* v_n_30_, lean_object* v_x_31_){
_start:
{
uint64_t v_n_boxed_32_; lean_object* v_res_33_; 
v_n_boxed_32_ = lean_unbox_uint64(v_n_30_);
lean_dec_ref(v_n_30_);
v_res_33_ = l_LeanExport_Scan_pushDigits64(v_b_29_, v_n_boxed_32_, v_x_31_);
lean_dec(v_x_31_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigitsNat(lean_object* v_b_34_, lean_object* v_n_35_){
_start:
{
lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(10u);
v___x_37_ = lean_nat_dec_lt(v_n_35_, v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; lean_object* v___x_41_; uint8_t v___x_42_; uint8_t v___x_43_; lean_object* v___x_44_; 
v___x_38_ = lean_nat_div(v_n_35_, v___x_36_);
v___x_39_ = l_LeanExport_Scan_pushDigitsNat(v_b_34_, v___x_38_);
lean_dec(v___x_38_);
v___x_40_ = 48;
v___x_41_ = lean_nat_mod(v_n_35_, v___x_36_);
v___x_42_ = lean_uint8_of_nat(v___x_41_);
lean_dec(v___x_41_);
v___x_43_ = lean_uint8_add(v___x_40_, v___x_42_);
v___x_44_ = lean_byte_array_push(v___x_39_, v___x_43_);
return v___x_44_;
}
else
{
uint8_t v___x_45_; uint8_t v___x_46_; uint8_t v___x_47_; lean_object* v___x_48_; 
v___x_45_ = 48;
v___x_46_ = lean_uint8_of_nat(v_n_35_);
v___x_47_ = lean_uint8_add(v___x_45_, v___x_46_);
v___x_48_ = lean_byte_array_push(v_b_34_, v___x_47_);
return v___x_48_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigitsNat___boxed(lean_object* v_b_49_, lean_object* v_n_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_LeanExport_Scan_pushDigitsNat(v_b_49_, v_n_50_);
lean_dec(v_n_50_);
return v_res_51_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushNat___closed__0(void){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_cstr_to_nat("18446744073709551616");
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNat(lean_object* v_b_53_, lean_object* v_n_54_){
_start:
{
lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_55_ = lean_unsigned_to_nat(10u);
v___x_56_ = lean_nat_dec_lt(v_n_54_, v___x_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; uint8_t v___x_58_; 
v___x_57_ = lean_obj_once(&l_LeanExport_Scan_pushNat___closed__0, &l_LeanExport_Scan_pushNat___closed__0_once, _init_l_LeanExport_Scan_pushNat___closed__0);
v___x_58_ = lean_nat_dec_lt(v_n_54_, v___x_57_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; 
v___x_59_ = l_LeanExport_Scan_pushDigitsNat(v_b_53_, v_n_54_);
return v___x_59_;
}
else
{
uint64_t v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_uint64_of_nat(v_n_54_);
v___x_61_ = lean_unsigned_to_nat(20u);
v___x_62_ = l_LeanExport_Scan_pushDigits64(v_b_53_, v___x_60_, v___x_61_);
return v___x_62_;
}
}
else
{
uint8_t v___x_63_; uint8_t v___x_64_; uint8_t v___x_65_; lean_object* v___x_66_; 
v___x_63_ = 48;
v___x_64_ = lean_uint8_of_nat(v_n_54_);
v___x_65_ = lean_uint8_add(v___x_63_, v___x_64_);
v___x_66_ = lean_byte_array_push(v_b_53_, v___x_65_);
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNat___boxed(lean_object* v_b_67_, lean_object* v_n_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_LeanExport_Scan_pushNat(v_b_67_, v_n_68_);
lean_dec(v_n_68_);
return v_res_69_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__1(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = ((lean_object*)(l_LeanExport_Scan_pushBool___closed__0));
v___x_72_ = lean_string_to_utf8(v___x_71_);
return v___x_72_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__2(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_73_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_74_ = lean_byte_array_size(v___x_73_);
return v___x_74_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__4(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = ((lean_object*)(l_LeanExport_Scan_pushBool___closed__3));
v___x_77_ = lean_string_to_utf8(v___x_76_);
return v___x_77_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__5(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_79_ = lean_byte_array_size(v___x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBool(lean_object* v_b_80_, uint8_t v_x_81_){
_start:
{
if (v_x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_82_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = lean_byte_array_size(v_b_80_);
v___x_85_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_86_ = lean_byte_array_copy_slice(v___x_82_, v___x_83_, v_b_80_, v___x_84_, v___x_85_, v_x_81_);
return v___x_86_;
}
else
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; lean_object* v___x_92_; 
v___x_87_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_88_ = lean_unsigned_to_nat(0u);
v___x_89_ = lean_byte_array_size(v_b_80_);
v___x_90_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_91_ = 0;
v___x_92_ = lean_byte_array_copy_slice(v___x_87_, v___x_88_, v_b_80_, v___x_89_, v___x_90_, v___x_91_);
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBool___boxed(lean_object* v_b_93_, lean_object* v_x_94_){
_start:
{
uint8_t v_x_boxed_95_; lean_object* v_res_96_; 
v_x_boxed_95_ = lean_unbox(v_x_94_);
v_res_96_ = l_LeanExport_Scan_pushBool(v_b_93_, v_x_boxed_95_);
return v_res_96_;
}
}
LEAN_EXPORT uint8_t l_LeanExport_Scan_hexDigit(uint8_t v_n_97_){
_start:
{
uint8_t v___x_98_; uint8_t v___x_99_; 
v___x_98_ = 10;
v___x_99_ = lean_uint8_dec_lt(v_n_97_, v___x_98_);
if (v___x_99_ == 0)
{
uint8_t v___x_100_; uint8_t v___x_101_; 
v___x_100_ = 87;
v___x_101_ = lean_uint8_add(v___x_100_, v_n_97_);
return v___x_101_;
}
else
{
uint8_t v___x_102_; uint8_t v___x_103_; 
v___x_102_ = 48;
v___x_103_ = lean_uint8_add(v___x_102_, v_n_97_);
return v___x_103_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_hexDigit___boxed(lean_object* v_n_104_){
_start:
{
uint8_t v_n_boxed_105_; uint8_t v_res_106_; lean_object* v_r_107_; 
v_n_boxed_105_ = lean_unbox(v_n_104_);
v_res_106_ = l_LeanExport_Scan_hexDigit(v_n_boxed_105_);
v_r_107_ = lean_box(v_res_106_);
return v_r_107_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushEscaped___closed__1(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = ((lean_object*)(l_LeanExport_Scan_pushEscaped___closed__0));
v___x_110_ = lean_string_to_utf8(v___x_109_);
return v___x_110_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushEscaped___closed__2(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = lean_obj_once(&l_LeanExport_Scan_pushEscaped___closed__1, &l_LeanExport_Scan_pushEscaped___closed__1_once, _init_l_LeanExport_Scan_pushEscaped___closed__1);
v___x_112_ = lean_byte_array_size(v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushEscaped(lean_object* v_b_113_, lean_object* v_s_114_, lean_object* v_i_115_){
_start:
{
lean_object* v___y_117_; lean_object* v___y_122_; uint8_t v___y_123_; lean_object* v___x_125_; uint8_t v___x_126_; 
v___x_125_ = lean_string_utf8_byte_size(v_s_114_);
v___x_126_ = lean_nat_dec_lt(v_i_115_, v___x_125_);
if (v___x_126_ == 0)
{
lean_dec(v_i_115_);
return v_b_113_;
}
else
{
uint8_t v_c_127_; uint8_t v___x_128_; uint8_t v___x_129_; 
lean_inc(v_i_115_);
v_c_127_ = lean_string_get_byte_fast(v_s_114_, v_i_115_);
v___x_128_ = 34;
v___x_129_ = lean_uint8_dec_eq(v_c_127_, v___x_128_);
if (v___x_129_ == 0)
{
uint8_t v___x_130_; uint8_t v___x_131_; 
v___x_130_ = 92;
v___x_131_ = lean_uint8_dec_eq(v_c_127_, v___x_130_);
if (v___x_131_ == 0)
{
uint8_t v___x_132_; uint8_t v___x_133_; 
v___x_132_ = 32;
v___x_133_ = lean_uint8_dec_lt(v_c_127_, v___x_132_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; 
v___x_134_ = lean_byte_array_push(v_b_113_, v_c_127_);
v___y_117_ = v___x_134_;
goto v___jp_116_;
}
else
{
uint8_t v___x_135_; uint8_t v___x_136_; 
v___x_135_ = 10;
v___x_136_ = lean_uint8_dec_eq(v_c_127_, v___x_135_);
if (v___x_136_ == 0)
{
uint8_t v___x_137_; uint8_t v___x_138_; 
v___x_137_ = 13;
v___x_138_ = lean_uint8_dec_eq(v_c_127_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; uint8_t v___y_146_; uint8_t v___x_154_; uint8_t v___x_155_; uint8_t v___x_156_; 
v___x_139_ = lean_obj_once(&l_LeanExport_Scan_pushEscaped___closed__1, &l_LeanExport_Scan_pushEscaped___closed__1_once, _init_l_LeanExport_Scan_pushEscaped___closed__1);
v___x_140_ = lean_unsigned_to_nat(0u);
v___x_141_ = lean_byte_array_size(v_b_113_);
v___x_142_ = lean_obj_once(&l_LeanExport_Scan_pushEscaped___closed__2, &l_LeanExport_Scan_pushEscaped___closed__2_once, _init_l_LeanExport_Scan_pushEscaped___closed__2);
v___x_143_ = lean_byte_array_copy_slice(v___x_139_, v___x_140_, v_b_113_, v___x_141_, v___x_142_, v___x_138_);
v___x_144_ = 16;
v___x_154_ = 4;
v___x_155_ = lean_uint8_shift_right(v_c_127_, v___x_154_);
v___x_156_ = lean_uint8_dec_lt(v___x_155_, v___x_135_);
if (v___x_156_ == 0)
{
uint8_t v___x_157_; uint8_t v___x_158_; 
v___x_157_ = 87;
v___x_158_ = lean_uint8_add(v___x_157_, v___x_155_);
v___y_146_ = v___x_158_;
goto v___jp_145_;
}
else
{
uint8_t v___x_159_; uint8_t v___x_160_; 
v___x_159_ = 48;
v___x_160_ = lean_uint8_add(v___x_159_, v___x_155_);
v___y_146_ = v___x_160_;
goto v___jp_145_;
}
v___jp_145_:
{
lean_object* v___x_147_; uint8_t v___x_148_; uint8_t v___x_149_; 
v___x_147_ = lean_byte_array_push(v___x_143_, v___y_146_);
v___x_148_ = lean_uint8_mod(v_c_127_, v___x_144_);
v___x_149_ = lean_uint8_dec_lt(v___x_148_, v___x_135_);
if (v___x_149_ == 0)
{
uint8_t v___x_150_; uint8_t v___x_151_; 
v___x_150_ = 87;
v___x_151_ = lean_uint8_add(v___x_150_, v___x_148_);
v___y_122_ = v___x_147_;
v___y_123_ = v___x_151_;
goto v___jp_121_;
}
else
{
uint8_t v___x_152_; uint8_t v___x_153_; 
v___x_152_ = 48;
v___x_153_ = lean_uint8_add(v___x_152_, v___x_148_);
v___y_122_ = v___x_147_;
v___y_123_ = v___x_153_;
goto v___jp_121_;
}
}
}
else
{
lean_object* v___x_161_; uint8_t v___x_162_; lean_object* v___x_163_; 
v___x_161_ = lean_byte_array_push(v_b_113_, v___x_130_);
v___x_162_ = 114;
v___x_163_ = lean_byte_array_push(v___x_161_, v___x_162_);
v___y_117_ = v___x_163_;
goto v___jp_116_;
}
}
else
{
lean_object* v___x_164_; uint8_t v___x_165_; lean_object* v___x_166_; 
v___x_164_ = lean_byte_array_push(v_b_113_, v___x_130_);
v___x_165_ = 110;
v___x_166_ = lean_byte_array_push(v___x_164_, v___x_165_);
v___y_117_ = v___x_166_;
goto v___jp_116_;
}
}
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = lean_byte_array_push(v_b_113_, v___x_130_);
v___x_168_ = lean_byte_array_push(v___x_167_, v___x_130_);
v___y_117_ = v___x_168_;
goto v___jp_116_;
}
}
else
{
uint8_t v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_169_ = 92;
v___x_170_ = lean_byte_array_push(v_b_113_, v___x_169_);
v___x_171_ = lean_byte_array_push(v___x_170_, v___x_128_);
v___y_117_ = v___x_171_;
goto v___jp_116_;
}
}
v___jp_116_:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_unsigned_to_nat(1u);
v___x_119_ = lean_nat_add(v_i_115_, v___x_118_);
lean_dec(v_i_115_);
v_b_113_ = v___y_117_;
v_i_115_ = v___x_119_;
goto _start;
}
v___jp_121_:
{
lean_object* v___x_124_; 
v___x_124_ = lean_byte_array_push(v___y_122_, v___y_123_);
v___y_117_ = v___x_124_;
goto v___jp_116_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushEscaped___boxed(lean_object* v_b_172_, lean_object* v_s_173_, lean_object* v_i_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_LeanExport_Scan_pushEscaped(v_b_172_, v_s_173_, v_i_174_);
lean_dec_ref(v_s_173_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushStr(lean_object* v_b_176_, lean_object* v_s_177_){
_start:
{
uint8_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_178_ = 34;
v___x_179_ = lean_byte_array_push(v_b_176_, v___x_178_);
v___x_180_ = lean_unsigned_to_nat(0u);
v___x_181_ = l_LeanExport_Scan_pushEscaped(v___x_179_, v_s_177_, v___x_180_);
v___x_182_ = lean_byte_array_push(v___x_181_, v___x_178_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushStr___boxed(lean_object* v_b_183_, lean_object* v_s_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = l_LeanExport_Scan_pushStr(v_b_183_, v_s_184_);
lean_dec_ref(v_s_184_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatListRest(lean_object* v_b_186_, lean_object* v_x_187_){
_start:
{
if (lean_obj_tag(v_x_187_) == 0)
{
return v_b_186_;
}
else
{
lean_object* v_head_188_; lean_object* v_tail_189_; uint8_t v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v_head_188_ = lean_ctor_get(v_x_187_, 0);
v_tail_189_ = lean_ctor_get(v_x_187_, 1);
v___x_190_ = 44;
v___x_191_ = lean_byte_array_push(v_b_186_, v___x_190_);
v___x_192_ = l_LeanExport_Scan_pushNat(v___x_191_, v_head_188_);
v_b_186_ = v___x_192_;
v_x_187_ = v_tail_189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatListRest___boxed(lean_object* v_b_194_, lean_object* v_x_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_LeanExport_Scan_pushNatListRest(v_b_194_, v_x_195_);
lean_dec(v_x_195_);
return v_res_196_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushNatList___closed__1(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = ((lean_object*)(l_LeanExport_Scan_pushNatList___closed__0));
v___x_199_ = lean_string_to_utf8(v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushNatList___closed__2(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_200_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_201_ = lean_byte_array_size(v___x_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatList(lean_object* v_b_202_, lean_object* v_x_203_){
_start:
{
if (lean_obj_tag(v_x_203_) == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; lean_object* v___x_209_; 
v___x_204_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_205_ = lean_unsigned_to_nat(0u);
v___x_206_ = lean_byte_array_size(v_b_202_);
v___x_207_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_208_ = 0;
v___x_209_ = lean_byte_array_copy_slice(v___x_204_, v___x_205_, v_b_202_, v___x_206_, v___x_207_, v___x_208_);
return v___x_209_;
}
else
{
lean_object* v_head_210_; lean_object* v_tail_211_; uint8_t v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; lean_object* v___x_217_; 
v_head_210_ = lean_ctor_get(v_x_203_, 0);
v_tail_211_ = lean_ctor_get(v_x_203_, 1);
v___x_212_ = 91;
v___x_213_ = lean_byte_array_push(v_b_202_, v___x_212_);
v___x_214_ = l_LeanExport_Scan_pushNat(v___x_213_, v_head_210_);
v___x_215_ = l_LeanExport_Scan_pushNatListRest(v___x_214_, v_tail_211_);
v___x_216_ = 93;
v___x_217_ = lean_byte_array_push(v___x_215_, v___x_216_);
return v___x_217_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatList___boxed(lean_object* v_b_218_, lean_object* v_x_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l_LeanExport_Scan_pushNatList(v_b_218_, v_x_219_);
lean_dec(v_x_219_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_spelling(uint8_t v_x_225_){
_start:
{
switch(v_x_225_)
{
case 0:
{
lean_object* v___x_226_; 
v___x_226_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__0));
return v___x_226_;
}
case 1:
{
lean_object* v___x_227_; 
v___x_227_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__1));
return v___x_227_;
}
case 2:
{
lean_object* v___x_228_; 
v___x_228_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__2));
return v___x_228_;
}
default: 
{
lean_object* v___x_229_; 
v___x_229_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__3));
return v___x_229_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___boxed(lean_object* v_x_230_){
_start:
{
uint8_t v_x_40__boxed_231_; lean_object* v_res_232_; 
v_x_40__boxed_231_ = lean_unbox(v_x_230_);
v_res_232_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_x_40__boxed_231_);
return v_res_232_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__1(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = ((lean_object*)(l_LeanExport_Scan_pushHints___closed__0));
v___x_235_ = lean_string_to_utf8(v___x_234_);
return v___x_235_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__2(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__1, &l_LeanExport_Scan_pushHints___closed__1_once, _init_l_LeanExport_Scan_pushHints___closed__1);
v___x_237_ = lean_byte_array_size(v___x_236_);
return v___x_237_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__4(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_239_ = ((lean_object*)(l_LeanExport_Scan_pushHints___closed__3));
v___x_240_ = lean_string_to_utf8(v___x_239_);
return v___x_240_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__5(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__4, &l_LeanExport_Scan_pushHints___closed__4_once, _init_l_LeanExport_Scan_pushHints___closed__4);
v___x_242_ = lean_byte_array_size(v___x_241_);
return v___x_242_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__7(void){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = ((lean_object*)(l_LeanExport_Scan_pushHints___closed__6));
v___x_245_ = lean_string_to_utf8(v___x_244_);
return v___x_245_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__8(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__7, &l_LeanExport_Scan_pushHints___closed__7_once, _init_l_LeanExport_Scan_pushHints___closed__7);
v___x_247_ = lean_byte_array_size(v___x_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHints(lean_object* v_b_248_, lean_object* v_x_249_){
_start:
{
switch(lean_obj_tag(v_x_249_))
{
case 0:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; lean_object* v___x_255_; 
v___x_250_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__1, &l_LeanExport_Scan_pushHints___closed__1_once, _init_l_LeanExport_Scan_pushHints___closed__1);
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_byte_array_size(v_b_248_);
v___x_253_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__2, &l_LeanExport_Scan_pushHints___closed__2_once, _init_l_LeanExport_Scan_pushHints___closed__2);
v___x_254_ = 0;
v___x_255_ = lean_byte_array_copy_slice(v___x_250_, v___x_251_, v_b_248_, v___x_252_, v___x_253_, v___x_254_);
return v___x_255_;
}
case 1:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; lean_object* v___x_261_; 
v___x_256_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__4, &l_LeanExport_Scan_pushHints___closed__4_once, _init_l_LeanExport_Scan_pushHints___closed__4);
v___x_257_ = lean_unsigned_to_nat(0u);
v___x_258_ = lean_byte_array_size(v_b_248_);
v___x_259_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__5, &l_LeanExport_Scan_pushHints___closed__5_once, _init_l_LeanExport_Scan_pushHints___closed__5);
v___x_260_ = 0;
v___x_261_ = lean_byte_array_copy_slice(v___x_256_, v___x_257_, v_b_248_, v___x_258_, v___x_259_, v___x_260_);
return v___x_261_;
}
default: 
{
lean_object* v_n_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; lean_object* v___x_271_; 
v_n_262_ = lean_ctor_get(v_x_249_, 0);
v___x_263_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__7, &l_LeanExport_Scan_pushHints___closed__7_once, _init_l_LeanExport_Scan_pushHints___closed__7);
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = lean_byte_array_size(v_b_248_);
v___x_266_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__8, &l_LeanExport_Scan_pushHints___closed__8_once, _init_l_LeanExport_Scan_pushHints___closed__8);
v___x_267_ = 0;
v___x_268_ = lean_byte_array_copy_slice(v___x_263_, v___x_264_, v_b_248_, v___x_265_, v___x_266_, v___x_267_);
v___x_269_ = l_LeanExport_Scan_pushNat(v___x_268_, v_n_262_);
v___x_270_ = 125;
v___x_271_ = lean_byte_array_push(v___x_269_, v___x_270_);
return v___x_271_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHints___boxed(lean_object* v_b_272_, lean_object* v_x_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_LeanExport_Scan_pushHints(v_b_272_, v_x_273_);
lean_dec(v_x_273_);
return v_res_274_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__1(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = ((lean_object*)(l_LeanExport_Scan_pushRule___closed__0));
v___x_277_ = lean_string_to_utf8(v___x_276_);
return v___x_277_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__2(void){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__1, &l_LeanExport_Scan_pushRule___closed__1_once, _init_l_LeanExport_Scan_pushRule___closed__1);
v___x_279_ = lean_byte_array_size(v___x_278_);
return v___x_279_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__4(void){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = ((lean_object*)(l_LeanExport_Scan_pushRule___closed__3));
v___x_282_ = lean_string_to_utf8(v___x_281_);
return v___x_282_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__5(void){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_283_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__4, &l_LeanExport_Scan_pushRule___closed__4_once, _init_l_LeanExport_Scan_pushRule___closed__4);
v___x_284_ = lean_byte_array_size(v___x_283_);
return v___x_284_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__7(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = ((lean_object*)(l_LeanExport_Scan_pushRule___closed__6));
v___x_287_ = lean_string_to_utf8(v___x_286_);
return v___x_287_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__8(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__7, &l_LeanExport_Scan_pushRule___closed__7_once, _init_l_LeanExport_Scan_pushRule___closed__7);
v___x_289_ = lean_byte_array_size(v___x_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRule(lean_object* v_b_290_, lean_object* v_r_291_){
_start:
{
lean_object* v_ctor_292_; lean_object* v_nfields_293_; lean_object* v_rhs_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; lean_object* v___x_300_; lean_object* v_b_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v_b_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; lean_object* v___x_313_; 
v_ctor_292_ = lean_ctor_get(v_r_291_, 0);
v_nfields_293_ = lean_ctor_get(v_r_291_, 1);
v_rhs_294_ = lean_ctor_get(v_r_291_, 2);
v___x_295_ = lean_byte_array_size(v_b_290_);
v___x_296_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__1, &l_LeanExport_Scan_pushRule___closed__1_once, _init_l_LeanExport_Scan_pushRule___closed__1);
v___x_297_ = lean_unsigned_to_nat(0u);
v___x_298_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__2, &l_LeanExport_Scan_pushRule___closed__2_once, _init_l_LeanExport_Scan_pushRule___closed__2);
v___x_299_ = 0;
v___x_300_ = lean_byte_array_copy_slice(v___x_296_, v___x_297_, v_b_290_, v___x_295_, v___x_298_, v___x_299_);
v_b_301_ = l_LeanExport_Scan_pushNat(v___x_300_, v_ctor_292_);
v___x_302_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__4, &l_LeanExport_Scan_pushRule___closed__4_once, _init_l_LeanExport_Scan_pushRule___closed__4);
v___x_303_ = lean_byte_array_size(v_b_301_);
v___x_304_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__5, &l_LeanExport_Scan_pushRule___closed__5_once, _init_l_LeanExport_Scan_pushRule___closed__5);
v___x_305_ = lean_byte_array_copy_slice(v___x_302_, v___x_297_, v_b_301_, v___x_303_, v___x_304_, v___x_299_);
v_b_306_ = l_LeanExport_Scan_pushNat(v___x_305_, v_nfields_293_);
v___x_307_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__7, &l_LeanExport_Scan_pushRule___closed__7_once, _init_l_LeanExport_Scan_pushRule___closed__7);
v___x_308_ = lean_byte_array_size(v_b_306_);
v___x_309_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__8, &l_LeanExport_Scan_pushRule___closed__8_once, _init_l_LeanExport_Scan_pushRule___closed__8);
v___x_310_ = lean_byte_array_copy_slice(v___x_307_, v___x_297_, v_b_306_, v___x_308_, v___x_309_, v___x_299_);
v___x_311_ = l_LeanExport_Scan_pushNat(v___x_310_, v_rhs_294_);
v___x_312_ = 125;
v___x_313_ = lean_byte_array_push(v___x_311_, v___x_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRule___boxed(lean_object* v_b_314_, lean_object* v_r_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_LeanExport_Scan_pushRule(v_b_314_, v_r_315_);
lean_dec_ref(v_r_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRulesRest(lean_object* v_b_317_, lean_object* v_x_318_){
_start:
{
if (lean_obj_tag(v_x_318_) == 0)
{
return v_b_317_;
}
else
{
lean_object* v_head_319_; lean_object* v_tail_320_; uint8_t v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v_head_319_ = lean_ctor_get(v_x_318_, 0);
v_tail_320_ = lean_ctor_get(v_x_318_, 1);
v___x_321_ = 44;
v___x_322_ = lean_byte_array_push(v_b_317_, v___x_321_);
v___x_323_ = l_LeanExport_Scan_pushRule(v___x_322_, v_head_319_);
v_b_317_ = v___x_323_;
v_x_318_ = v_tail_320_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRulesRest___boxed(lean_object* v_b_325_, lean_object* v_x_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_LeanExport_Scan_pushRulesRest(v_b_325_, v_x_326_);
lean_dec(v_x_326_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRules(lean_object* v_b_328_, lean_object* v_x_329_){
_start:
{
if (lean_obj_tag(v_x_329_) == 0)
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; lean_object* v___x_335_; 
v___x_330_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_331_ = lean_unsigned_to_nat(0u);
v___x_332_ = lean_byte_array_size(v_b_328_);
v___x_333_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_334_ = 0;
v___x_335_ = lean_byte_array_copy_slice(v___x_330_, v___x_331_, v_b_328_, v___x_332_, v___x_333_, v___x_334_);
return v___x_335_;
}
else
{
lean_object* v_head_336_; lean_object* v_tail_337_; uint8_t v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; lean_object* v___x_343_; 
v_head_336_ = lean_ctor_get(v_x_329_, 0);
v_tail_337_ = lean_ctor_get(v_x_329_, 1);
v___x_338_ = 91;
v___x_339_ = lean_byte_array_push(v_b_328_, v___x_338_);
v___x_340_ = l_LeanExport_Scan_pushRule(v___x_339_, v_head_336_);
v___x_341_ = l_LeanExport_Scan_pushRulesRest(v___x_340_, v_tail_337_);
v___x_342_ = 93;
v___x_343_ = lean_byte_array_push(v___x_341_, v___x_342_);
return v___x_343_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRules___boxed(lean_object* v_b_344_, lean_object* v_x_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_LeanExport_Scan_pushRules(v_b_344_, v_x_345_);
lean_dec(v_x_345_);
return v_res_346_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__1(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = ((lean_object*)(l_LeanExport_Scan_pushLevelParamsName___closed__0));
v___x_349_ = lean_string_to_utf8(v___x_348_);
return v___x_349_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__2(void){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_351_ = lean_byte_array_size(v___x_350_);
return v___x_351_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__4(void){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = ((lean_object*)(l_LeanExport_Scan_pushLevelParamsName___closed__3));
v___x_354_ = lean_string_to_utf8(v___x_353_);
return v___x_354_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__5(void){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_355_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_356_ = lean_byte_array_size(v___x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLevelParamsName(lean_object* v_b_357_, lean_object* v_cv_358_){
_start:
{
lean_object* v_name_359_; lean_object* v_levelParams_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; lean_object* v___x_366_; lean_object* v_b_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
v_name_359_ = lean_ctor_get(v_cv_358_, 0);
v_levelParams_360_ = lean_ctor_get(v_cv_358_, 1);
v___x_361_ = lean_byte_array_size(v_b_357_);
v___x_362_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_363_ = lean_unsigned_to_nat(0u);
v___x_364_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_365_ = 0;
v___x_366_ = lean_byte_array_copy_slice(v___x_362_, v___x_363_, v_b_357_, v___x_361_, v___x_364_, v___x_365_);
v_b_367_ = l_LeanExport_Scan_pushNatList(v___x_366_, v_levelParams_360_);
v___x_368_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_369_ = lean_byte_array_size(v_b_367_);
v___x_370_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_371_ = lean_byte_array_copy_slice(v___x_368_, v___x_363_, v_b_367_, v___x_369_, v___x_370_, v___x_365_);
v___x_372_ = l_LeanExport_Scan_pushNat(v___x_371_, v_name_359_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLevelParamsName___boxed(lean_object* v_b_373_, lean_object* v_cv_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_LeanExport_Scan_pushLevelParamsName(v_b_373_, v_cv_374_);
lean_dec_ref(v_cv_374_);
return v_res_375_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__1(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__0));
v___x_378_ = lean_string_to_utf8(v___x_377_);
return v___x_378_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__2(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__1, &l_LeanExport_Scan_pushIndType___closed__1_once, _init_l_LeanExport_Scan_pushIndType___closed__1);
v___x_380_ = lean_byte_array_size(v___x_379_);
return v___x_380_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__4(void){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_382_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__3));
v___x_383_ = lean_string_to_utf8(v___x_382_);
return v___x_383_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__5(void){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__4, &l_LeanExport_Scan_pushIndType___closed__4_once, _init_l_LeanExport_Scan_pushIndType___closed__4);
v___x_385_ = lean_byte_array_size(v___x_384_);
return v___x_385_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__7(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__6));
v___x_388_ = lean_string_to_utf8(v___x_387_);
return v___x_388_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__8(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_390_ = lean_byte_array_size(v___x_389_);
return v___x_390_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__10(void){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__9));
v___x_393_ = lean_string_to_utf8(v___x_392_);
return v___x_393_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__11(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_394_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_395_ = lean_byte_array_size(v___x_394_);
return v___x_395_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__13(void){
_start:
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__12));
v___x_398_ = lean_string_to_utf8(v___x_397_);
return v___x_398_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__14(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_399_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_400_ = lean_byte_array_size(v___x_399_);
return v___x_400_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__16(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__15));
v___x_403_ = lean_string_to_utf8(v___x_402_);
return v___x_403_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__17(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__16, &l_LeanExport_Scan_pushIndType___closed__16_once, _init_l_LeanExport_Scan_pushIndType___closed__16);
v___x_405_ = lean_byte_array_size(v___x_404_);
return v___x_405_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__19(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__18));
v___x_408_ = lean_string_to_utf8(v___x_407_);
return v___x_408_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__20(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__19, &l_LeanExport_Scan_pushIndType___closed__19_once, _init_l_LeanExport_Scan_pushIndType___closed__19);
v___x_410_ = lean_byte_array_size(v___x_409_);
return v___x_410_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__22(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__21));
v___x_413_ = lean_string_to_utf8(v___x_412_);
return v___x_413_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__23(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__22, &l_LeanExport_Scan_pushIndType___closed__22_once, _init_l_LeanExport_Scan_pushIndType___closed__22);
v___x_415_ = lean_byte_array_size(v___x_414_);
return v___x_415_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__25(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__24));
v___x_418_ = lean_string_to_utf8(v___x_417_);
return v___x_418_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__26(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__25, &l_LeanExport_Scan_pushIndType___closed__25_once, _init_l_LeanExport_Scan_pushIndType___closed__25);
v___x_420_ = lean_byte_array_size(v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__28(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__27));
v___x_423_ = lean_string_to_utf8(v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__29(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__28, &l_LeanExport_Scan_pushIndType___closed__28_once, _init_l_LeanExport_Scan_pushIndType___closed__28);
v___x_425_ = lean_byte_array_size(v___x_424_);
return v___x_425_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__31(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__30));
v___x_428_ = lean_string_to_utf8(v___x_427_);
return v___x_428_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__32(void){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_429_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__31, &l_LeanExport_Scan_pushIndType___closed__31_once, _init_l_LeanExport_Scan_pushIndType___closed__31);
v___x_430_ = lean_byte_array_size(v___x_429_);
return v___x_430_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__34(void){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__33));
v___x_433_ = lean_string_to_utf8(v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__35(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__34, &l_LeanExport_Scan_pushIndType___closed__34_once, _init_l_LeanExport_Scan_pushIndType___closed__34);
v___x_435_ = lean_byte_array_size(v___x_434_);
return v___x_435_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__37(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__36));
v___x_438_ = lean_string_to_utf8(v___x_437_);
return v___x_438_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__38(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__37, &l_LeanExport_Scan_pushIndType___closed__37_once, _init_l_LeanExport_Scan_pushIndType___closed__37);
v___x_440_ = lean_byte_array_size(v___x_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndType(lean_object* v_b_441_, lean_object* v_t_442_){
_start:
{
lean_object* v_cv_443_; lean_object* v_ctors_444_; uint8_t v_isRec_445_; uint8_t v_isUnsafe_446_; lean_object* v_numIndices_447_; lean_object* v_numNested_448_; lean_object* v_numParams_449_; lean_object* v_all_450_; uint8_t v_isImpredicative_451_; uint8_t v_isK_452_; uint8_t v_hasProjections_453_; uint8_t v_hasEta_454_; uint8_t v_hasLargeElim_455_; lean_object* v___y_457_; lean_object* v___y_498_; lean_object* v___y_514_; lean_object* v___y_530_; lean_object* v___y_546_; lean_object* v___y_562_; lean_object* v___y_578_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; uint8_t v___x_597_; lean_object* v___x_598_; lean_object* v_b_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v_b_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v_cv_443_ = lean_ctor_get(v_t_442_, 0);
v_ctors_444_ = lean_ctor_get(v_t_442_, 1);
v_isRec_445_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6);
v_isUnsafe_446_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6 + 1);
v_numIndices_447_ = lean_ctor_get(v_t_442_, 2);
v_numNested_448_ = lean_ctor_get(v_t_442_, 3);
v_numParams_449_ = lean_ctor_get(v_t_442_, 4);
v_all_450_ = lean_ctor_get(v_t_442_, 5);
v_isImpredicative_451_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6 + 2);
v_isK_452_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6 + 3);
v_hasProjections_453_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6 + 4);
v_hasEta_454_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6 + 5);
v_hasLargeElim_455_ = lean_ctor_get_uint8(v_t_442_, sizeof(void*)*6 + 6);
v___x_593_ = lean_byte_array_size(v_b_441_);
v___x_594_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__31, &l_LeanExport_Scan_pushIndType___closed__31_once, _init_l_LeanExport_Scan_pushIndType___closed__31);
v___x_595_ = lean_unsigned_to_nat(0u);
v___x_596_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__32, &l_LeanExport_Scan_pushIndType___closed__32_once, _init_l_LeanExport_Scan_pushIndType___closed__32);
v___x_597_ = 0;
v___x_598_ = lean_byte_array_copy_slice(v___x_594_, v___x_595_, v_b_441_, v___x_593_, v___x_596_, v___x_597_);
v_b_599_ = l_LeanExport_Scan_pushNatList(v___x_598_, v_all_450_);
v___x_600_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__34, &l_LeanExport_Scan_pushIndType___closed__34_once, _init_l_LeanExport_Scan_pushIndType___closed__34);
v___x_601_ = lean_byte_array_size(v_b_599_);
v___x_602_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__35, &l_LeanExport_Scan_pushIndType___closed__35_once, _init_l_LeanExport_Scan_pushIndType___closed__35);
v___x_603_ = lean_byte_array_copy_slice(v___x_600_, v___x_595_, v_b_599_, v___x_601_, v___x_602_, v___x_597_);
v_b_604_ = l_LeanExport_Scan_pushNatList(v___x_603_, v_ctors_444_);
v___x_605_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__37, &l_LeanExport_Scan_pushIndType___closed__37_once, _init_l_LeanExport_Scan_pushIndType___closed__37);
v___x_606_ = lean_byte_array_size(v_b_604_);
v___x_607_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__38, &l_LeanExport_Scan_pushIndType___closed__38_once, _init_l_LeanExport_Scan_pushIndType___closed__38);
v___x_608_ = lean_byte_array_copy_slice(v___x_605_, v___x_595_, v_b_604_, v___x_606_, v___x_607_, v___x_597_);
if (v_hasEta_454_ == 0)
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_609_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_610_ = lean_byte_array_size(v___x_608_);
v___x_611_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_612_ = lean_byte_array_copy_slice(v___x_609_, v___x_595_, v___x_608_, v___x_610_, v___x_611_, v_hasEta_454_);
v___y_578_ = v___x_612_;
goto v___jp_577_;
}
else
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_613_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_614_ = lean_byte_array_size(v___x_608_);
v___x_615_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_616_ = lean_byte_array_copy_slice(v___x_613_, v___x_595_, v___x_608_, v___x_614_, v___x_615_, v___x_597_);
v___y_578_ = v___x_616_;
goto v___jp_577_;
}
v___jp_456_:
{
lean_object* v_name_458_; lean_object* v_levelParams_459_; lean_object* v_type_460_; uint8_t v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; lean_object* v___x_468_; lean_object* v_b_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v_b_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v_b_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v_b_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v_b_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; lean_object* v___x_496_; 
v_name_458_ = lean_ctor_get(v_cv_443_, 0);
v_levelParams_459_ = lean_ctor_get(v_cv_443_, 1);
v_type_460_ = lean_ctor_get(v_cv_443_, 2);
v___x_461_ = 44;
v___x_462_ = lean_byte_array_push(v___y_457_, v___x_461_);
v___x_463_ = lean_byte_array_size(v___x_462_);
v___x_464_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_467_ = 0;
v___x_468_ = lean_byte_array_copy_slice(v___x_464_, v___x_465_, v___x_462_, v___x_463_, v___x_466_, v___x_467_);
v_b_469_ = l_LeanExport_Scan_pushNatList(v___x_468_, v_levelParams_459_);
v___x_470_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_471_ = lean_byte_array_size(v_b_469_);
v___x_472_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_473_ = lean_byte_array_copy_slice(v___x_470_, v___x_465_, v_b_469_, v___x_471_, v___x_472_, v___x_467_);
v_b_474_ = l_LeanExport_Scan_pushNat(v___x_473_, v_name_458_);
v___x_475_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__1, &l_LeanExport_Scan_pushIndType___closed__1_once, _init_l_LeanExport_Scan_pushIndType___closed__1);
v___x_476_ = lean_byte_array_size(v_b_474_);
v___x_477_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__2, &l_LeanExport_Scan_pushIndType___closed__2_once, _init_l_LeanExport_Scan_pushIndType___closed__2);
v___x_478_ = lean_byte_array_copy_slice(v___x_475_, v___x_465_, v_b_474_, v___x_476_, v___x_477_, v___x_467_);
v_b_479_ = l_LeanExport_Scan_pushNat(v___x_478_, v_numIndices_447_);
v___x_480_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__4, &l_LeanExport_Scan_pushIndType___closed__4_once, _init_l_LeanExport_Scan_pushIndType___closed__4);
v___x_481_ = lean_byte_array_size(v_b_479_);
v___x_482_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__5, &l_LeanExport_Scan_pushIndType___closed__5_once, _init_l_LeanExport_Scan_pushIndType___closed__5);
v___x_483_ = lean_byte_array_copy_slice(v___x_480_, v___x_465_, v_b_479_, v___x_481_, v___x_482_, v___x_467_);
v_b_484_ = l_LeanExport_Scan_pushNat(v___x_483_, v_numNested_448_);
v___x_485_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_486_ = lean_byte_array_size(v_b_484_);
v___x_487_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__8, &l_LeanExport_Scan_pushIndType___closed__8_once, _init_l_LeanExport_Scan_pushIndType___closed__8);
v___x_488_ = lean_byte_array_copy_slice(v___x_485_, v___x_465_, v_b_484_, v___x_486_, v___x_487_, v___x_467_);
v_b_489_ = l_LeanExport_Scan_pushNat(v___x_488_, v_numParams_449_);
v___x_490_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_491_ = lean_byte_array_size(v_b_489_);
v___x_492_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_493_ = lean_byte_array_copy_slice(v___x_490_, v___x_465_, v_b_489_, v___x_491_, v___x_492_, v___x_467_);
v___x_494_ = l_LeanExport_Scan_pushNat(v___x_493_, v_type_460_);
v___x_495_ = 125;
v___x_496_ = lean_byte_array_push(v___x_494_, v___x_495_);
return v___x_496_;
}
v___jp_497_:
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v___x_503_; lean_object* v___x_504_; 
v___x_499_ = lean_byte_array_size(v___y_498_);
v___x_500_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_501_ = lean_unsigned_to_nat(0u);
v___x_502_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_503_ = 0;
v___x_504_ = lean_byte_array_copy_slice(v___x_500_, v___x_501_, v___y_498_, v___x_499_, v___x_502_, v___x_503_);
if (v_isUnsafe_446_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_505_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_506_ = lean_byte_array_size(v___x_504_);
v___x_507_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_508_ = lean_byte_array_copy_slice(v___x_505_, v___x_501_, v___x_504_, v___x_506_, v___x_507_, v_isUnsafe_446_);
v___y_457_ = v___x_508_;
goto v___jp_456_;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_509_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_510_ = lean_byte_array_size(v___x_504_);
v___x_511_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_512_ = lean_byte_array_copy_slice(v___x_509_, v___x_501_, v___x_504_, v___x_510_, v___x_511_, v___x_503_);
v___y_457_ = v___x_512_;
goto v___jp_456_;
}
}
v___jp_513_:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; uint8_t v___x_519_; lean_object* v___x_520_; 
v___x_515_ = lean_byte_array_size(v___y_514_);
v___x_516_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__16, &l_LeanExport_Scan_pushIndType___closed__16_once, _init_l_LeanExport_Scan_pushIndType___closed__16);
v___x_517_ = lean_unsigned_to_nat(0u);
v___x_518_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__17, &l_LeanExport_Scan_pushIndType___closed__17_once, _init_l_LeanExport_Scan_pushIndType___closed__17);
v___x_519_ = 0;
v___x_520_ = lean_byte_array_copy_slice(v___x_516_, v___x_517_, v___y_514_, v___x_515_, v___x_518_, v___x_519_);
if (v_isRec_445_ == 0)
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_521_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_522_ = lean_byte_array_size(v___x_520_);
v___x_523_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_524_ = lean_byte_array_copy_slice(v___x_521_, v___x_517_, v___x_520_, v___x_522_, v___x_523_, v_isRec_445_);
v___y_498_ = v___x_524_;
goto v___jp_497_;
}
else
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_525_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_526_ = lean_byte_array_size(v___x_520_);
v___x_527_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_528_ = lean_byte_array_copy_slice(v___x_525_, v___x_517_, v___x_520_, v___x_526_, v___x_527_, v___x_519_);
v___y_498_ = v___x_528_;
goto v___jp_497_;
}
}
v___jp_529_:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v___x_535_; lean_object* v___x_536_; 
v___x_531_ = lean_byte_array_size(v___y_530_);
v___x_532_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__19, &l_LeanExport_Scan_pushIndType___closed__19_once, _init_l_LeanExport_Scan_pushIndType___closed__19);
v___x_533_ = lean_unsigned_to_nat(0u);
v___x_534_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__20, &l_LeanExport_Scan_pushIndType___closed__20_once, _init_l_LeanExport_Scan_pushIndType___closed__20);
v___x_535_ = 0;
v___x_536_ = lean_byte_array_copy_slice(v___x_532_, v___x_533_, v___y_530_, v___x_531_, v___x_534_, v___x_535_);
if (v_isK_452_ == 0)
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_537_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_538_ = lean_byte_array_size(v___x_536_);
v___x_539_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_540_ = lean_byte_array_copy_slice(v___x_537_, v___x_533_, v___x_536_, v___x_538_, v___x_539_, v_isK_452_);
v___y_514_ = v___x_540_;
goto v___jp_513_;
}
else
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_541_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_542_ = lean_byte_array_size(v___x_536_);
v___x_543_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_544_ = lean_byte_array_copy_slice(v___x_541_, v___x_533_, v___x_536_, v___x_542_, v___x_543_, v___x_535_);
v___y_514_ = v___x_544_;
goto v___jp_513_;
}
}
v___jp_545_:
{
lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; uint8_t v___x_551_; lean_object* v___x_552_; 
v___x_547_ = lean_byte_array_size(v___y_546_);
v___x_548_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__22, &l_LeanExport_Scan_pushIndType___closed__22_once, _init_l_LeanExport_Scan_pushIndType___closed__22);
v___x_549_ = lean_unsigned_to_nat(0u);
v___x_550_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__23, &l_LeanExport_Scan_pushIndType___closed__23_once, _init_l_LeanExport_Scan_pushIndType___closed__23);
v___x_551_ = 0;
v___x_552_ = lean_byte_array_copy_slice(v___x_548_, v___x_549_, v___y_546_, v___x_547_, v___x_550_, v___x_551_);
if (v_isImpredicative_451_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_553_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_554_ = lean_byte_array_size(v___x_552_);
v___x_555_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_556_ = lean_byte_array_copy_slice(v___x_553_, v___x_549_, v___x_552_, v___x_554_, v___x_555_, v_isImpredicative_451_);
v___y_530_ = v___x_556_;
goto v___jp_529_;
}
else
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_557_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_558_ = lean_byte_array_size(v___x_552_);
v___x_559_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_560_ = lean_byte_array_copy_slice(v___x_557_, v___x_549_, v___x_552_, v___x_558_, v___x_559_, v___x_551_);
v___y_530_ = v___x_560_;
goto v___jp_529_;
}
}
v___jp_561_:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; uint8_t v___x_567_; lean_object* v___x_568_; 
v___x_563_ = lean_byte_array_size(v___y_562_);
v___x_564_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__25, &l_LeanExport_Scan_pushIndType___closed__25_once, _init_l_LeanExport_Scan_pushIndType___closed__25);
v___x_565_ = lean_unsigned_to_nat(0u);
v___x_566_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__26, &l_LeanExport_Scan_pushIndType___closed__26_once, _init_l_LeanExport_Scan_pushIndType___closed__26);
v___x_567_ = 0;
v___x_568_ = lean_byte_array_copy_slice(v___x_564_, v___x_565_, v___y_562_, v___x_563_, v___x_566_, v___x_567_);
if (v_hasProjections_453_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_569_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_570_ = lean_byte_array_size(v___x_568_);
v___x_571_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_572_ = lean_byte_array_copy_slice(v___x_569_, v___x_565_, v___x_568_, v___x_570_, v___x_571_, v_hasProjections_453_);
v___y_546_ = v___x_572_;
goto v___jp_545_;
}
else
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_573_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_574_ = lean_byte_array_size(v___x_568_);
v___x_575_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_576_ = lean_byte_array_copy_slice(v___x_573_, v___x_565_, v___x_568_, v___x_574_, v___x_575_, v___x_567_);
v___y_546_ = v___x_576_;
goto v___jp_545_;
}
}
v___jp_577_:
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; lean_object* v___x_584_; 
v___x_579_ = lean_byte_array_size(v___y_578_);
v___x_580_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__28, &l_LeanExport_Scan_pushIndType___closed__28_once, _init_l_LeanExport_Scan_pushIndType___closed__28);
v___x_581_ = lean_unsigned_to_nat(0u);
v___x_582_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__29, &l_LeanExport_Scan_pushIndType___closed__29_once, _init_l_LeanExport_Scan_pushIndType___closed__29);
v___x_583_ = 0;
v___x_584_ = lean_byte_array_copy_slice(v___x_580_, v___x_581_, v___y_578_, v___x_579_, v___x_582_, v___x_583_);
if (v_hasLargeElim_455_ == 0)
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_585_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_586_ = lean_byte_array_size(v___x_584_);
v___x_587_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_588_ = lean_byte_array_copy_slice(v___x_585_, v___x_581_, v___x_584_, v___x_586_, v___x_587_, v_hasLargeElim_455_);
v___y_562_ = v___x_588_;
goto v___jp_561_;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_589_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_590_ = lean_byte_array_size(v___x_584_);
v___x_591_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_592_ = lean_byte_array_copy_slice(v___x_589_, v___x_581_, v___x_584_, v___x_590_, v___x_591_, v___x_583_);
v___y_562_ = v___x_592_;
goto v___jp_561_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndType___boxed(lean_object* v_b_617_, lean_object* v_t_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_LeanExport_Scan_pushIndType(v_b_617_, v_t_618_);
lean_dec_ref(v_t_618_);
return v_res_619_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__1(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = ((lean_object*)(l_LeanExport_Scan_pushIndCtor___closed__0));
v___x_622_ = lean_string_to_utf8(v___x_621_);
return v___x_622_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__2(void){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_623_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__1, &l_LeanExport_Scan_pushIndCtor___closed__1_once, _init_l_LeanExport_Scan_pushIndCtor___closed__1);
v___x_624_ = lean_byte_array_size(v___x_623_);
return v___x_624_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__4(void){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = ((lean_object*)(l_LeanExport_Scan_pushIndCtor___closed__3));
v___x_627_ = lean_string_to_utf8(v___x_626_);
return v___x_627_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__5(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__4, &l_LeanExport_Scan_pushIndCtor___closed__4_once, _init_l_LeanExport_Scan_pushIndCtor___closed__4);
v___x_629_ = lean_byte_array_size(v___x_628_);
return v___x_629_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__7(void){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = ((lean_object*)(l_LeanExport_Scan_pushIndCtor___closed__6));
v___x_632_ = lean_string_to_utf8(v___x_631_);
return v___x_632_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__8(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__7, &l_LeanExport_Scan_pushIndCtor___closed__7_once, _init_l_LeanExport_Scan_pushIndCtor___closed__7);
v___x_634_ = lean_byte_array_size(v___x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndCtor(lean_object* v_b_635_, lean_object* v_c_636_){
_start:
{
lean_object* v_cv_637_; uint8_t v_isUnsafe_638_; lean_object* v_numFields_639_; lean_object* v_numParams_640_; lean_object* v_cidx_641_; lean_object* v_induct_642_; lean_object* v___y_644_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v___x_683_; lean_object* v___x_684_; lean_object* v_b_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v_b_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v_cv_637_ = lean_ctor_get(v_c_636_, 0);
v_isUnsafe_638_ = lean_ctor_get_uint8(v_c_636_, sizeof(void*)*5);
v_numFields_639_ = lean_ctor_get(v_c_636_, 1);
v_numParams_640_ = lean_ctor_get(v_c_636_, 2);
v_cidx_641_ = lean_ctor_get(v_c_636_, 3);
v_induct_642_ = lean_ctor_get(v_c_636_, 4);
v___x_679_ = lean_byte_array_size(v_b_635_);
v___x_680_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__4, &l_LeanExport_Scan_pushIndCtor___closed__4_once, _init_l_LeanExport_Scan_pushIndCtor___closed__4);
v___x_681_ = lean_unsigned_to_nat(0u);
v___x_682_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__5, &l_LeanExport_Scan_pushIndCtor___closed__5_once, _init_l_LeanExport_Scan_pushIndCtor___closed__5);
v___x_683_ = 0;
v___x_684_ = lean_byte_array_copy_slice(v___x_680_, v___x_681_, v_b_635_, v___x_679_, v___x_682_, v___x_683_);
v_b_685_ = l_LeanExport_Scan_pushNat(v___x_684_, v_cidx_641_);
v___x_686_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__7, &l_LeanExport_Scan_pushIndCtor___closed__7_once, _init_l_LeanExport_Scan_pushIndCtor___closed__7);
v___x_687_ = lean_byte_array_size(v_b_685_);
v___x_688_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__8, &l_LeanExport_Scan_pushIndCtor___closed__8_once, _init_l_LeanExport_Scan_pushIndCtor___closed__8);
v___x_689_ = lean_byte_array_copy_slice(v___x_686_, v___x_681_, v_b_685_, v___x_687_, v___x_688_, v___x_683_);
v_b_690_ = l_LeanExport_Scan_pushNat(v___x_689_, v_induct_642_);
v___x_691_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_692_ = lean_byte_array_size(v_b_690_);
v___x_693_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_694_ = lean_byte_array_copy_slice(v___x_691_, v___x_681_, v_b_690_, v___x_692_, v___x_693_, v___x_683_);
if (v_isUnsafe_638_ == 0)
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_695_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_696_ = lean_byte_array_size(v___x_694_);
v___x_697_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_698_ = lean_byte_array_copy_slice(v___x_695_, v___x_681_, v___x_694_, v___x_696_, v___x_697_, v_isUnsafe_638_);
v___y_644_ = v___x_698_;
goto v___jp_643_;
}
else
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_699_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_700_ = lean_byte_array_size(v___x_694_);
v___x_701_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_702_ = lean_byte_array_copy_slice(v___x_699_, v___x_681_, v___x_694_, v___x_700_, v___x_701_, v___x_683_);
v___y_644_ = v___x_702_;
goto v___jp_643_;
}
v___jp_643_:
{
lean_object* v_name_645_; lean_object* v_levelParams_646_; lean_object* v_type_647_; uint8_t v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; uint8_t v___x_654_; lean_object* v___x_655_; lean_object* v_b_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v_b_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v_b_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v_b_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; lean_object* v___x_678_; 
v_name_645_ = lean_ctor_get(v_cv_637_, 0);
v_levelParams_646_ = lean_ctor_get(v_cv_637_, 1);
v_type_647_ = lean_ctor_get(v_cv_637_, 2);
v___x_648_ = 44;
v___x_649_ = lean_byte_array_push(v___y_644_, v___x_648_);
v___x_650_ = lean_byte_array_size(v___x_649_);
v___x_651_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_652_ = lean_unsigned_to_nat(0u);
v___x_653_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_654_ = 0;
v___x_655_ = lean_byte_array_copy_slice(v___x_651_, v___x_652_, v___x_649_, v___x_650_, v___x_653_, v___x_654_);
v_b_656_ = l_LeanExport_Scan_pushNatList(v___x_655_, v_levelParams_646_);
v___x_657_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_658_ = lean_byte_array_size(v_b_656_);
v___x_659_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_660_ = lean_byte_array_copy_slice(v___x_657_, v___x_652_, v_b_656_, v___x_658_, v___x_659_, v___x_654_);
v_b_661_ = l_LeanExport_Scan_pushNat(v___x_660_, v_name_645_);
v___x_662_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__1, &l_LeanExport_Scan_pushIndCtor___closed__1_once, _init_l_LeanExport_Scan_pushIndCtor___closed__1);
v___x_663_ = lean_byte_array_size(v_b_661_);
v___x_664_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__2, &l_LeanExport_Scan_pushIndCtor___closed__2_once, _init_l_LeanExport_Scan_pushIndCtor___closed__2);
v___x_665_ = lean_byte_array_copy_slice(v___x_662_, v___x_652_, v_b_661_, v___x_663_, v___x_664_, v___x_654_);
v_b_666_ = l_LeanExport_Scan_pushNat(v___x_665_, v_numFields_639_);
v___x_667_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_668_ = lean_byte_array_size(v_b_666_);
v___x_669_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__8, &l_LeanExport_Scan_pushIndType___closed__8_once, _init_l_LeanExport_Scan_pushIndType___closed__8);
v___x_670_ = lean_byte_array_copy_slice(v___x_667_, v___x_652_, v_b_666_, v___x_668_, v___x_669_, v___x_654_);
v_b_671_ = l_LeanExport_Scan_pushNat(v___x_670_, v_numParams_640_);
v___x_672_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_673_ = lean_byte_array_size(v_b_671_);
v___x_674_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_675_ = lean_byte_array_copy_slice(v___x_672_, v___x_652_, v_b_671_, v___x_673_, v___x_674_, v___x_654_);
v___x_676_ = l_LeanExport_Scan_pushNat(v___x_675_, v_type_647_);
v___x_677_ = 125;
v___x_678_ = lean_byte_array_push(v___x_676_, v___x_677_);
return v___x_678_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndCtor___boxed(lean_object* v_b_703_, lean_object* v_c_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l_LeanExport_Scan_pushIndCtor(v_b_703_, v_c_704_);
lean_dec_ref(v_c_704_);
return v_res_705_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__1(void){
_start:
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__0));
v___x_708_ = lean_string_to_utf8(v___x_707_);
return v___x_708_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__2(void){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__1, &l_LeanExport_Scan_pushIndRec___closed__1_once, _init_l_LeanExport_Scan_pushIndRec___closed__1);
v___x_710_ = lean_byte_array_size(v___x_709_);
return v___x_710_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__4(void){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_712_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__3));
v___x_713_ = lean_string_to_utf8(v___x_712_);
return v___x_713_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__5(void){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_714_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__4, &l_LeanExport_Scan_pushIndRec___closed__4_once, _init_l_LeanExport_Scan_pushIndRec___closed__4);
v___x_715_ = lean_byte_array_size(v___x_714_);
return v___x_715_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__7(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__6));
v___x_718_ = lean_string_to_utf8(v___x_717_);
return v___x_718_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__8(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__7, &l_LeanExport_Scan_pushIndRec___closed__7_once, _init_l_LeanExport_Scan_pushIndRec___closed__7);
v___x_720_ = lean_byte_array_size(v___x_719_);
return v___x_720_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__10(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__9));
v___x_723_ = lean_string_to_utf8(v___x_722_);
return v___x_723_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__11(void){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_724_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__10, &l_LeanExport_Scan_pushIndRec___closed__10_once, _init_l_LeanExport_Scan_pushIndRec___closed__10);
v___x_725_ = lean_byte_array_size(v___x_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndRec(lean_object* v_b_726_, lean_object* v_r_727_){
_start:
{
lean_object* v_cv_728_; uint8_t v_isUnsafe_729_; uint8_t v_k_730_; lean_object* v_numIndices_731_; lean_object* v_numMinors_732_; lean_object* v_numMotives_733_; lean_object* v_numParams_734_; lean_object* v_rules_735_; lean_object* v_all_736_; lean_object* v___y_738_; lean_object* v___y_789_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; uint8_t v___x_808_; lean_object* v___x_809_; lean_object* v_b_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; 
v_cv_728_ = lean_ctor_get(v_r_727_, 0);
v_isUnsafe_729_ = lean_ctor_get_uint8(v_r_727_, sizeof(void*)*7);
v_k_730_ = lean_ctor_get_uint8(v_r_727_, sizeof(void*)*7 + 1);
v_numIndices_731_ = lean_ctor_get(v_r_727_, 1);
v_numMinors_732_ = lean_ctor_get(v_r_727_, 2);
v_numMotives_733_ = lean_ctor_get(v_r_727_, 3);
v_numParams_734_ = lean_ctor_get(v_r_727_, 4);
v_rules_735_ = lean_ctor_get(v_r_727_, 5);
v_all_736_ = lean_ctor_get(v_r_727_, 6);
v___x_804_ = lean_byte_array_size(v_b_726_);
v___x_805_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__31, &l_LeanExport_Scan_pushIndType___closed__31_once, _init_l_LeanExport_Scan_pushIndType___closed__31);
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__32, &l_LeanExport_Scan_pushIndType___closed__32_once, _init_l_LeanExport_Scan_pushIndType___closed__32);
v___x_808_ = 0;
v___x_809_ = lean_byte_array_copy_slice(v___x_805_, v___x_806_, v_b_726_, v___x_804_, v___x_807_, v___x_808_);
v_b_810_ = l_LeanExport_Scan_pushNatList(v___x_809_, v_all_736_);
v___x_811_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_812_ = lean_byte_array_size(v_b_810_);
v___x_813_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_814_ = lean_byte_array_copy_slice(v___x_811_, v___x_806_, v_b_810_, v___x_812_, v___x_813_, v___x_808_);
if (v_isUnsafe_729_ == 0)
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_815_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_816_ = lean_byte_array_size(v___x_814_);
v___x_817_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_818_ = lean_byte_array_copy_slice(v___x_815_, v___x_806_, v___x_814_, v___x_816_, v___x_817_, v_isUnsafe_729_);
v___y_789_ = v___x_818_;
goto v___jp_788_;
}
else
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_819_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_820_ = lean_byte_array_size(v___x_814_);
v___x_821_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_822_ = lean_byte_array_copy_slice(v___x_819_, v___x_806_, v___x_814_, v___x_820_, v___x_821_, v___x_808_);
v___y_789_ = v___x_822_;
goto v___jp_788_;
}
v___jp_737_:
{
lean_object* v_name_739_; lean_object* v_levelParams_740_; lean_object* v_type_741_; uint8_t v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; uint8_t v___x_748_; lean_object* v___x_749_; lean_object* v_b_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v_b_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v_b_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v_b_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v_b_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v_b_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v_b_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; lean_object* v___x_787_; 
v_name_739_ = lean_ctor_get(v_cv_728_, 0);
v_levelParams_740_ = lean_ctor_get(v_cv_728_, 1);
v_type_741_ = lean_ctor_get(v_cv_728_, 2);
v___x_742_ = 44;
v___x_743_ = lean_byte_array_push(v___y_738_, v___x_742_);
v___x_744_ = lean_byte_array_size(v___x_743_);
v___x_745_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_746_ = lean_unsigned_to_nat(0u);
v___x_747_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_748_ = 0;
v___x_749_ = lean_byte_array_copy_slice(v___x_745_, v___x_746_, v___x_743_, v___x_744_, v___x_747_, v___x_748_);
v_b_750_ = l_LeanExport_Scan_pushNatList(v___x_749_, v_levelParams_740_);
v___x_751_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_752_ = lean_byte_array_size(v_b_750_);
v___x_753_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_754_ = lean_byte_array_copy_slice(v___x_751_, v___x_746_, v_b_750_, v___x_752_, v___x_753_, v___x_748_);
v_b_755_ = l_LeanExport_Scan_pushNat(v___x_754_, v_name_739_);
v___x_756_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__1, &l_LeanExport_Scan_pushIndType___closed__1_once, _init_l_LeanExport_Scan_pushIndType___closed__1);
v___x_757_ = lean_byte_array_size(v_b_755_);
v___x_758_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__2, &l_LeanExport_Scan_pushIndType___closed__2_once, _init_l_LeanExport_Scan_pushIndType___closed__2);
v___x_759_ = lean_byte_array_copy_slice(v___x_756_, v___x_746_, v_b_755_, v___x_757_, v___x_758_, v___x_748_);
v_b_760_ = l_LeanExport_Scan_pushNat(v___x_759_, v_numIndices_731_);
v___x_761_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__1, &l_LeanExport_Scan_pushIndRec___closed__1_once, _init_l_LeanExport_Scan_pushIndRec___closed__1);
v___x_762_ = lean_byte_array_size(v_b_760_);
v___x_763_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__2, &l_LeanExport_Scan_pushIndRec___closed__2_once, _init_l_LeanExport_Scan_pushIndRec___closed__2);
v___x_764_ = lean_byte_array_copy_slice(v___x_761_, v___x_746_, v_b_760_, v___x_762_, v___x_763_, v___x_748_);
v_b_765_ = l_LeanExport_Scan_pushNat(v___x_764_, v_numMinors_732_);
v___x_766_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__4, &l_LeanExport_Scan_pushIndRec___closed__4_once, _init_l_LeanExport_Scan_pushIndRec___closed__4);
v___x_767_ = lean_byte_array_size(v_b_765_);
v___x_768_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__5, &l_LeanExport_Scan_pushIndRec___closed__5_once, _init_l_LeanExport_Scan_pushIndRec___closed__5);
v___x_769_ = lean_byte_array_copy_slice(v___x_766_, v___x_746_, v_b_765_, v___x_767_, v___x_768_, v___x_748_);
v_b_770_ = l_LeanExport_Scan_pushNat(v___x_769_, v_numMotives_733_);
v___x_771_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_772_ = lean_byte_array_size(v_b_770_);
v___x_773_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__8, &l_LeanExport_Scan_pushIndType___closed__8_once, _init_l_LeanExport_Scan_pushIndType___closed__8);
v___x_774_ = lean_byte_array_copy_slice(v___x_771_, v___x_746_, v_b_770_, v___x_772_, v___x_773_, v___x_748_);
v_b_775_ = l_LeanExport_Scan_pushNat(v___x_774_, v_numParams_734_);
v___x_776_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__7, &l_LeanExport_Scan_pushIndRec___closed__7_once, _init_l_LeanExport_Scan_pushIndRec___closed__7);
v___x_777_ = lean_byte_array_size(v_b_775_);
v___x_778_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__8, &l_LeanExport_Scan_pushIndRec___closed__8_once, _init_l_LeanExport_Scan_pushIndRec___closed__8);
v___x_779_ = lean_byte_array_copy_slice(v___x_776_, v___x_746_, v_b_775_, v___x_777_, v___x_778_, v___x_748_);
v_b_780_ = l_LeanExport_Scan_pushRules(v___x_779_, v_rules_735_);
v___x_781_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_782_ = lean_byte_array_size(v_b_780_);
v___x_783_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_784_ = lean_byte_array_copy_slice(v___x_781_, v___x_746_, v_b_780_, v___x_782_, v___x_783_, v___x_748_);
v___x_785_ = l_LeanExport_Scan_pushNat(v___x_784_, v_type_741_);
v___x_786_ = 125;
v___x_787_ = lean_byte_array_push(v___x_785_, v___x_786_);
return v___x_787_;
}
v___jp_788_:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; uint8_t v___x_794_; lean_object* v___x_795_; 
v___x_790_ = lean_byte_array_size(v___y_789_);
v___x_791_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__10, &l_LeanExport_Scan_pushIndRec___closed__10_once, _init_l_LeanExport_Scan_pushIndRec___closed__10);
v___x_792_ = lean_unsigned_to_nat(0u);
v___x_793_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__11, &l_LeanExport_Scan_pushIndRec___closed__11_once, _init_l_LeanExport_Scan_pushIndRec___closed__11);
v___x_794_ = 0;
v___x_795_ = lean_byte_array_copy_slice(v___x_791_, v___x_792_, v___y_789_, v___x_790_, v___x_793_, v___x_794_);
if (v_k_730_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_796_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_797_ = lean_byte_array_size(v___x_795_);
v___x_798_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_799_ = lean_byte_array_copy_slice(v___x_796_, v___x_792_, v___x_795_, v___x_797_, v___x_798_, v_k_730_);
v___y_738_ = v___x_799_;
goto v___jp_737_;
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_800_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_801_ = lean_byte_array_size(v___x_795_);
v___x_802_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_803_ = lean_byte_array_copy_slice(v___x_800_, v___x_792_, v___x_795_, v___x_801_, v___x_802_, v___x_794_);
v___y_738_ = v___x_803_;
goto v___jp_737_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndRec___boxed(lean_object* v_b_823_, lean_object* v_r_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_LeanExport_Scan_pushIndRec(v_b_823_, v_r_824_);
lean_dec_ref(v_r_824_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(lean_object* v_f_826_, lean_object* v_b_827_, lean_object* v_a_828_){
_start:
{
if (lean_obj_tag(v_a_828_) == 0)
{
lean_dec_ref(v_f_826_);
return v_b_827_;
}
else
{
lean_object* v_head_829_; lean_object* v_tail_830_; uint8_t v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v_head_829_ = lean_ctor_get(v_a_828_, 0);
lean_inc(v_head_829_);
v_tail_830_ = lean_ctor_get(v_a_828_, 1);
lean_inc(v_tail_830_);
lean_dec_ref_known(v_a_828_, 2);
v___x_831_ = 44;
v___x_832_ = lean_byte_array_push(v_b_827_, v___x_831_);
lean_inc_ref(v_f_826_);
v___x_833_ = lean_apply_2(v_f_826_, v___x_832_, v_head_829_);
v_b_827_ = v___x_833_;
v_a_828_ = v_tail_830_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go(lean_object* v_00_u03b1_835_, lean_object* v_f_836_, lean_object* v_b_837_, lean_object* v_a_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v_f_836_, v_b_837_, v_a_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___redArg(lean_object* v_f_840_, lean_object* v_b_841_, lean_object* v_x_842_){
_start:
{
if (lean_obj_tag(v_x_842_) == 0)
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; lean_object* v___x_848_; 
lean_dec_ref(v_f_840_);
v___x_843_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_844_ = lean_unsigned_to_nat(0u);
v___x_845_ = lean_byte_array_size(v_b_841_);
v___x_846_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_847_ = 0;
v___x_848_ = lean_byte_array_copy_slice(v___x_843_, v___x_844_, v_b_841_, v___x_845_, v___x_846_, v___x_847_);
return v___x_848_;
}
else
{
lean_object* v_head_849_; lean_object* v_tail_850_; uint8_t v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; lean_object* v___x_856_; 
v_head_849_ = lean_ctor_get(v_x_842_, 0);
lean_inc(v_head_849_);
v_tail_850_ = lean_ctor_get(v_x_842_, 1);
lean_inc(v_tail_850_);
lean_dec_ref_known(v_x_842_, 2);
v___x_851_ = 91;
v___x_852_ = lean_byte_array_push(v_b_841_, v___x_851_);
lean_inc_ref(v_f_840_);
v___x_853_ = lean_apply_2(v_f_840_, v___x_852_, v_head_849_);
v___x_854_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v_f_840_, v___x_853_, v_tail_850_);
v___x_855_ = 93;
v___x_856_ = lean_byte_array_push(v___x_854_, v___x_855_);
return v___x_856_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith(lean_object* v_00_u03b1_857_, lean_object* v_f_858_, lean_object* v_b_859_, lean_object* v_x_860_){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = l_LeanExport_Scan_pushListWith___redArg(v_f_858_, v_b_859_, v_x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0(lean_object* v_b_863_, lean_object* v_x_864_){
_start:
{
if (lean_obj_tag(v_x_864_) == 0)
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; uint8_t v___x_869_; lean_object* v___x_870_; 
v___x_865_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_866_ = lean_unsigned_to_nat(0u);
v___x_867_ = lean_byte_array_size(v_b_863_);
v___x_868_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_869_ = 0;
v___x_870_ = lean_byte_array_copy_slice(v___x_865_, v___x_866_, v_b_863_, v___x_867_, v___x_868_, v___x_869_);
return v___x_870_;
}
else
{
lean_object* v_head_871_; lean_object* v_tail_872_; lean_object* v___x_873_; uint8_t v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; lean_object* v___x_879_; 
v_head_871_ = lean_ctor_get(v_x_864_, 0);
lean_inc(v_head_871_);
v_tail_872_ = lean_ctor_get(v_x_864_, 1);
lean_inc(v_tail_872_);
lean_dec_ref_known(v_x_864_, 2);
v___x_873_ = ((lean_object*)(l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0___closed__0));
v___x_874_ = 91;
v___x_875_ = lean_byte_array_push(v_b_863_, v___x_874_);
v___x_876_ = l_LeanExport_Scan_pushIndCtor(v___x_875_, v_head_871_);
lean_dec(v_head_871_);
v___x_877_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v___x_873_, v___x_876_, v_tail_872_);
v___x_878_ = 93;
v___x_879_ = lean_byte_array_push(v___x_877_, v___x_878_);
return v___x_879_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1(lean_object* v_b_881_, lean_object* v_x_882_){
_start:
{
if (lean_obj_tag(v_x_882_) == 0)
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; lean_object* v___x_888_; 
v___x_883_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_884_ = lean_unsigned_to_nat(0u);
v___x_885_ = lean_byte_array_size(v_b_881_);
v___x_886_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_887_ = 0;
v___x_888_ = lean_byte_array_copy_slice(v___x_883_, v___x_884_, v_b_881_, v___x_885_, v___x_886_, v___x_887_);
return v___x_888_;
}
else
{
lean_object* v_head_889_; lean_object* v_tail_890_; lean_object* v___x_891_; uint8_t v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; uint8_t v___x_896_; lean_object* v___x_897_; 
v_head_889_ = lean_ctor_get(v_x_882_, 0);
lean_inc(v_head_889_);
v_tail_890_ = lean_ctor_get(v_x_882_, 1);
lean_inc(v_tail_890_);
lean_dec_ref_known(v_x_882_, 2);
v___x_891_ = ((lean_object*)(l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1___closed__0));
v___x_892_ = 91;
v___x_893_ = lean_byte_array_push(v_b_881_, v___x_892_);
v___x_894_ = l_LeanExport_Scan_pushIndRec(v___x_893_, v_head_889_);
lean_dec(v_head_889_);
v___x_895_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v___x_891_, v___x_894_, v_tail_890_);
v___x_896_ = 93;
v___x_897_ = lean_byte_array_push(v___x_895_, v___x_896_);
return v___x_897_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2(lean_object* v_b_899_, lean_object* v_x_900_){
_start:
{
if (lean_obj_tag(v_x_900_) == 0)
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; uint8_t v___x_905_; lean_object* v___x_906_; 
v___x_901_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_902_ = lean_unsigned_to_nat(0u);
v___x_903_ = lean_byte_array_size(v_b_899_);
v___x_904_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_905_ = 0;
v___x_906_ = lean_byte_array_copy_slice(v___x_901_, v___x_902_, v_b_899_, v___x_903_, v___x_904_, v___x_905_);
return v___x_906_;
}
else
{
lean_object* v_head_907_; lean_object* v_tail_908_; lean_object* v___x_909_; uint8_t v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v___x_914_; lean_object* v___x_915_; 
v_head_907_ = lean_ctor_get(v_x_900_, 0);
lean_inc(v_head_907_);
v_tail_908_ = lean_ctor_get(v_x_900_, 1);
lean_inc(v_tail_908_);
lean_dec_ref_known(v_x_900_, 2);
v___x_909_ = ((lean_object*)(l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2___closed__0));
v___x_910_ = 91;
v___x_911_ = lean_byte_array_push(v_b_899_, v___x_910_);
v___x_912_ = l_LeanExport_Scan_pushIndType(v___x_911_, v_head_907_);
lean_dec(v_head_907_);
v___x_913_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v___x_909_, v___x_912_, v_tail_908_);
v___x_914_ = 93;
v___x_915_ = lean_byte_array_push(v___x_913_, v___x_914_);
return v___x_915_;
}
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__1(void){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__0));
v___x_918_ = lean_string_to_utf8(v___x_917_);
return v___x_918_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__2(void){
_start:
{
lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_919_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__1, &l_LeanExport_Scan_pushDecl___closed__1_once, _init_l_LeanExport_Scan_pushDecl___closed__1);
v___x_920_ = lean_byte_array_size(v___x_919_);
return v___x_920_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__4(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__3));
v___x_923_ = lean_string_to_utf8(v___x_922_);
return v___x_923_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__5(void){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__4, &l_LeanExport_Scan_pushDecl___closed__4_once, _init_l_LeanExport_Scan_pushDecl___closed__4);
v___x_925_ = lean_byte_array_size(v___x_924_);
return v___x_925_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__7(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__6));
v___x_928_ = lean_string_to_utf8(v___x_927_);
return v___x_928_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__8(void){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__7, &l_LeanExport_Scan_pushDecl___closed__7_once, _init_l_LeanExport_Scan_pushDecl___closed__7);
v___x_930_ = lean_byte_array_size(v___x_929_);
return v___x_930_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__10(void){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__9));
v___x_933_ = lean_string_to_utf8(v___x_932_);
return v___x_933_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__11(void){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__10, &l_LeanExport_Scan_pushDecl___closed__10_once, _init_l_LeanExport_Scan_pushDecl___closed__10);
v___x_935_ = lean_byte_array_size(v___x_934_);
return v___x_935_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__13(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__12));
v___x_938_ = lean_string_to_utf8(v___x_937_);
return v___x_938_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__14(void){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_940_ = lean_byte_array_size(v___x_939_);
return v___x_940_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__16(void){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__15));
v___x_943_ = lean_string_to_utf8(v___x_942_);
return v___x_943_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__17(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_944_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__16, &l_LeanExport_Scan_pushDecl___closed__16_once, _init_l_LeanExport_Scan_pushDecl___closed__16);
v___x_945_ = lean_byte_array_size(v___x_944_);
return v___x_945_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__19(void){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__18));
v___x_948_ = lean_string_to_utf8(v___x_947_);
return v___x_948_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__20(void){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_949_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__19, &l_LeanExport_Scan_pushDecl___closed__19_once, _init_l_LeanExport_Scan_pushDecl___closed__19);
v___x_950_ = lean_byte_array_size(v___x_949_);
return v___x_950_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__22(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__21));
v___x_953_ = lean_string_to_utf8(v___x_952_);
return v___x_953_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__23(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__22, &l_LeanExport_Scan_pushDecl___closed__22_once, _init_l_LeanExport_Scan_pushDecl___closed__22);
v___x_955_ = lean_byte_array_size(v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__25(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__24));
v___x_958_ = lean_string_to_utf8(v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__26(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__25, &l_LeanExport_Scan_pushDecl___closed__25_once, _init_l_LeanExport_Scan_pushDecl___closed__25);
v___x_960_ = lean_byte_array_size(v___x_959_);
return v___x_960_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__28(void){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__27));
v___x_963_ = lean_string_to_utf8(v___x_962_);
return v___x_963_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__29(void){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__28, &l_LeanExport_Scan_pushDecl___closed__28_once, _init_l_LeanExport_Scan_pushDecl___closed__28);
v___x_965_ = lean_byte_array_size(v___x_964_);
return v___x_965_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__31(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__30));
v___x_968_ = lean_string_to_utf8(v___x_967_);
return v___x_968_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__32(void){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_969_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__31, &l_LeanExport_Scan_pushDecl___closed__31_once, _init_l_LeanExport_Scan_pushDecl___closed__31);
v___x_970_ = lean_byte_array_size(v___x_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDecl(lean_object* v_b_971_, lean_object* v_x_972_){
_start:
{
switch(lean_obj_tag(v_x_972_))
{
case 0:
{
lean_object* v_cv_973_; uint8_t v_isUnsafe_974_; lean_object* v___y_976_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; lean_object* v___x_1006_; 
v_cv_973_ = lean_ctor_get(v_x_972_, 0);
lean_inc_ref(v_cv_973_);
v_isUnsafe_974_ = lean_ctor_get_uint8(v_x_972_, sizeof(void*)*1);
lean_dec_ref_known(v_x_972_, 1);
v___x_1001_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__1, &l_LeanExport_Scan_pushDecl___closed__1_once, _init_l_LeanExport_Scan_pushDecl___closed__1);
v___x_1002_ = lean_unsigned_to_nat(0u);
v___x_1003_ = lean_byte_array_size(v_b_971_);
v___x_1004_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__2, &l_LeanExport_Scan_pushDecl___closed__2_once, _init_l_LeanExport_Scan_pushDecl___closed__2);
v___x_1005_ = 0;
v___x_1006_ = lean_byte_array_copy_slice(v___x_1001_, v___x_1002_, v_b_971_, v___x_1003_, v___x_1004_, v___x_1005_);
if (v_isUnsafe_974_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1007_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_1008_ = lean_byte_array_size(v___x_1006_);
v___x_1009_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_1010_ = lean_byte_array_copy_slice(v___x_1007_, v___x_1002_, v___x_1006_, v___x_1008_, v___x_1009_, v_isUnsafe_974_);
v___y_976_ = v___x_1010_;
goto v___jp_975_;
}
else
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1011_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_1012_ = lean_byte_array_size(v___x_1006_);
v___x_1013_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_1014_ = lean_byte_array_copy_slice(v___x_1011_, v___x_1002_, v___x_1006_, v___x_1012_, v___x_1013_, v___x_1005_);
v___y_976_ = v___x_1014_;
goto v___jp_975_;
}
v___jp_975_:
{
lean_object* v_name_977_; lean_object* v_levelParams_978_; lean_object* v_type_979_; uint8_t v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; uint8_t v___x_986_; lean_object* v___x_987_; lean_object* v_b_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v_b_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; uint8_t v___x_999_; lean_object* v___x_1000_; 
v_name_977_ = lean_ctor_get(v_cv_973_, 0);
lean_inc(v_name_977_);
v_levelParams_978_ = lean_ctor_get(v_cv_973_, 1);
lean_inc(v_levelParams_978_);
v_type_979_ = lean_ctor_get(v_cv_973_, 2);
lean_inc(v_type_979_);
lean_dec_ref(v_cv_973_);
v___x_980_ = 44;
v___x_981_ = lean_byte_array_push(v___y_976_, v___x_980_);
v___x_982_ = lean_byte_array_size(v___x_981_);
v___x_983_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_984_ = lean_unsigned_to_nat(0u);
v___x_985_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_986_ = 0;
v___x_987_ = lean_byte_array_copy_slice(v___x_983_, v___x_984_, v___x_981_, v___x_982_, v___x_985_, v___x_986_);
v_b_988_ = l_LeanExport_Scan_pushNatList(v___x_987_, v_levelParams_978_);
lean_dec(v_levelParams_978_);
v___x_989_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_990_ = lean_byte_array_size(v_b_988_);
v___x_991_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_992_ = lean_byte_array_copy_slice(v___x_989_, v___x_984_, v_b_988_, v___x_990_, v___x_991_, v___x_986_);
v_b_993_ = l_LeanExport_Scan_pushNat(v___x_992_, v_name_977_);
lean_dec(v_name_977_);
v___x_994_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_995_ = lean_byte_array_size(v_b_993_);
v___x_996_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_997_ = lean_byte_array_copy_slice(v___x_994_, v___x_984_, v_b_993_, v___x_995_, v___x_996_, v___x_986_);
v___x_998_ = l_LeanExport_Scan_pushNat(v___x_997_, v_type_979_);
lean_dec(v_type_979_);
v___x_999_ = 125;
v___x_1000_ = lean_byte_array_push(v___x_998_, v___x_999_);
return v___x_1000_;
}
}
case 1:
{
lean_object* v_cv_1015_; lean_object* v_value_1016_; lean_object* v_hints_1017_; lean_object* v_safety_1018_; lean_object* v_all_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; uint8_t v___x_1024_; lean_object* v___x_1025_; lean_object* v_b_1026_; lean_object* v___x_1027_; lean_object* v_name_1028_; lean_object* v_levelParams_1029_; lean_object* v_type_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v_b_1034_; uint8_t v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v_b_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v_b_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v_b_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v_b_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; lean_object* v___x_1063_; 
v_cv_1015_ = lean_ctor_get(v_x_972_, 0);
lean_inc_ref(v_cv_1015_);
v_value_1016_ = lean_ctor_get(v_x_972_, 1);
lean_inc(v_value_1016_);
v_hints_1017_ = lean_ctor_get(v_x_972_, 2);
lean_inc(v_hints_1017_);
v_safety_1018_ = lean_ctor_get(v_x_972_, 3);
lean_inc_ref(v_safety_1018_);
v_all_1019_ = lean_ctor_get(v_x_972_, 4);
lean_inc(v_all_1019_);
lean_dec_ref_known(v_x_972_, 5);
v___x_1020_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__4, &l_LeanExport_Scan_pushDecl___closed__4_once, _init_l_LeanExport_Scan_pushDecl___closed__4);
v___x_1021_ = lean_unsigned_to_nat(0u);
v___x_1022_ = lean_byte_array_size(v_b_971_);
v___x_1023_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__5, &l_LeanExport_Scan_pushDecl___closed__5_once, _init_l_LeanExport_Scan_pushDecl___closed__5);
v___x_1024_ = 0;
v___x_1025_ = lean_byte_array_copy_slice(v___x_1020_, v___x_1021_, v_b_971_, v___x_1022_, v___x_1023_, v___x_1024_);
v_b_1026_ = l_LeanExport_Scan_pushNatList(v___x_1025_, v_all_1019_);
lean_dec(v_all_1019_);
v___x_1027_ = lean_byte_array_size(v_b_1026_);
v_name_1028_ = lean_ctor_get(v_cv_1015_, 0);
lean_inc(v_name_1028_);
v_levelParams_1029_ = lean_ctor_get(v_cv_1015_, 1);
lean_inc(v_levelParams_1029_);
v_type_1030_ = lean_ctor_get(v_cv_1015_, 2);
lean_inc(v_type_1030_);
lean_dec_ref(v_cv_1015_);
v___x_1031_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__7, &l_LeanExport_Scan_pushDecl___closed__7_once, _init_l_LeanExport_Scan_pushDecl___closed__7);
v___x_1032_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__8, &l_LeanExport_Scan_pushDecl___closed__8_once, _init_l_LeanExport_Scan_pushDecl___closed__8);
v___x_1033_ = lean_byte_array_copy_slice(v___x_1031_, v___x_1021_, v_b_1026_, v___x_1027_, v___x_1032_, v___x_1024_);
v_b_1034_ = l_LeanExport_Scan_pushHints(v___x_1033_, v_hints_1017_);
lean_dec(v_hints_1017_);
v___x_1035_ = 44;
v___x_1036_ = lean_byte_array_push(v_b_1034_, v___x_1035_);
v___x_1037_ = lean_byte_array_size(v___x_1036_);
v___x_1038_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1039_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1040_ = lean_byte_array_copy_slice(v___x_1038_, v___x_1021_, v___x_1036_, v___x_1037_, v___x_1039_, v___x_1024_);
v_b_1041_ = l_LeanExport_Scan_pushNatList(v___x_1040_, v_levelParams_1029_);
lean_dec(v_levelParams_1029_);
v___x_1042_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1043_ = lean_byte_array_size(v_b_1041_);
v___x_1044_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1045_ = lean_byte_array_copy_slice(v___x_1042_, v___x_1021_, v_b_1041_, v___x_1043_, v___x_1044_, v___x_1024_);
v_b_1046_ = l_LeanExport_Scan_pushNat(v___x_1045_, v_name_1028_);
lean_dec(v_name_1028_);
v___x_1047_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__10, &l_LeanExport_Scan_pushDecl___closed__10_once, _init_l_LeanExport_Scan_pushDecl___closed__10);
v___x_1048_ = lean_byte_array_size(v_b_1046_);
v___x_1049_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__11, &l_LeanExport_Scan_pushDecl___closed__11_once, _init_l_LeanExport_Scan_pushDecl___closed__11);
v___x_1050_ = lean_byte_array_copy_slice(v___x_1047_, v___x_1021_, v_b_1046_, v___x_1048_, v___x_1049_, v___x_1024_);
v_b_1051_ = l_LeanExport_Scan_pushStr(v___x_1050_, v_safety_1018_);
lean_dec_ref(v_safety_1018_);
v___x_1052_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1053_ = lean_byte_array_size(v_b_1051_);
v___x_1054_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1055_ = lean_byte_array_copy_slice(v___x_1052_, v___x_1021_, v_b_1051_, v___x_1053_, v___x_1054_, v___x_1024_);
v_b_1056_ = l_LeanExport_Scan_pushNat(v___x_1055_, v_type_1030_);
lean_dec(v_type_1030_);
v___x_1057_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1058_ = lean_byte_array_size(v_b_1056_);
v___x_1059_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1060_ = lean_byte_array_copy_slice(v___x_1057_, v___x_1021_, v_b_1056_, v___x_1058_, v___x_1059_, v___x_1024_);
v___x_1061_ = l_LeanExport_Scan_pushNat(v___x_1060_, v_value_1016_);
lean_dec(v_value_1016_);
v___x_1062_ = 125;
v___x_1063_ = lean_byte_array_push(v___x_1061_, v___x_1062_);
return v___x_1063_;
}
case 2:
{
lean_object* v_cv_1064_; lean_object* v_value_1065_; lean_object* v_all_1066_; lean_object* v___x_1067_; lean_object* v_name_1068_; lean_object* v_levelParams_1069_; lean_object* v_type_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; uint8_t v___x_1074_; lean_object* v___x_1075_; lean_object* v_b_1076_; uint8_t v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v_b_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v_b_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v_b_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; lean_object* v___x_1100_; 
v_cv_1064_ = lean_ctor_get(v_x_972_, 0);
lean_inc_ref(v_cv_1064_);
v_value_1065_ = lean_ctor_get(v_x_972_, 1);
lean_inc(v_value_1065_);
v_all_1066_ = lean_ctor_get(v_x_972_, 2);
lean_inc(v_all_1066_);
lean_dec_ref_known(v_x_972_, 3);
v___x_1067_ = lean_byte_array_size(v_b_971_);
v_name_1068_ = lean_ctor_get(v_cv_1064_, 0);
lean_inc(v_name_1068_);
v_levelParams_1069_ = lean_ctor_get(v_cv_1064_, 1);
lean_inc(v_levelParams_1069_);
v_type_1070_ = lean_ctor_get(v_cv_1064_, 2);
lean_inc(v_type_1070_);
lean_dec_ref(v_cv_1064_);
v___x_1071_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__16, &l_LeanExport_Scan_pushDecl___closed__16_once, _init_l_LeanExport_Scan_pushDecl___closed__16);
v___x_1072_ = lean_unsigned_to_nat(0u);
v___x_1073_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__17, &l_LeanExport_Scan_pushDecl___closed__17_once, _init_l_LeanExport_Scan_pushDecl___closed__17);
v___x_1074_ = 0;
v___x_1075_ = lean_byte_array_copy_slice(v___x_1071_, v___x_1072_, v_b_971_, v___x_1067_, v___x_1073_, v___x_1074_);
v_b_1076_ = l_LeanExport_Scan_pushNatList(v___x_1075_, v_all_1066_);
lean_dec(v_all_1066_);
v___x_1077_ = 44;
v___x_1078_ = lean_byte_array_push(v_b_1076_, v___x_1077_);
v___x_1079_ = lean_byte_array_size(v___x_1078_);
v___x_1080_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1081_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1082_ = lean_byte_array_copy_slice(v___x_1080_, v___x_1072_, v___x_1078_, v___x_1079_, v___x_1081_, v___x_1074_);
v_b_1083_ = l_LeanExport_Scan_pushNatList(v___x_1082_, v_levelParams_1069_);
lean_dec(v_levelParams_1069_);
v___x_1084_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1085_ = lean_byte_array_size(v_b_1083_);
v___x_1086_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1087_ = lean_byte_array_copy_slice(v___x_1084_, v___x_1072_, v_b_1083_, v___x_1085_, v___x_1086_, v___x_1074_);
v_b_1088_ = l_LeanExport_Scan_pushNat(v___x_1087_, v_name_1068_);
lean_dec(v_name_1068_);
v___x_1089_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1090_ = lean_byte_array_size(v_b_1088_);
v___x_1091_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1092_ = lean_byte_array_copy_slice(v___x_1089_, v___x_1072_, v_b_1088_, v___x_1090_, v___x_1091_, v___x_1074_);
v_b_1093_ = l_LeanExport_Scan_pushNat(v___x_1092_, v_type_1070_);
lean_dec(v_type_1070_);
v___x_1094_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1095_ = lean_byte_array_size(v_b_1093_);
v___x_1096_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1097_ = lean_byte_array_copy_slice(v___x_1094_, v___x_1072_, v_b_1093_, v___x_1095_, v___x_1096_, v___x_1074_);
v___x_1098_ = l_LeanExport_Scan_pushNat(v___x_1097_, v_value_1065_);
lean_dec(v_value_1065_);
v___x_1099_ = 125;
v___x_1100_ = lean_byte_array_push(v___x_1098_, v___x_1099_);
return v___x_1100_;
}
case 3:
{
lean_object* v_cv_1101_; lean_object* v_value_1102_; uint8_t v_isUnsafe_1103_; lean_object* v_all_1104_; lean_object* v___y_1106_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v_b_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
v_cv_1101_ = lean_ctor_get(v_x_972_, 0);
lean_inc_ref(v_cv_1101_);
v_value_1102_ = lean_ctor_get(v_x_972_, 1);
lean_inc(v_value_1102_);
v_isUnsafe_1103_ = lean_ctor_get_uint8(v_x_972_, sizeof(void*)*3);
v_all_1104_ = lean_ctor_get(v_x_972_, 2);
lean_inc(v_all_1104_);
lean_dec_ref_known(v_x_972_, 3);
v___x_1136_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__19, &l_LeanExport_Scan_pushDecl___closed__19_once, _init_l_LeanExport_Scan_pushDecl___closed__19);
v___x_1137_ = lean_unsigned_to_nat(0u);
v___x_1138_ = lean_byte_array_size(v_b_971_);
v___x_1139_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__20, &l_LeanExport_Scan_pushDecl___closed__20_once, _init_l_LeanExport_Scan_pushDecl___closed__20);
v___x_1140_ = 0;
v___x_1141_ = lean_byte_array_copy_slice(v___x_1136_, v___x_1137_, v_b_971_, v___x_1138_, v___x_1139_, v___x_1140_);
v_b_1142_ = l_LeanExport_Scan_pushNatList(v___x_1141_, v_all_1104_);
lean_dec(v_all_1104_);
v___x_1143_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_1144_ = lean_byte_array_size(v_b_1142_);
v___x_1145_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_1146_ = lean_byte_array_copy_slice(v___x_1143_, v___x_1137_, v_b_1142_, v___x_1144_, v___x_1145_, v___x_1140_);
if (v_isUnsafe_1103_ == 0)
{
lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1147_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_1148_ = lean_byte_array_size(v___x_1146_);
v___x_1149_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_1150_ = lean_byte_array_copy_slice(v___x_1147_, v___x_1137_, v___x_1146_, v___x_1148_, v___x_1149_, v_isUnsafe_1103_);
v___y_1106_ = v___x_1150_;
goto v___jp_1105_;
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1151_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_1152_ = lean_byte_array_size(v___x_1146_);
v___x_1153_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_1154_ = lean_byte_array_copy_slice(v___x_1151_, v___x_1137_, v___x_1146_, v___x_1152_, v___x_1153_, v___x_1140_);
v___y_1106_ = v___x_1154_;
goto v___jp_1105_;
}
v___jp_1105_:
{
lean_object* v_name_1107_; lean_object* v_levelParams_1108_; lean_object* v_type_1109_; uint8_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; uint8_t v___x_1116_; lean_object* v___x_1117_; lean_object* v_b_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v_b_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v_b_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; lean_object* v___x_1135_; 
v_name_1107_ = lean_ctor_get(v_cv_1101_, 0);
lean_inc(v_name_1107_);
v_levelParams_1108_ = lean_ctor_get(v_cv_1101_, 1);
lean_inc(v_levelParams_1108_);
v_type_1109_ = lean_ctor_get(v_cv_1101_, 2);
lean_inc(v_type_1109_);
lean_dec_ref(v_cv_1101_);
v___x_1110_ = 44;
v___x_1111_ = lean_byte_array_push(v___y_1106_, v___x_1110_);
v___x_1112_ = lean_byte_array_size(v___x_1111_);
v___x_1113_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1114_ = lean_unsigned_to_nat(0u);
v___x_1115_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1116_ = 0;
v___x_1117_ = lean_byte_array_copy_slice(v___x_1113_, v___x_1114_, v___x_1111_, v___x_1112_, v___x_1115_, v___x_1116_);
v_b_1118_ = l_LeanExport_Scan_pushNatList(v___x_1117_, v_levelParams_1108_);
lean_dec(v_levelParams_1108_);
v___x_1119_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1120_ = lean_byte_array_size(v_b_1118_);
v___x_1121_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1122_ = lean_byte_array_copy_slice(v___x_1119_, v___x_1114_, v_b_1118_, v___x_1120_, v___x_1121_, v___x_1116_);
v_b_1123_ = l_LeanExport_Scan_pushNat(v___x_1122_, v_name_1107_);
lean_dec(v_name_1107_);
v___x_1124_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1125_ = lean_byte_array_size(v_b_1123_);
v___x_1126_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1127_ = lean_byte_array_copy_slice(v___x_1124_, v___x_1114_, v_b_1123_, v___x_1125_, v___x_1126_, v___x_1116_);
v_b_1128_ = l_LeanExport_Scan_pushNat(v___x_1127_, v_type_1109_);
lean_dec(v_type_1109_);
v___x_1129_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1130_ = lean_byte_array_size(v_b_1128_);
v___x_1131_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1132_ = lean_byte_array_copy_slice(v___x_1129_, v___x_1114_, v_b_1128_, v___x_1130_, v___x_1131_, v___x_1116_);
v___x_1133_ = l_LeanExport_Scan_pushNat(v___x_1132_, v_value_1102_);
lean_dec(v_value_1102_);
v___x_1134_ = 125;
v___x_1135_ = lean_byte_array_push(v___x_1133_, v___x_1134_);
return v___x_1135_;
}
}
case 4:
{
lean_object* v_cv_1155_; lean_object* v_kind_1156_; lean_object* v___x_1157_; lean_object* v_name_1158_; lean_object* v_levelParams_1159_; lean_object* v_type_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; lean_object* v___x_1165_; lean_object* v_b_1166_; uint8_t v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v_b_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v_b_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___x_1185_; 
v_cv_1155_ = lean_ctor_get(v_x_972_, 0);
lean_inc_ref(v_cv_1155_);
v_kind_1156_ = lean_ctor_get(v_x_972_, 1);
lean_inc_ref(v_kind_1156_);
lean_dec_ref_known(v_x_972_, 2);
v___x_1157_ = lean_byte_array_size(v_b_971_);
v_name_1158_ = lean_ctor_get(v_cv_1155_, 0);
lean_inc(v_name_1158_);
v_levelParams_1159_ = lean_ctor_get(v_cv_1155_, 1);
lean_inc(v_levelParams_1159_);
v_type_1160_ = lean_ctor_get(v_cv_1155_, 2);
lean_inc(v_type_1160_);
lean_dec_ref(v_cv_1155_);
v___x_1161_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__22, &l_LeanExport_Scan_pushDecl___closed__22_once, _init_l_LeanExport_Scan_pushDecl___closed__22);
v___x_1162_ = lean_unsigned_to_nat(0u);
v___x_1163_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__23, &l_LeanExport_Scan_pushDecl___closed__23_once, _init_l_LeanExport_Scan_pushDecl___closed__23);
v___x_1164_ = 0;
v___x_1165_ = lean_byte_array_copy_slice(v___x_1161_, v___x_1162_, v_b_971_, v___x_1157_, v___x_1163_, v___x_1164_);
v_b_1166_ = l_LeanExport_Scan_pushStr(v___x_1165_, v_kind_1156_);
lean_dec_ref(v_kind_1156_);
v___x_1167_ = 44;
v___x_1168_ = lean_byte_array_push(v_b_1166_, v___x_1167_);
v___x_1169_ = lean_byte_array_size(v___x_1168_);
v___x_1170_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1171_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1172_ = lean_byte_array_copy_slice(v___x_1170_, v___x_1162_, v___x_1168_, v___x_1169_, v___x_1171_, v___x_1164_);
v_b_1173_ = l_LeanExport_Scan_pushNatList(v___x_1172_, v_levelParams_1159_);
lean_dec(v_levelParams_1159_);
v___x_1174_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1175_ = lean_byte_array_size(v_b_1173_);
v___x_1176_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1177_ = lean_byte_array_copy_slice(v___x_1174_, v___x_1162_, v_b_1173_, v___x_1175_, v___x_1176_, v___x_1164_);
v_b_1178_ = l_LeanExport_Scan_pushNat(v___x_1177_, v_name_1158_);
lean_dec(v_name_1158_);
v___x_1179_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1180_ = lean_byte_array_size(v_b_1178_);
v___x_1181_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1182_ = lean_byte_array_copy_slice(v___x_1179_, v___x_1162_, v_b_1178_, v___x_1180_, v___x_1181_, v___x_1164_);
v___x_1183_ = l_LeanExport_Scan_pushNat(v___x_1182_, v_type_1160_);
lean_dec(v_type_1160_);
v___x_1184_ = 125;
v___x_1185_ = lean_byte_array_push(v___x_1183_, v___x_1184_);
return v___x_1185_;
}
default: 
{
lean_object* v_types_1186_; lean_object* v_ctors_1187_; lean_object* v_recs_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; uint8_t v___x_1193_; lean_object* v___x_1194_; lean_object* v_b_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v_b_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; lean_object* v___x_1207_; 
v_types_1186_ = lean_ctor_get(v_x_972_, 0);
lean_inc(v_types_1186_);
v_ctors_1187_ = lean_ctor_get(v_x_972_, 1);
lean_inc(v_ctors_1187_);
v_recs_1188_ = lean_ctor_get(v_x_972_, 2);
lean_inc(v_recs_1188_);
lean_dec_ref_known(v_x_972_, 3);
v___x_1189_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__25, &l_LeanExport_Scan_pushDecl___closed__25_once, _init_l_LeanExport_Scan_pushDecl___closed__25);
v___x_1190_ = lean_unsigned_to_nat(0u);
v___x_1191_ = lean_byte_array_size(v_b_971_);
v___x_1192_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__26, &l_LeanExport_Scan_pushDecl___closed__26_once, _init_l_LeanExport_Scan_pushDecl___closed__26);
v___x_1193_ = 0;
v___x_1194_ = lean_byte_array_copy_slice(v___x_1189_, v___x_1190_, v_b_971_, v___x_1191_, v___x_1192_, v___x_1193_);
v_b_1195_ = l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0(v___x_1194_, v_ctors_1187_);
v___x_1196_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__28, &l_LeanExport_Scan_pushDecl___closed__28_once, _init_l_LeanExport_Scan_pushDecl___closed__28);
v___x_1197_ = lean_byte_array_size(v_b_1195_);
v___x_1198_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__29, &l_LeanExport_Scan_pushDecl___closed__29_once, _init_l_LeanExport_Scan_pushDecl___closed__29);
v___x_1199_ = lean_byte_array_copy_slice(v___x_1196_, v___x_1190_, v_b_1195_, v___x_1197_, v___x_1198_, v___x_1193_);
v_b_1200_ = l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1(v___x_1199_, v_recs_1188_);
v___x_1201_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__31, &l_LeanExport_Scan_pushDecl___closed__31_once, _init_l_LeanExport_Scan_pushDecl___closed__31);
v___x_1202_ = lean_byte_array_size(v_b_1200_);
v___x_1203_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__32, &l_LeanExport_Scan_pushDecl___closed__32_once, _init_l_LeanExport_Scan_pushDecl___closed__32);
v___x_1204_ = lean_byte_array_copy_slice(v___x_1201_, v___x_1190_, v_b_1200_, v___x_1202_, v___x_1203_, v___x_1193_);
v___x_1205_ = l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2(v___x_1204_, v_types_1186_);
v___x_1206_ = 125;
v___x_1207_ = lean_byte_array_push(v___x_1205_, v___x_1206_);
return v___x_1207_;
}
}
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__1(void){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__0));
v___x_1210_ = lean_string_to_utf8(v___x_1209_);
return v___x_1210_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__2(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1212_ = lean_byte_array_size(v___x_1211_);
return v___x_1212_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__4(void){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__3));
v___x_1215_ = lean_string_to_utf8(v___x_1214_);
return v___x_1215_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__5(void){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1216_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__4, &l_LeanExport_Scan_writeMdataLine___closed__4_once, _init_l_LeanExport_Scan_writeMdataLine___closed__4);
v___x_1217_ = lean_byte_array_size(v___x_1216_);
return v___x_1217_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__7(void){
_start:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__6));
v___x_1220_ = lean_string_to_utf8(v___x_1219_);
return v___x_1220_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__8(void){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__7, &l_LeanExport_Scan_writeMdataLine___closed__7_once, _init_l_LeanExport_Scan_writeMdataLine___closed__7);
v___x_1222_ = lean_byte_array_size(v___x_1221_);
return v___x_1222_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__10(void){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1224_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__9));
v___x_1225_ = lean_string_to_utf8(v___x_1224_);
return v___x_1225_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__11(void){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1227_ = lean_byte_array_size(v___x_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeMdataLine(lean_object* v_i_1228_, lean_object* v_data_1229_, lean_object* v_e_1230_, lean_object* v_b_1231_){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; lean_object* v___x_1237_; lean_object* v_b_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v_b_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1232_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1233_ = lean_unsigned_to_nat(0u);
v___x_1234_ = lean_byte_array_size(v_b_1231_);
v___x_1235_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1236_ = 0;
v___x_1237_ = lean_byte_array_copy_slice(v___x_1232_, v___x_1233_, v_b_1231_, v___x_1234_, v___x_1235_, v___x_1236_);
v_b_1238_ = l_LeanExport_Scan_pushNat(v___x_1237_, v_i_1228_);
v___x_1239_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__4, &l_LeanExport_Scan_writeMdataLine___closed__4_once, _init_l_LeanExport_Scan_writeMdataLine___closed__4);
v___x_1240_ = lean_byte_array_size(v_b_1238_);
v___x_1241_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__5, &l_LeanExport_Scan_writeMdataLine___closed__5_once, _init_l_LeanExport_Scan_writeMdataLine___closed__5);
v___x_1242_ = lean_byte_array_copy_slice(v___x_1239_, v___x_1233_, v_b_1238_, v___x_1240_, v___x_1241_, v___x_1236_);
lean_inc_ref(v_data_1229_);
v___x_1243_ = lean_string_to_utf8(v_data_1229_);
v___x_1244_ = lean_byte_array_size(v___x_1242_);
v___x_1245_ = lean_byte_array_size(v___x_1243_);
v_b_1246_ = lean_byte_array_copy_slice(v___x_1243_, v___x_1233_, v___x_1242_, v___x_1244_, v___x_1245_, v___x_1236_);
lean_dec_ref(v___x_1243_);
v___x_1247_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__7, &l_LeanExport_Scan_writeMdataLine___closed__7_once, _init_l_LeanExport_Scan_writeMdataLine___closed__7);
v___x_1248_ = lean_byte_array_size(v_b_1246_);
v___x_1249_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__8, &l_LeanExport_Scan_writeMdataLine___closed__8_once, _init_l_LeanExport_Scan_writeMdataLine___closed__8);
v___x_1250_ = lean_byte_array_copy_slice(v___x_1247_, v___x_1233_, v_b_1246_, v___x_1248_, v___x_1249_, v___x_1236_);
v___x_1251_ = l_LeanExport_Scan_pushNat(v___x_1250_, v_e_1230_);
v___x_1252_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1253_ = lean_byte_array_size(v___x_1251_);
v___x_1254_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1255_ = lean_byte_array_copy_slice(v___x_1252_, v___x_1233_, v___x_1251_, v___x_1253_, v___x_1254_, v___x_1236_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeMdataLine___boxed(lean_object* v_i_1256_, lean_object* v_data_1257_, lean_object* v_e_1258_, lean_object* v_b_1259_){
_start:
{
lean_object* v_res_1260_; 
v_res_1260_ = l_LeanExport_Scan_writeMdataLine(v_i_1256_, v_data_1257_, v_e_1258_, v_b_1259_);
lean_dec(v_e_1258_);
lean_dec_ref(v_data_1257_);
lean_dec(v_i_1256_);
return v_res_1260_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__1(void){
_start:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = ((lean_object*)(l_LeanExport_Scan_writeHeaderLine___closed__0));
v___x_1263_ = lean_string_to_utf8(v___x_1262_);
return v___x_1263_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__2(void){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__1, &l_LeanExport_Scan_writeHeaderLine___closed__1_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__1);
v___x_1265_ = lean_byte_array_size(v___x_1264_);
return v___x_1265_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__4(void){
_start:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = ((lean_object*)(l_LeanExport_Scan_writeHeaderLine___closed__3));
v___x_1268_ = lean_string_to_utf8(v___x_1267_);
return v___x_1268_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__5(void){
_start:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1269_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1270_ = lean_byte_array_size(v___x_1269_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeHeaderLine(lean_object* v_m_1271_, lean_object* v_b_1272_){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1273_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__1, &l_LeanExport_Scan_writeHeaderLine___closed__1_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__1);
v___x_1274_ = lean_unsigned_to_nat(0u);
v___x_1275_ = lean_byte_array_size(v_b_1272_);
v___x_1276_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__2, &l_LeanExport_Scan_writeHeaderLine___closed__2_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__2);
v___x_1277_ = 0;
v___x_1278_ = lean_byte_array_copy_slice(v___x_1273_, v___x_1274_, v_b_1272_, v___x_1275_, v___x_1276_, v___x_1277_);
lean_inc_ref(v_m_1271_);
v___x_1279_ = lean_string_to_utf8(v_m_1271_);
v___x_1280_ = lean_byte_array_size(v___x_1278_);
v___x_1281_ = lean_byte_array_size(v___x_1279_);
v___x_1282_ = lean_byte_array_copy_slice(v___x_1279_, v___x_1274_, v___x_1278_, v___x_1280_, v___x_1281_, v___x_1277_);
lean_dec_ref(v___x_1279_);
v___x_1283_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1284_ = lean_byte_array_size(v___x_1282_);
v___x_1285_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1286_ = lean_byte_array_copy_slice(v___x_1283_, v___x_1274_, v___x_1282_, v___x_1284_, v___x_1285_, v___x_1277_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeHeaderLine___boxed(lean_object* v_m_1287_, lean_object* v_b_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l_LeanExport_Scan_writeHeaderLine(v_m_1287_, v_b_1288_);
lean_dec_ref(v_m_1287_);
return v_res_1289_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__1(void){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1291_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__0));
v___x_1292_ = lean_string_to_utf8(v___x_1291_);
return v___x_1292_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__2(void){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__1, &l_LeanExport_Scan_writeNameLine___closed__1_once, _init_l_LeanExport_Scan_writeNameLine___closed__1);
v___x_1294_ = lean_byte_array_size(v___x_1293_);
return v___x_1294_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__4(void){
_start:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1296_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__3));
v___x_1297_ = lean_string_to_utf8(v___x_1296_);
return v___x_1297_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__5(void){
_start:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1298_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__4, &l_LeanExport_Scan_writeNameLine___closed__4_once, _init_l_LeanExport_Scan_writeNameLine___closed__4);
v___x_1299_ = lean_byte_array_size(v___x_1298_);
return v___x_1299_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__7(void){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1301_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__6));
v___x_1302_ = lean_string_to_utf8(v___x_1301_);
return v___x_1302_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__8(void){
_start:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1303_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__7, &l_LeanExport_Scan_writeNameLine___closed__7_once, _init_l_LeanExport_Scan_writeNameLine___closed__7);
v___x_1304_ = lean_byte_array_size(v___x_1303_);
return v___x_1304_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__10(void){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1306_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__9));
v___x_1307_ = lean_string_to_utf8(v___x_1306_);
return v___x_1307_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__11(void){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__10, &l_LeanExport_Scan_writeNameLine___closed__10_once, _init_l_LeanExport_Scan_writeNameLine___closed__10);
v___x_1309_ = lean_byte_array_size(v___x_1308_);
return v___x_1309_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__13(void){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1311_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__12));
v___x_1312_ = lean_string_to_utf8(v___x_1311_);
return v___x_1312_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__14(void){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1313_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__13, &l_LeanExport_Scan_writeNameLine___closed__13_once, _init_l_LeanExport_Scan_writeNameLine___closed__13);
v___x_1314_ = lean_byte_array_size(v___x_1313_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeNameLine(lean_object* v_i_1315_, lean_object* v_r_1316_, lean_object* v_b_1317_){
_start:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; uint8_t v___x_1322_; lean_object* v___x_1323_; lean_object* v_b_1324_; 
v___x_1318_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__1, &l_LeanExport_Scan_writeNameLine___closed__1_once, _init_l_LeanExport_Scan_writeNameLine___closed__1);
v___x_1319_ = lean_unsigned_to_nat(0u);
v___x_1320_ = lean_byte_array_size(v_b_1317_);
v___x_1321_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__2, &l_LeanExport_Scan_writeNameLine___closed__2_once, _init_l_LeanExport_Scan_writeNameLine___closed__2);
v___x_1322_ = 0;
v___x_1323_ = lean_byte_array_copy_slice(v___x_1318_, v___x_1319_, v_b_1317_, v___x_1320_, v___x_1321_, v___x_1322_);
v_b_1324_ = l_LeanExport_Scan_pushNat(v___x_1323_, v_i_1315_);
if (lean_obj_tag(v_r_1316_) == 0)
{
lean_object* v_pre_1325_; lean_object* v_s_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v_b_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v_pre_1325_ = lean_ctor_get(v_r_1316_, 0);
v_s_1326_ = lean_ctor_get(v_r_1316_, 1);
v___x_1327_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__4, &l_LeanExport_Scan_writeNameLine___closed__4_once, _init_l_LeanExport_Scan_writeNameLine___closed__4);
v___x_1328_ = lean_byte_array_size(v_b_1324_);
v___x_1329_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__5, &l_LeanExport_Scan_writeNameLine___closed__5_once, _init_l_LeanExport_Scan_writeNameLine___closed__5);
v___x_1330_ = lean_byte_array_copy_slice(v___x_1327_, v___x_1319_, v_b_1324_, v___x_1328_, v___x_1329_, v___x_1322_);
v_b_1331_ = l_LeanExport_Scan_pushNat(v___x_1330_, v_pre_1325_);
v___x_1332_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__7, &l_LeanExport_Scan_writeNameLine___closed__7_once, _init_l_LeanExport_Scan_writeNameLine___closed__7);
v___x_1333_ = lean_byte_array_size(v_b_1331_);
v___x_1334_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__8, &l_LeanExport_Scan_writeNameLine___closed__8_once, _init_l_LeanExport_Scan_writeNameLine___closed__8);
v___x_1335_ = lean_byte_array_copy_slice(v___x_1332_, v___x_1319_, v_b_1331_, v___x_1333_, v___x_1334_, v___x_1322_);
v___x_1336_ = l_LeanExport_Scan_pushStr(v___x_1335_, v_s_1326_);
v___x_1337_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1338_ = lean_byte_array_size(v___x_1336_);
v___x_1339_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1340_ = lean_byte_array_copy_slice(v___x_1337_, v___x_1319_, v___x_1336_, v___x_1338_, v___x_1339_, v___x_1322_);
return v___x_1340_;
}
else
{
lean_object* v_pre_1341_; lean_object* v_n_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v_b_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v_pre_1341_ = lean_ctor_get(v_r_1316_, 0);
v_n_1342_ = lean_ctor_get(v_r_1316_, 1);
v___x_1343_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__10, &l_LeanExport_Scan_writeNameLine___closed__10_once, _init_l_LeanExport_Scan_writeNameLine___closed__10);
v___x_1344_ = lean_byte_array_size(v_b_1324_);
v___x_1345_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__11, &l_LeanExport_Scan_writeNameLine___closed__11_once, _init_l_LeanExport_Scan_writeNameLine___closed__11);
v___x_1346_ = lean_byte_array_copy_slice(v___x_1343_, v___x_1319_, v_b_1324_, v___x_1344_, v___x_1345_, v___x_1322_);
v_b_1347_ = l_LeanExport_Scan_pushNat(v___x_1346_, v_n_1342_);
v___x_1348_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__13, &l_LeanExport_Scan_writeNameLine___closed__13_once, _init_l_LeanExport_Scan_writeNameLine___closed__13);
v___x_1349_ = lean_byte_array_size(v_b_1347_);
v___x_1350_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__14, &l_LeanExport_Scan_writeNameLine___closed__14_once, _init_l_LeanExport_Scan_writeNameLine___closed__14);
v___x_1351_ = lean_byte_array_copy_slice(v___x_1348_, v___x_1319_, v_b_1347_, v___x_1349_, v___x_1350_, v___x_1322_);
v___x_1352_ = l_LeanExport_Scan_pushNat(v___x_1351_, v_pre_1341_);
v___x_1353_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1354_ = lean_byte_array_size(v___x_1352_);
v___x_1355_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1356_ = lean_byte_array_copy_slice(v___x_1353_, v___x_1319_, v___x_1352_, v___x_1354_, v___x_1355_, v___x_1322_);
return v___x_1356_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeNameLine___boxed(lean_object* v_i_1357_, lean_object* v_r_1358_, lean_object* v_b_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_LeanExport_Scan_writeNameLine(v_i_1357_, v_r_1358_, v_b_1359_);
lean_dec_ref(v_r_1358_);
lean_dec(v_i_1357_);
return v_res_1360_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__1(void){
_start:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1362_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__0));
v___x_1363_ = lean_string_to_utf8(v___x_1362_);
return v___x_1363_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__2(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__1, &l_LeanExport_Scan_writeLevelLine___closed__1_once, _init_l_LeanExport_Scan_writeLevelLine___closed__1);
v___x_1365_ = lean_byte_array_size(v___x_1364_);
return v___x_1365_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__4(void){
_start:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1367_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__3));
v___x_1368_ = lean_string_to_utf8(v___x_1367_);
return v___x_1368_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__5(void){
_start:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__4, &l_LeanExport_Scan_writeLevelLine___closed__4_once, _init_l_LeanExport_Scan_writeLevelLine___closed__4);
v___x_1370_ = lean_byte_array_size(v___x_1369_);
return v___x_1370_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__7(void){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__6));
v___x_1373_ = lean_string_to_utf8(v___x_1372_);
return v___x_1373_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__8(void){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1374_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__7, &l_LeanExport_Scan_writeLevelLine___closed__7_once, _init_l_LeanExport_Scan_writeLevelLine___closed__7);
v___x_1375_ = lean_byte_array_size(v___x_1374_);
return v___x_1375_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__10(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__9));
v___x_1378_ = lean_string_to_utf8(v___x_1377_);
return v___x_1378_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__11(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__10, &l_LeanExport_Scan_writeLevelLine___closed__10_once, _init_l_LeanExport_Scan_writeLevelLine___closed__10);
v___x_1380_ = lean_byte_array_size(v___x_1379_);
return v___x_1380_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__13(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__12));
v___x_1383_ = lean_string_to_utf8(v___x_1382_);
return v___x_1383_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__14(void){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1384_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__13, &l_LeanExport_Scan_writeLevelLine___closed__13_once, _init_l_LeanExport_Scan_writeLevelLine___closed__13);
v___x_1385_ = lean_byte_array_size(v___x_1384_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLevelLine(lean_object* v_i_1386_, lean_object* v_r_1387_, lean_object* v_b_1388_){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; lean_object* v___x_1394_; lean_object* v_b_1395_; 
v___x_1389_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__1, &l_LeanExport_Scan_writeLevelLine___closed__1_once, _init_l_LeanExport_Scan_writeLevelLine___closed__1);
v___x_1390_ = lean_unsigned_to_nat(0u);
v___x_1391_ = lean_byte_array_size(v_b_1388_);
v___x_1392_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__2, &l_LeanExport_Scan_writeLevelLine___closed__2_once, _init_l_LeanExport_Scan_writeLevelLine___closed__2);
v___x_1393_ = 0;
v___x_1394_ = lean_byte_array_copy_slice(v___x_1389_, v___x_1390_, v_b_1388_, v___x_1391_, v___x_1392_, v___x_1393_);
v_b_1395_ = l_LeanExport_Scan_pushNat(v___x_1394_, v_i_1386_);
switch(lean_obj_tag(v_r_1387_))
{
case 0:
{
lean_object* v_u_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v_u_1396_ = lean_ctor_get(v_r_1387_, 0);
lean_inc(v_u_1396_);
lean_dec_ref_known(v_r_1387_, 1);
v___x_1397_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__4, &l_LeanExport_Scan_writeLevelLine___closed__4_once, _init_l_LeanExport_Scan_writeLevelLine___closed__4);
v___x_1398_ = lean_byte_array_size(v_b_1395_);
v___x_1399_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__5, &l_LeanExport_Scan_writeLevelLine___closed__5_once, _init_l_LeanExport_Scan_writeLevelLine___closed__5);
v___x_1400_ = lean_byte_array_copy_slice(v___x_1397_, v___x_1390_, v_b_1395_, v___x_1398_, v___x_1399_, v___x_1393_);
v___x_1401_ = l_LeanExport_Scan_pushNat(v___x_1400_, v_u_1396_);
lean_dec(v_u_1396_);
v___x_1402_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1403_ = lean_byte_array_size(v___x_1401_);
v___x_1404_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1405_ = lean_byte_array_copy_slice(v___x_1402_, v___x_1390_, v___x_1401_, v___x_1403_, v___x_1404_, v___x_1393_);
return v___x_1405_;
}
case 1:
{
lean_object* v_u_1406_; lean_object* v_v_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1425_; 
v_u_1406_ = lean_ctor_get(v_r_1387_, 0);
v_v_1407_ = lean_ctor_get(v_r_1387_, 1);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_r_1387_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1409_ = v_r_1387_;
v_isShared_1410_ = v_isSharedCheck_1425_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_v_1407_);
lean_inc(v_u_1406_);
lean_dec(v_r_1387_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1425_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1417_; 
v___x_1411_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__7, &l_LeanExport_Scan_writeLevelLine___closed__7_once, _init_l_LeanExport_Scan_writeLevelLine___closed__7);
v___x_1412_ = lean_byte_array_size(v_b_1395_);
v___x_1413_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__8, &l_LeanExport_Scan_writeLevelLine___closed__8_once, _init_l_LeanExport_Scan_writeLevelLine___closed__8);
v___x_1414_ = lean_byte_array_copy_slice(v___x_1411_, v___x_1390_, v_b_1395_, v___x_1412_, v___x_1413_, v___x_1393_);
v___x_1415_ = lean_box(0);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___x_1415_);
lean_ctor_set(v___x_1409_, 0, v_v_1407_);
v___x_1417_ = v___x_1409_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_v_1407_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v___x_1415_);
v___x_1417_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1418_, 0, v_u_1406_);
lean_ctor_set(v___x_1418_, 1, v___x_1417_);
v___x_1419_ = l_LeanExport_Scan_pushNatList(v___x_1414_, v___x_1418_);
lean_dec_ref_known(v___x_1418_, 2);
v___x_1420_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1421_ = lean_byte_array_size(v___x_1419_);
v___x_1422_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1423_ = lean_byte_array_copy_slice(v___x_1420_, v___x_1390_, v___x_1419_, v___x_1421_, v___x_1422_, v___x_1393_);
return v___x_1423_;
}
}
}
case 2:
{
lean_object* v_u_1426_; lean_object* v_v_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1445_; 
v_u_1426_ = lean_ctor_get(v_r_1387_, 0);
v_v_1427_ = lean_ctor_get(v_r_1387_, 1);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_r_1387_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1429_ = v_r_1387_;
v_isShared_1430_ = v_isSharedCheck_1445_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_v_1427_);
lean_inc(v_u_1426_);
lean_dec(v_r_1387_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1445_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1437_; 
v___x_1431_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__10, &l_LeanExport_Scan_writeLevelLine___closed__10_once, _init_l_LeanExport_Scan_writeLevelLine___closed__10);
v___x_1432_ = lean_byte_array_size(v_b_1395_);
v___x_1433_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__11, &l_LeanExport_Scan_writeLevelLine___closed__11_once, _init_l_LeanExport_Scan_writeLevelLine___closed__11);
v___x_1434_ = lean_byte_array_copy_slice(v___x_1431_, v___x_1390_, v_b_1395_, v___x_1432_, v___x_1433_, v___x_1393_);
v___x_1435_ = lean_box(0);
if (v_isShared_1430_ == 0)
{
lean_ctor_set_tag(v___x_1429_, 1);
lean_ctor_set(v___x_1429_, 1, v___x_1435_);
lean_ctor_set(v___x_1429_, 0, v_v_1427_);
v___x_1437_ = v___x_1429_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_v_1427_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v___x_1435_);
v___x_1437_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1438_, 0, v_u_1426_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
v___x_1439_ = l_LeanExport_Scan_pushNatList(v___x_1434_, v___x_1438_);
lean_dec_ref_known(v___x_1438_, 2);
v___x_1440_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1441_ = lean_byte_array_size(v___x_1439_);
v___x_1442_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1443_ = lean_byte_array_copy_slice(v___x_1440_, v___x_1390_, v___x_1439_, v___x_1441_, v___x_1442_, v___x_1393_);
return v___x_1443_;
}
}
}
default: 
{
lean_object* v_n_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; 
v_n_1446_ = lean_ctor_get(v_r_1387_, 0);
lean_inc(v_n_1446_);
lean_dec_ref_known(v_r_1387_, 1);
v___x_1447_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__13, &l_LeanExport_Scan_writeLevelLine___closed__13_once, _init_l_LeanExport_Scan_writeLevelLine___closed__13);
v___x_1448_ = lean_byte_array_size(v_b_1395_);
v___x_1449_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__14, &l_LeanExport_Scan_writeLevelLine___closed__14_once, _init_l_LeanExport_Scan_writeLevelLine___closed__14);
v___x_1450_ = lean_byte_array_copy_slice(v___x_1447_, v___x_1390_, v_b_1395_, v___x_1448_, v___x_1449_, v___x_1393_);
v___x_1451_ = l_LeanExport_Scan_pushNat(v___x_1450_, v_n_1446_);
lean_dec(v_n_1446_);
v___x_1452_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1453_ = lean_byte_array_size(v___x_1451_);
v___x_1454_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1455_ = lean_byte_array_copy_slice(v___x_1452_, v___x_1390_, v___x_1451_, v___x_1453_, v___x_1454_, v___x_1393_);
return v___x_1455_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLevelLine___boxed(lean_object* v_i_1456_, lean_object* v_r_1457_, lean_object* v_b_1458_){
_start:
{
lean_object* v_res_1459_; 
v_res_1459_ = l_LeanExport_Scan_writeLevelLine(v_i_1456_, v_r_1457_, v_b_1458_);
lean_dec(v_i_1456_);
return v_res_1459_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__1(void){
_start:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1461_ = ((lean_object*)(l_LeanExport_Scan_pushBinder___closed__0));
v___x_1462_ = lean_string_to_utf8(v___x_1461_);
return v___x_1462_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__2(void){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__1, &l_LeanExport_Scan_pushBinder___closed__1_once, _init_l_LeanExport_Scan_pushBinder___closed__1);
v___x_1464_ = lean_byte_array_size(v___x_1463_);
return v___x_1464_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__4(void){
_start:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1466_ = ((lean_object*)(l_LeanExport_Scan_pushBinder___closed__3));
v___x_1467_ = lean_string_to_utf8(v___x_1466_);
return v___x_1467_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__5(void){
_start:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___x_1468_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1469_ = lean_byte_array_size(v___x_1468_);
return v___x_1469_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBinder(lean_object* v_b_1470_, lean_object* v_name_1471_, uint8_t v_bi_1472_, lean_object* v_type_1473_, lean_object* v_body_1474_){
_start:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v_b_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v_b_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v_b_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1475_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__1, &l_LeanExport_Scan_pushBinder___closed__1_once, _init_l_LeanExport_Scan_pushBinder___closed__1);
v___x_1476_ = lean_unsigned_to_nat(0u);
v___x_1477_ = lean_byte_array_size(v_b_1470_);
v___x_1478_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__2, &l_LeanExport_Scan_pushBinder___closed__2_once, _init_l_LeanExport_Scan_pushBinder___closed__2);
v___x_1479_ = 0;
v___x_1480_ = lean_byte_array_copy_slice(v___x_1475_, v___x_1476_, v_b_1470_, v___x_1477_, v___x_1478_, v___x_1479_);
v___x_1481_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_bi_1472_);
v_b_1482_ = l_LeanExport_Scan_pushStr(v___x_1480_, v___x_1481_);
lean_dec_ref(v___x_1481_);
v___x_1483_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1484_ = lean_byte_array_size(v_b_1482_);
v___x_1485_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__5, &l_LeanExport_Scan_pushBinder___closed__5_once, _init_l_LeanExport_Scan_pushBinder___closed__5);
v___x_1486_ = lean_byte_array_copy_slice(v___x_1483_, v___x_1476_, v_b_1482_, v___x_1484_, v___x_1485_, v___x_1479_);
v_b_1487_ = l_LeanExport_Scan_pushNat(v___x_1486_, v_body_1474_);
v___x_1488_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1489_ = lean_byte_array_size(v_b_1487_);
v___x_1490_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1491_ = lean_byte_array_copy_slice(v___x_1488_, v___x_1476_, v_b_1487_, v___x_1489_, v___x_1490_, v___x_1479_);
v_b_1492_ = l_LeanExport_Scan_pushNat(v___x_1491_, v_name_1471_);
v___x_1493_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1494_ = lean_byte_array_size(v_b_1492_);
v___x_1495_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1496_ = lean_byte_array_copy_slice(v___x_1493_, v___x_1476_, v_b_1492_, v___x_1494_, v___x_1495_, v___x_1479_);
v___x_1497_ = l_LeanExport_Scan_pushNat(v___x_1496_, v_type_1473_);
v___x_1498_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1499_ = lean_byte_array_size(v___x_1497_);
v___x_1500_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1501_ = lean_byte_array_copy_slice(v___x_1498_, v___x_1476_, v___x_1497_, v___x_1499_, v___x_1500_, v___x_1479_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBinder___boxed(lean_object* v_b_1502_, lean_object* v_name_1503_, lean_object* v_bi_1504_, lean_object* v_type_1505_, lean_object* v_body_1506_){
_start:
{
uint8_t v_bi_boxed_1507_; lean_object* v_res_1508_; 
v_bi_boxed_1507_ = lean_unbox(v_bi_1504_);
v_res_1508_ = l_LeanExport_Scan_pushBinder(v_b_1502_, v_name_1503_, v_bi_boxed_1507_, v_type_1505_, v_body_1506_);
lean_dec(v_body_1506_);
lean_dec(v_type_1505_);
lean_dec(v_name_1503_);
return v_res_1508_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__1(void){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1510_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__0));
v___x_1511_ = lean_string_to_utf8(v___x_1510_);
return v___x_1511_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__2(void){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1512_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__1, &l_LeanExport_Scan_writeExprLine___closed__1_once, _init_l_LeanExport_Scan_writeExprLine___closed__1);
v___x_1513_ = lean_byte_array_size(v___x_1512_);
return v___x_1513_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__4(void){
_start:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1515_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__3));
v___x_1516_ = lean_string_to_utf8(v___x_1515_);
return v___x_1516_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__5(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__4, &l_LeanExport_Scan_writeExprLine___closed__4_once, _init_l_LeanExport_Scan_writeExprLine___closed__4);
v___x_1518_ = lean_byte_array_size(v___x_1517_);
return v___x_1518_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__7(void){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__6));
v___x_1521_ = lean_string_to_utf8(v___x_1520_);
return v___x_1521_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__8(void){
_start:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1522_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__7, &l_LeanExport_Scan_writeExprLine___closed__7_once, _init_l_LeanExport_Scan_writeExprLine___closed__7);
v___x_1523_ = lean_byte_array_size(v___x_1522_);
return v___x_1523_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__10(void){
_start:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__9));
v___x_1526_ = lean_string_to_utf8(v___x_1525_);
return v___x_1526_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__11(void){
_start:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__10, &l_LeanExport_Scan_writeExprLine___closed__10_once, _init_l_LeanExport_Scan_writeExprLine___closed__10);
v___x_1528_ = lean_byte_array_size(v___x_1527_);
return v___x_1528_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__13(void){
_start:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1530_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__12));
v___x_1531_ = lean_string_to_utf8(v___x_1530_);
return v___x_1531_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__14(void){
_start:
{
lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1532_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__13, &l_LeanExport_Scan_writeExprLine___closed__13_once, _init_l_LeanExport_Scan_writeExprLine___closed__13);
v___x_1533_ = lean_byte_array_size(v___x_1532_);
return v___x_1533_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__16(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__15));
v___x_1536_ = lean_string_to_utf8(v___x_1535_);
return v___x_1536_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__17(void){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1538_ = lean_byte_array_size(v___x_1537_);
return v___x_1538_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__19(void){
_start:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; 
v___x_1540_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__18));
v___x_1541_ = lean_string_to_utf8(v___x_1540_);
return v___x_1541_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__20(void){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__19, &l_LeanExport_Scan_writeExprLine___closed__19_once, _init_l_LeanExport_Scan_writeExprLine___closed__19);
v___x_1543_ = lean_byte_array_size(v___x_1542_);
return v___x_1543_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__22(void){
_start:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__21));
v___x_1546_ = lean_string_to_utf8(v___x_1545_);
return v___x_1546_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__23(void){
_start:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1547_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__22, &l_LeanExport_Scan_writeExprLine___closed__22_once, _init_l_LeanExport_Scan_writeExprLine___closed__22);
v___x_1548_ = lean_byte_array_size(v___x_1547_);
return v___x_1548_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__25(void){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__24));
v___x_1551_ = lean_string_to_utf8(v___x_1550_);
return v___x_1551_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__26(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__25, &l_LeanExport_Scan_writeExprLine___closed__25_once, _init_l_LeanExport_Scan_writeExprLine___closed__25);
v___x_1553_ = lean_byte_array_size(v___x_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__28(void){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__27));
v___x_1556_ = lean_string_to_utf8(v___x_1555_);
return v___x_1556_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__29(void){
_start:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1557_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__28, &l_LeanExport_Scan_writeExprLine___closed__28_once, _init_l_LeanExport_Scan_writeExprLine___closed__28);
v___x_1558_ = lean_byte_array_size(v___x_1557_);
return v___x_1558_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__31(void){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__30));
v___x_1561_ = lean_string_to_utf8(v___x_1560_);
return v___x_1561_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__32(void){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1562_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__31, &l_LeanExport_Scan_writeExprLine___closed__31_once, _init_l_LeanExport_Scan_writeExprLine___closed__31);
v___x_1563_ = lean_byte_array_size(v___x_1562_);
return v___x_1563_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__34(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__33));
v___x_1566_ = lean_string_to_utf8(v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__35(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__34, &l_LeanExport_Scan_writeExprLine___closed__34_once, _init_l_LeanExport_Scan_writeExprLine___closed__34);
v___x_1568_ = lean_byte_array_size(v___x_1567_);
return v___x_1568_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__37(void){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; 
v___x_1570_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__36));
v___x_1571_ = lean_string_to_utf8(v___x_1570_);
return v___x_1571_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__38(void){
_start:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1572_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__37, &l_LeanExport_Scan_writeExprLine___closed__37_once, _init_l_LeanExport_Scan_writeExprLine___closed__37);
v___x_1573_ = lean_byte_array_size(v___x_1572_);
return v___x_1573_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__40(void){
_start:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1575_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__39));
v___x_1576_ = lean_string_to_utf8(v___x_1575_);
return v___x_1576_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__41(void){
_start:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__40, &l_LeanExport_Scan_writeExprLine___closed__40_once, _init_l_LeanExport_Scan_writeExprLine___closed__40);
v___x_1578_ = lean_byte_array_size(v___x_1577_);
return v___x_1578_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__43(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__42));
v___x_1581_ = lean_string_to_utf8(v___x_1580_);
return v___x_1581_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__44(void){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__43, &l_LeanExport_Scan_writeExprLine___closed__43_once, _init_l_LeanExport_Scan_writeExprLine___closed__43);
v___x_1583_ = lean_byte_array_size(v___x_1582_);
return v___x_1583_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__46(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1585_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__45));
v___x_1586_ = lean_string_to_utf8(v___x_1585_);
return v___x_1586_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__47(void){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__46, &l_LeanExport_Scan_writeExprLine___closed__46_once, _init_l_LeanExport_Scan_writeExprLine___closed__46);
v___x_1588_ = lean_byte_array_size(v___x_1587_);
return v___x_1588_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__49(void){
_start:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__48));
v___x_1591_ = lean_string_to_utf8(v___x_1590_);
return v___x_1591_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__50(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__49, &l_LeanExport_Scan_writeExprLine___closed__49_once, _init_l_LeanExport_Scan_writeExprLine___closed__49);
v___x_1593_ = lean_byte_array_size(v___x_1592_);
return v___x_1593_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__52(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__51));
v___x_1596_ = lean_string_to_utf8(v___x_1595_);
return v___x_1596_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__53(void){
_start:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1597_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__52, &l_LeanExport_Scan_writeExprLine___closed__52_once, _init_l_LeanExport_Scan_writeExprLine___closed__52);
v___x_1598_ = lean_byte_array_size(v___x_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeExprLine(lean_object* v_i_1600_, lean_object* v_r_1601_, lean_object* v_b_1602_){
_start:
{
switch(lean_obj_tag(v_r_1601_))
{
case 0:
{
lean_object* v_k_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; 
v_k_1603_ = lean_ctor_get(v_r_1601_, 0);
v___x_1604_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__1, &l_LeanExport_Scan_writeExprLine___closed__1_once, _init_l_LeanExport_Scan_writeExprLine___closed__1);
v___x_1605_ = lean_unsigned_to_nat(0u);
v___x_1606_ = lean_byte_array_size(v_b_1602_);
v___x_1607_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__2, &l_LeanExport_Scan_writeExprLine___closed__2_once, _init_l_LeanExport_Scan_writeExprLine___closed__2);
v___x_1608_ = 0;
v___x_1609_ = lean_byte_array_copy_slice(v___x_1604_, v___x_1605_, v_b_1602_, v___x_1606_, v___x_1607_, v___x_1608_);
v___x_1610_ = l_LeanExport_Scan_pushNat(v___x_1609_, v_k_1603_);
v___x_1611_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__4, &l_LeanExport_Scan_writeExprLine___closed__4_once, _init_l_LeanExport_Scan_writeExprLine___closed__4);
v___x_1612_ = lean_byte_array_size(v___x_1610_);
v___x_1613_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__5, &l_LeanExport_Scan_writeExprLine___closed__5_once, _init_l_LeanExport_Scan_writeExprLine___closed__5);
v___x_1614_ = lean_byte_array_copy_slice(v___x_1611_, v___x_1605_, v___x_1610_, v___x_1612_, v___x_1613_, v___x_1608_);
v___x_1615_ = l_LeanExport_Scan_pushNat(v___x_1614_, v_i_1600_);
v___x_1616_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1617_ = lean_byte_array_size(v___x_1615_);
v___x_1618_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1619_ = lean_byte_array_copy_slice(v___x_1616_, v___x_1605_, v___x_1615_, v___x_1617_, v___x_1618_, v___x_1608_);
return v___x_1619_;
}
case 1:
{
lean_object* v_u_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; 
v_u_1620_ = lean_ctor_get(v_r_1601_, 0);
v___x_1621_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1622_ = lean_unsigned_to_nat(0u);
v___x_1623_ = lean_byte_array_size(v_b_1602_);
v___x_1624_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1625_ = 0;
v___x_1626_ = lean_byte_array_copy_slice(v___x_1621_, v___x_1622_, v_b_1602_, v___x_1623_, v___x_1624_, v___x_1625_);
v___x_1627_ = l_LeanExport_Scan_pushNat(v___x_1626_, v_i_1600_);
v___x_1628_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__7, &l_LeanExport_Scan_writeExprLine___closed__7_once, _init_l_LeanExport_Scan_writeExprLine___closed__7);
v___x_1629_ = lean_byte_array_size(v___x_1627_);
v___x_1630_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__8, &l_LeanExport_Scan_writeExprLine___closed__8_once, _init_l_LeanExport_Scan_writeExprLine___closed__8);
v___x_1631_ = lean_byte_array_copy_slice(v___x_1628_, v___x_1622_, v___x_1627_, v___x_1629_, v___x_1630_, v___x_1625_);
v___x_1632_ = l_LeanExport_Scan_pushNat(v___x_1631_, v_u_1620_);
v___x_1633_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1634_ = lean_byte_array_size(v___x_1632_);
v___x_1635_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1636_ = lean_byte_array_copy_slice(v___x_1633_, v___x_1622_, v___x_1632_, v___x_1634_, v___x_1635_, v___x_1625_);
return v___x_1636_;
}
case 2:
{
lean_object* v_name_1637_; lean_object* v_us_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; lean_object* v___x_1644_; lean_object* v_b_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v_b_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v_name_1637_ = lean_ctor_get(v_r_1601_, 0);
v_us_1638_ = lean_ctor_get(v_r_1601_, 1);
v___x_1639_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__10, &l_LeanExport_Scan_writeExprLine___closed__10_once, _init_l_LeanExport_Scan_writeExprLine___closed__10);
v___x_1640_ = lean_unsigned_to_nat(0u);
v___x_1641_ = lean_byte_array_size(v_b_1602_);
v___x_1642_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__11, &l_LeanExport_Scan_writeExprLine___closed__11_once, _init_l_LeanExport_Scan_writeExprLine___closed__11);
v___x_1643_ = 0;
v___x_1644_ = lean_byte_array_copy_slice(v___x_1639_, v___x_1640_, v_b_1602_, v___x_1641_, v___x_1642_, v___x_1643_);
v_b_1645_ = l_LeanExport_Scan_pushNat(v___x_1644_, v_name_1637_);
v___x_1646_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__13, &l_LeanExport_Scan_writeExprLine___closed__13_once, _init_l_LeanExport_Scan_writeExprLine___closed__13);
v___x_1647_ = lean_byte_array_size(v_b_1645_);
v___x_1648_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__14, &l_LeanExport_Scan_writeExprLine___closed__14_once, _init_l_LeanExport_Scan_writeExprLine___closed__14);
v___x_1649_ = lean_byte_array_copy_slice(v___x_1646_, v___x_1640_, v_b_1645_, v___x_1647_, v___x_1648_, v___x_1643_);
v_b_1650_ = l_LeanExport_Scan_pushNatList(v___x_1649_, v_us_1638_);
v___x_1651_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1652_ = lean_byte_array_size(v_b_1650_);
v___x_1653_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__17, &l_LeanExport_Scan_writeExprLine___closed__17_once, _init_l_LeanExport_Scan_writeExprLine___closed__17);
v___x_1654_ = lean_byte_array_copy_slice(v___x_1651_, v___x_1640_, v_b_1650_, v___x_1652_, v___x_1653_, v___x_1643_);
v___x_1655_ = l_LeanExport_Scan_pushNat(v___x_1654_, v_i_1600_);
v___x_1656_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1657_ = lean_byte_array_size(v___x_1655_);
v___x_1658_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1659_ = lean_byte_array_copy_slice(v___x_1656_, v___x_1640_, v___x_1655_, v___x_1657_, v___x_1658_, v___x_1643_);
return v___x_1659_;
}
case 3:
{
lean_object* v_fn_1660_; lean_object* v_arg_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; uint8_t v___x_1666_; lean_object* v___x_1667_; lean_object* v_b_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v_b_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v_fn_1660_ = lean_ctor_get(v_r_1601_, 0);
v_arg_1661_ = lean_ctor_get(v_r_1601_, 1);
v___x_1662_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__19, &l_LeanExport_Scan_writeExprLine___closed__19_once, _init_l_LeanExport_Scan_writeExprLine___closed__19);
v___x_1663_ = lean_unsigned_to_nat(0u);
v___x_1664_ = lean_byte_array_size(v_b_1602_);
v___x_1665_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__20, &l_LeanExport_Scan_writeExprLine___closed__20_once, _init_l_LeanExport_Scan_writeExprLine___closed__20);
v___x_1666_ = 0;
v___x_1667_ = lean_byte_array_copy_slice(v___x_1662_, v___x_1663_, v_b_1602_, v___x_1664_, v___x_1665_, v___x_1666_);
v_b_1668_ = l_LeanExport_Scan_pushNat(v___x_1667_, v_arg_1661_);
v___x_1669_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__22, &l_LeanExport_Scan_writeExprLine___closed__22_once, _init_l_LeanExport_Scan_writeExprLine___closed__22);
v___x_1670_ = lean_byte_array_size(v_b_1668_);
v___x_1671_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__23, &l_LeanExport_Scan_writeExprLine___closed__23_once, _init_l_LeanExport_Scan_writeExprLine___closed__23);
v___x_1672_ = lean_byte_array_copy_slice(v___x_1669_, v___x_1663_, v_b_1668_, v___x_1670_, v___x_1671_, v___x_1666_);
v_b_1673_ = l_LeanExport_Scan_pushNat(v___x_1672_, v_fn_1660_);
v___x_1674_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1675_ = lean_byte_array_size(v_b_1673_);
v___x_1676_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__17, &l_LeanExport_Scan_writeExprLine___closed__17_once, _init_l_LeanExport_Scan_writeExprLine___closed__17);
v___x_1677_ = lean_byte_array_copy_slice(v___x_1674_, v___x_1663_, v_b_1673_, v___x_1675_, v___x_1676_, v___x_1666_);
v___x_1678_ = l_LeanExport_Scan_pushNat(v___x_1677_, v_i_1600_);
v___x_1679_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1680_ = lean_byte_array_size(v___x_1678_);
v___x_1681_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1682_ = lean_byte_array_copy_slice(v___x_1679_, v___x_1663_, v___x_1678_, v___x_1680_, v___x_1681_, v___x_1666_);
return v___x_1682_;
}
case 4:
{
lean_object* v_name_1683_; uint8_t v_binderInfo_1684_; lean_object* v_type_1685_; lean_object* v_body_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; uint8_t v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v_b_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v_b_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v_b_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v_name_1683_ = lean_ctor_get(v_r_1601_, 0);
v_binderInfo_1684_ = lean_ctor_get_uint8(v_r_1601_, sizeof(void*)*3);
v_type_1685_ = lean_ctor_get(v_r_1601_, 1);
v_body_1686_ = lean_ctor_get(v_r_1601_, 2);
v___x_1687_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1688_ = lean_unsigned_to_nat(0u);
v___x_1689_ = lean_byte_array_size(v_b_1602_);
v___x_1690_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1691_ = 0;
v___x_1692_ = lean_byte_array_copy_slice(v___x_1687_, v___x_1688_, v_b_1602_, v___x_1689_, v___x_1690_, v___x_1691_);
v___x_1693_ = l_LeanExport_Scan_pushNat(v___x_1692_, v_i_1600_);
v___x_1694_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__25, &l_LeanExport_Scan_writeExprLine___closed__25_once, _init_l_LeanExport_Scan_writeExprLine___closed__25);
v___x_1695_ = lean_byte_array_size(v___x_1693_);
v___x_1696_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__26, &l_LeanExport_Scan_writeExprLine___closed__26_once, _init_l_LeanExport_Scan_writeExprLine___closed__26);
v___x_1697_ = lean_byte_array_copy_slice(v___x_1694_, v___x_1688_, v___x_1693_, v___x_1695_, v___x_1696_, v___x_1691_);
v___x_1698_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__1, &l_LeanExport_Scan_pushBinder___closed__1_once, _init_l_LeanExport_Scan_pushBinder___closed__1);
v___x_1699_ = lean_byte_array_size(v___x_1697_);
v___x_1700_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__2, &l_LeanExport_Scan_pushBinder___closed__2_once, _init_l_LeanExport_Scan_pushBinder___closed__2);
v___x_1701_ = lean_byte_array_copy_slice(v___x_1698_, v___x_1688_, v___x_1697_, v___x_1699_, v___x_1700_, v___x_1691_);
v___x_1702_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_binderInfo_1684_);
v_b_1703_ = l_LeanExport_Scan_pushStr(v___x_1701_, v___x_1702_);
lean_dec_ref(v___x_1702_);
v___x_1704_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1705_ = lean_byte_array_size(v_b_1703_);
v___x_1706_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__5, &l_LeanExport_Scan_pushBinder___closed__5_once, _init_l_LeanExport_Scan_pushBinder___closed__5);
v___x_1707_ = lean_byte_array_copy_slice(v___x_1704_, v___x_1688_, v_b_1703_, v___x_1705_, v___x_1706_, v___x_1691_);
v_b_1708_ = l_LeanExport_Scan_pushNat(v___x_1707_, v_body_1686_);
v___x_1709_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1710_ = lean_byte_array_size(v_b_1708_);
v___x_1711_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1712_ = lean_byte_array_copy_slice(v___x_1709_, v___x_1688_, v_b_1708_, v___x_1710_, v___x_1711_, v___x_1691_);
v_b_1713_ = l_LeanExport_Scan_pushNat(v___x_1712_, v_name_1683_);
v___x_1714_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1715_ = lean_byte_array_size(v_b_1713_);
v___x_1716_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1717_ = lean_byte_array_copy_slice(v___x_1714_, v___x_1688_, v_b_1713_, v___x_1715_, v___x_1716_, v___x_1691_);
v___x_1718_ = l_LeanExport_Scan_pushNat(v___x_1717_, v_type_1685_);
v___x_1719_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1720_ = lean_byte_array_size(v___x_1718_);
v___x_1721_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1722_ = lean_byte_array_copy_slice(v___x_1719_, v___x_1688_, v___x_1718_, v___x_1720_, v___x_1721_, v___x_1691_);
return v___x_1722_;
}
case 5:
{
lean_object* v_name_1723_; uint8_t v_binderInfo_1724_; lean_object* v_type_1725_; lean_object* v_body_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v_b_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v_b_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v_b_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v_b_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_name_1723_ = lean_ctor_get(v_r_1601_, 0);
v_binderInfo_1724_ = lean_ctor_get_uint8(v_r_1601_, sizeof(void*)*3);
v_type_1725_ = lean_ctor_get(v_r_1601_, 1);
v_body_1726_ = lean_ctor_get(v_r_1601_, 2);
v___x_1727_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__28, &l_LeanExport_Scan_writeExprLine___closed__28_once, _init_l_LeanExport_Scan_writeExprLine___closed__28);
v___x_1728_ = lean_unsigned_to_nat(0u);
v___x_1729_ = lean_byte_array_size(v_b_1602_);
v___x_1730_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__29, &l_LeanExport_Scan_writeExprLine___closed__29_once, _init_l_LeanExport_Scan_writeExprLine___closed__29);
v___x_1731_ = 0;
v___x_1732_ = lean_byte_array_copy_slice(v___x_1727_, v___x_1728_, v_b_1602_, v___x_1729_, v___x_1730_, v___x_1731_);
v___x_1733_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_binderInfo_1724_);
v_b_1734_ = l_LeanExport_Scan_pushStr(v___x_1732_, v___x_1733_);
lean_dec_ref(v___x_1733_);
v___x_1735_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1736_ = lean_byte_array_size(v_b_1734_);
v___x_1737_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__5, &l_LeanExport_Scan_pushBinder___closed__5_once, _init_l_LeanExport_Scan_pushBinder___closed__5);
v___x_1738_ = lean_byte_array_copy_slice(v___x_1735_, v___x_1728_, v_b_1734_, v___x_1736_, v___x_1737_, v___x_1731_);
v_b_1739_ = l_LeanExport_Scan_pushNat(v___x_1738_, v_body_1726_);
v___x_1740_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1741_ = lean_byte_array_size(v_b_1739_);
v___x_1742_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1743_ = lean_byte_array_copy_slice(v___x_1740_, v___x_1728_, v_b_1739_, v___x_1741_, v___x_1742_, v___x_1731_);
v_b_1744_ = l_LeanExport_Scan_pushNat(v___x_1743_, v_name_1723_);
v___x_1745_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1746_ = lean_byte_array_size(v_b_1744_);
v___x_1747_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1748_ = lean_byte_array_copy_slice(v___x_1745_, v___x_1728_, v_b_1744_, v___x_1746_, v___x_1747_, v___x_1731_);
v_b_1749_ = l_LeanExport_Scan_pushNat(v___x_1748_, v_type_1725_);
v___x_1750_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1751_ = lean_byte_array_size(v_b_1749_);
v___x_1752_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__17, &l_LeanExport_Scan_writeExprLine___closed__17_once, _init_l_LeanExport_Scan_writeExprLine___closed__17);
v___x_1753_ = lean_byte_array_copy_slice(v___x_1750_, v___x_1728_, v_b_1749_, v___x_1751_, v___x_1752_, v___x_1731_);
v___x_1754_ = l_LeanExport_Scan_pushNat(v___x_1753_, v_i_1600_);
v___x_1755_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1756_ = lean_byte_array_size(v___x_1754_);
v___x_1757_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1758_ = lean_byte_array_copy_slice(v___x_1755_, v___x_1728_, v___x_1754_, v___x_1756_, v___x_1757_, v___x_1731_);
return v___x_1758_;
}
case 6:
{
lean_object* v_name_1759_; lean_object* v_type_1760_; lean_object* v_value_1761_; lean_object* v_body_1762_; uint8_t v_nondep_1763_; lean_object* v___y_1765_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; uint8_t v___x_1786_; lean_object* v___x_1787_; lean_object* v_b_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v_b_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v_b_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v_name_1759_ = lean_ctor_get(v_r_1601_, 0);
v_type_1760_ = lean_ctor_get(v_r_1601_, 1);
v_value_1761_ = lean_ctor_get(v_r_1601_, 2);
v_body_1762_ = lean_ctor_get(v_r_1601_, 3);
v_nondep_1763_ = lean_ctor_get_uint8(v_r_1601_, sizeof(void*)*4);
v___x_1782_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = lean_byte_array_size(v_b_1602_);
v___x_1785_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1786_ = 0;
v___x_1787_ = lean_byte_array_copy_slice(v___x_1782_, v___x_1783_, v_b_1602_, v___x_1784_, v___x_1785_, v___x_1786_);
v_b_1788_ = l_LeanExport_Scan_pushNat(v___x_1787_, v_i_1600_);
v___x_1789_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__31, &l_LeanExport_Scan_writeExprLine___closed__31_once, _init_l_LeanExport_Scan_writeExprLine___closed__31);
v___x_1790_ = lean_byte_array_size(v_b_1788_);
v___x_1791_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__32, &l_LeanExport_Scan_writeExprLine___closed__32_once, _init_l_LeanExport_Scan_writeExprLine___closed__32);
v___x_1792_ = lean_byte_array_copy_slice(v___x_1789_, v___x_1783_, v_b_1788_, v___x_1790_, v___x_1791_, v___x_1786_);
v_b_1793_ = l_LeanExport_Scan_pushNat(v___x_1792_, v_body_1762_);
v___x_1794_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1795_ = lean_byte_array_size(v_b_1793_);
v___x_1796_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1797_ = lean_byte_array_copy_slice(v___x_1794_, v___x_1783_, v_b_1793_, v___x_1795_, v___x_1796_, v___x_1786_);
v_b_1798_ = l_LeanExport_Scan_pushNat(v___x_1797_, v_name_1759_);
v___x_1799_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__34, &l_LeanExport_Scan_writeExprLine___closed__34_once, _init_l_LeanExport_Scan_writeExprLine___closed__34);
v___x_1800_ = lean_byte_array_size(v_b_1798_);
v___x_1801_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__35, &l_LeanExport_Scan_writeExprLine___closed__35_once, _init_l_LeanExport_Scan_writeExprLine___closed__35);
v___x_1802_ = lean_byte_array_copy_slice(v___x_1799_, v___x_1783_, v_b_1798_, v___x_1800_, v___x_1801_, v___x_1786_);
if (v_nondep_1763_ == 0)
{
lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1803_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_1804_ = lean_byte_array_size(v___x_1802_);
v___x_1805_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_1806_ = lean_byte_array_copy_slice(v___x_1803_, v___x_1783_, v___x_1802_, v___x_1804_, v___x_1805_, v_nondep_1763_);
v___y_1765_ = v___x_1806_;
goto v___jp_1764_;
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1807_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_1808_ = lean_byte_array_size(v___x_1802_);
v___x_1809_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_1810_ = lean_byte_array_copy_slice(v___x_1807_, v___x_1783_, v___x_1802_, v___x_1808_, v___x_1809_, v___x_1786_);
v___y_1765_ = v___x_1810_;
goto v___jp_1764_;
}
v___jp_1764_:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; lean_object* v___x_1771_; lean_object* v_b_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v___x_1766_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1767_ = lean_unsigned_to_nat(0u);
v___x_1768_ = lean_byte_array_size(v___y_1765_);
v___x_1769_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1770_ = 0;
v___x_1771_ = lean_byte_array_copy_slice(v___x_1766_, v___x_1767_, v___y_1765_, v___x_1768_, v___x_1769_, v___x_1770_);
v_b_1772_ = l_LeanExport_Scan_pushNat(v___x_1771_, v_type_1760_);
v___x_1773_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1774_ = lean_byte_array_size(v_b_1772_);
v___x_1775_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1776_ = lean_byte_array_copy_slice(v___x_1773_, v___x_1767_, v_b_1772_, v___x_1774_, v___x_1775_, v___x_1770_);
v___x_1777_ = l_LeanExport_Scan_pushNat(v___x_1776_, v_value_1761_);
v___x_1778_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1779_ = lean_byte_array_size(v___x_1777_);
v___x_1780_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1781_ = lean_byte_array_copy_slice(v___x_1778_, v___x_1767_, v___x_1777_, v___x_1779_, v___x_1780_, v___x_1770_);
return v___x_1781_;
}
}
case 7:
{
lean_object* v_typeName_1811_; lean_object* v_idx_1812_; lean_object* v_struct_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; uint8_t v___x_1818_; lean_object* v___x_1819_; lean_object* v_b_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v_b_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v_b_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
v_typeName_1811_ = lean_ctor_get(v_r_1601_, 0);
v_idx_1812_ = lean_ctor_get(v_r_1601_, 1);
v_struct_1813_ = lean_ctor_get(v_r_1601_, 2);
v___x_1814_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1815_ = lean_unsigned_to_nat(0u);
v___x_1816_ = lean_byte_array_size(v_b_1602_);
v___x_1817_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1818_ = 0;
v___x_1819_ = lean_byte_array_copy_slice(v___x_1814_, v___x_1815_, v_b_1602_, v___x_1816_, v___x_1817_, v___x_1818_);
v_b_1820_ = l_LeanExport_Scan_pushNat(v___x_1819_, v_i_1600_);
v___x_1821_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__37, &l_LeanExport_Scan_writeExprLine___closed__37_once, _init_l_LeanExport_Scan_writeExprLine___closed__37);
v___x_1822_ = lean_byte_array_size(v_b_1820_);
v___x_1823_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__38, &l_LeanExport_Scan_writeExprLine___closed__38_once, _init_l_LeanExport_Scan_writeExprLine___closed__38);
v___x_1824_ = lean_byte_array_copy_slice(v___x_1821_, v___x_1815_, v_b_1820_, v___x_1822_, v___x_1823_, v___x_1818_);
v_b_1825_ = l_LeanExport_Scan_pushNat(v___x_1824_, v_idx_1812_);
v___x_1826_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__40, &l_LeanExport_Scan_writeExprLine___closed__40_once, _init_l_LeanExport_Scan_writeExprLine___closed__40);
v___x_1827_ = lean_byte_array_size(v_b_1825_);
v___x_1828_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__41, &l_LeanExport_Scan_writeExprLine___closed__41_once, _init_l_LeanExport_Scan_writeExprLine___closed__41);
v___x_1829_ = lean_byte_array_copy_slice(v___x_1826_, v___x_1815_, v_b_1825_, v___x_1827_, v___x_1828_, v___x_1818_);
v_b_1830_ = l_LeanExport_Scan_pushNat(v___x_1829_, v_struct_1813_);
v___x_1831_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__43, &l_LeanExport_Scan_writeExprLine___closed__43_once, _init_l_LeanExport_Scan_writeExprLine___closed__43);
v___x_1832_ = lean_byte_array_size(v_b_1830_);
v___x_1833_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__44, &l_LeanExport_Scan_writeExprLine___closed__44_once, _init_l_LeanExport_Scan_writeExprLine___closed__44);
v___x_1834_ = lean_byte_array_copy_slice(v___x_1831_, v___x_1815_, v_b_1830_, v___x_1832_, v___x_1833_, v___x_1818_);
v___x_1835_ = l_LeanExport_Scan_pushNat(v___x_1834_, v_typeName_1811_);
v___x_1836_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1837_ = lean_byte_array_size(v___x_1835_);
v___x_1838_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1839_ = lean_byte_array_copy_slice(v___x_1836_, v___x_1815_, v___x_1835_, v___x_1837_, v___x_1838_, v___x_1818_);
return v___x_1839_;
}
case 8:
{
lean_object* v_n_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; uint8_t v___x_1845_; lean_object* v___x_1846_; lean_object* v_b_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v_n_1840_ = lean_ctor_get(v_r_1601_, 0);
v___x_1841_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1842_ = lean_unsigned_to_nat(0u);
v___x_1843_ = lean_byte_array_size(v_b_1602_);
v___x_1844_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1845_ = 0;
v___x_1846_ = lean_byte_array_copy_slice(v___x_1841_, v___x_1842_, v_b_1602_, v___x_1843_, v___x_1844_, v___x_1845_);
v_b_1847_ = l_LeanExport_Scan_pushNat(v___x_1846_, v_i_1600_);
v___x_1848_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__46, &l_LeanExport_Scan_writeExprLine___closed__46_once, _init_l_LeanExport_Scan_writeExprLine___closed__46);
v___x_1849_ = lean_byte_array_size(v_b_1847_);
v___x_1850_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__47, &l_LeanExport_Scan_writeExprLine___closed__47_once, _init_l_LeanExport_Scan_writeExprLine___closed__47);
v___x_1851_ = lean_byte_array_copy_slice(v___x_1848_, v___x_1842_, v_b_1847_, v___x_1849_, v___x_1850_, v___x_1845_);
v___x_1852_ = l_LeanExport_Scan_pushNat(v___x_1851_, v_n_1840_);
v___x_1853_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__49, &l_LeanExport_Scan_writeExprLine___closed__49_once, _init_l_LeanExport_Scan_writeExprLine___closed__49);
v___x_1854_ = lean_byte_array_size(v___x_1852_);
v___x_1855_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__50, &l_LeanExport_Scan_writeExprLine___closed__50_once, _init_l_LeanExport_Scan_writeExprLine___closed__50);
v___x_1856_ = lean_byte_array_copy_slice(v___x_1853_, v___x_1842_, v___x_1852_, v___x_1854_, v___x_1855_, v___x_1845_);
return v___x_1856_;
}
case 9:
{
lean_object* v_s_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; uint8_t v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v_s_1857_ = lean_ctor_get(v_r_1601_, 0);
v___x_1858_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1859_ = lean_unsigned_to_nat(0u);
v___x_1860_ = lean_byte_array_size(v_b_1602_);
v___x_1861_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1862_ = 0;
v___x_1863_ = lean_byte_array_copy_slice(v___x_1858_, v___x_1859_, v_b_1602_, v___x_1860_, v___x_1861_, v___x_1862_);
v___x_1864_ = l_LeanExport_Scan_pushNat(v___x_1863_, v_i_1600_);
v___x_1865_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__52, &l_LeanExport_Scan_writeExprLine___closed__52_once, _init_l_LeanExport_Scan_writeExprLine___closed__52);
v___x_1866_ = lean_byte_array_size(v___x_1864_);
v___x_1867_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__53, &l_LeanExport_Scan_writeExprLine___closed__53_once, _init_l_LeanExport_Scan_writeExprLine___closed__53);
v___x_1868_ = lean_byte_array_copy_slice(v___x_1865_, v___x_1859_, v___x_1864_, v___x_1866_, v___x_1867_, v___x_1862_);
v___x_1869_ = l_LeanExport_Scan_pushStr(v___x_1868_, v_s_1857_);
v___x_1870_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1871_ = lean_byte_array_size(v___x_1869_);
v___x_1872_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1873_ = lean_byte_array_copy_slice(v___x_1870_, v___x_1859_, v___x_1869_, v___x_1871_, v___x_1872_, v___x_1862_);
return v___x_1873_;
}
default: 
{
lean_object* v_expr_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v_expr_1874_ = lean_ctor_get(v_r_1601_, 0);
v___x_1875_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__54));
v___x_1876_ = l_LeanExport_Scan_writeMdataLine(v_i_1600_, v___x_1875_, v_expr_1874_, v_b_1602_);
return v___x_1876_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeExprLine___boxed(lean_object* v_i_1877_, lean_object* v_r_1878_, lean_object* v_b_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_LeanExport_Scan_writeExprLine(v_i_1877_, v_r_1878_, v_b_1879_);
lean_dec_ref(v_r_1878_);
lean_dec(v_i_1877_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeDeclLine(lean_object* v_d_1881_, lean_object* v_b_1882_){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; uint8_t v___x_1888_; lean_object* v___x_1889_; 
v___x_1883_ = l_LeanExport_Scan_pushDecl(v_b_1882_, v_d_1881_);
v___x_1884_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1885_ = lean_unsigned_to_nat(0u);
v___x_1886_ = lean_byte_array_size(v___x_1883_);
v___x_1887_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1888_ = 0;
v___x_1889_ = lean_byte_array_copy_slice(v___x_1884_, v___x_1885_, v___x_1883_, v___x_1886_, v___x_1887_, v___x_1888_);
return v___x_1889_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLine___closed__1(void){
_start:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1891_ = ((lean_object*)(l_LeanExport_Scan_writeLine___closed__0));
v___x_1892_ = lean_string_to_utf8(v___x_1891_);
return v___x_1892_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLine___closed__2(void){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = lean_obj_once(&l_LeanExport_Scan_writeLine___closed__1, &l_LeanExport_Scan_writeLine___closed__1_once, _init_l_LeanExport_Scan_writeLine___closed__1);
v___x_1894_ = lean_byte_array_size(v___x_1893_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLine(lean_object* v_r_1895_, lean_object* v_b_1896_){
_start:
{
switch(lean_obj_tag(v_r_1895_))
{
case 0:
{
lean_object* v_i_1897_; lean_object* v_r_1898_; lean_object* v___x_1899_; 
v_i_1897_ = lean_ctor_get(v_r_1895_, 0);
lean_inc(v_i_1897_);
v_r_1898_ = lean_ctor_get(v_r_1895_, 1);
lean_inc_ref(v_r_1898_);
lean_dec_ref_known(v_r_1895_, 2);
v___x_1899_ = l_LeanExport_Scan_writeNameLine(v_i_1897_, v_r_1898_, v_b_1896_);
lean_dec_ref(v_r_1898_);
lean_dec(v_i_1897_);
return v___x_1899_;
}
case 1:
{
lean_object* v_i_1900_; lean_object* v_r_1901_; lean_object* v___x_1902_; 
v_i_1900_ = lean_ctor_get(v_r_1895_, 0);
lean_inc(v_i_1900_);
v_r_1901_ = lean_ctor_get(v_r_1895_, 1);
lean_inc_ref(v_r_1901_);
lean_dec_ref_known(v_r_1895_, 2);
v___x_1902_ = l_LeanExport_Scan_writeLevelLine(v_i_1900_, v_r_1901_, v_b_1896_);
lean_dec(v_i_1900_);
return v___x_1902_;
}
case 2:
{
lean_object* v_i_1903_; lean_object* v_r_1904_; lean_object* v___x_1905_; 
v_i_1903_ = lean_ctor_get(v_r_1895_, 0);
lean_inc(v_i_1903_);
v_r_1904_ = lean_ctor_get(v_r_1895_, 1);
lean_inc_ref(v_r_1904_);
lean_dec_ref_known(v_r_1895_, 2);
v___x_1905_ = l_LeanExport_Scan_writeExprLine(v_i_1903_, v_r_1904_, v_b_1896_);
lean_dec_ref(v_r_1904_);
lean_dec(v_i_1903_);
return v___x_1905_;
}
case 3:
{
lean_object* v_d_1906_; lean_object* v___x_1907_; 
v_d_1906_ = lean_ctor_get(v_r_1895_, 0);
lean_inc_ref(v_d_1906_);
lean_dec_ref_known(v_r_1895_, 1);
v___x_1907_ = l_LeanExport_Scan_writeDeclLine(v_d_1906_, v_b_1896_);
return v___x_1907_;
}
default: 
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; uint8_t v___x_1912_; lean_object* v___x_1913_; 
v___x_1908_ = lean_obj_once(&l_LeanExport_Scan_writeLine___closed__1, &l_LeanExport_Scan_writeLine___closed__1_once, _init_l_LeanExport_Scan_writeLine___closed__1);
v___x_1909_ = lean_unsigned_to_nat(0u);
v___x_1910_ = lean_byte_array_size(v_b_1896_);
v___x_1911_ = lean_obj_once(&l_LeanExport_Scan_writeLine___closed__2, &l_LeanExport_Scan_writeLine___closed__2_once, _init_l_LeanExport_Scan_writeLine___closed__2);
v___x_1912_ = 0;
v___x_1913_ = lean_byte_array_copy_slice(v___x_1908_, v___x_1909_, v_b_1896_, v___x_1910_, v___x_1911_, v___x_1912_);
return v___x_1913_;
}
}
}
}
lean_object* runtime_initialize_LeanExport_Scan_Records(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_LeanExport_Scan_Writer(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_LeanExport_Scan_Records(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_LeanExport_Scan_Writer(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_LeanExport_Scan_Records(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanExport_Scan_Writer(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_LeanExport_Scan_Records(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanExport_Scan_Writer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_LeanExport_Scan_Writer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_LeanExport_Scan_Writer(builtin);
}
#ifdef __cplusplus
}
#endif
