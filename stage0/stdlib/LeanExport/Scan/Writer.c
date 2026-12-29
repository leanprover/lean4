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
lean_object* l_Nat_reprFast(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_div(uint64_t, uint64_t);
uint64_t lean_uint64_mod(uint64_t, uint64_t);
uint8_t lean_uint64_to_uint8(uint64_t);
uint8_t lean_uint8_add(uint8_t, uint8_t);
uint8_t lean_uint8_of_nat(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
uint8_t lean_uint8_mod(uint8_t, uint8_t);
uint8_t lean_uint8_shift_right(uint8_t, uint8_t);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigits64(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDigits64___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHexFrom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHexFrom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHex___boxed(lean_object*, lean_object*);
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
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "{\"byteArrayVal\":"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__54 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__54_value;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__55;
static lean_once_cell_t l_LeanExport_Scan_writeExprLine___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_Scan_writeExprLine___closed__56;
static const lean_string_object l_LeanExport_Scan_writeExprLine___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{}"};
static const lean_object* l_LeanExport_Scan_writeExprLine___closed__57 = (const lean_object*)&l_LeanExport_Scan_writeExprLine___closed__57_value;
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
static lean_object* _init_l_LeanExport_Scan_pushNat___closed__0(void){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lean_cstr_to_nat("18446744073709551616");
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNat(lean_object* v_b_35_, lean_object* v_n_36_){
_start:
{
lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_37_ = lean_unsigned_to_nat(10u);
v___x_38_ = lean_nat_dec_lt(v_n_36_, v___x_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_39_ = lean_obj_once(&l_LeanExport_Scan_pushNat___closed__0, &l_LeanExport_Scan_pushNat___closed__0_once, _init_l_LeanExport_Scan_pushNat___closed__0);
v___x_40_ = lean_nat_dec_lt(v_n_36_, v___x_39_);
if (v___x_40_ == 0)
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_41_ = l_Nat_reprFast(v_n_36_);
v___x_42_ = lean_string_to_utf8(v___x_41_);
v___x_43_ = lean_unsigned_to_nat(0u);
v___x_44_ = lean_byte_array_size(v_b_35_);
v___x_45_ = lean_byte_array_size(v___x_42_);
v___x_46_ = lean_byte_array_copy_slice(v___x_42_, v___x_43_, v_b_35_, v___x_44_, v___x_45_, v___x_40_);
lean_dec_ref(v___x_42_);
return v___x_46_;
}
else
{
uint64_t v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_47_ = lean_uint64_of_nat(v_n_36_);
v___x_48_ = lean_unsigned_to_nat(20u);
v___x_49_ = l_LeanExport_Scan_pushDigits64(v_b_35_, v___x_47_, v___x_48_);
return v___x_49_;
}
}
else
{
uint8_t v___x_50_; uint8_t v___x_51_; uint8_t v___x_52_; lean_object* v___x_53_; 
v___x_50_ = 48;
v___x_51_ = lean_uint8_of_nat(v_n_36_);
v___x_52_ = lean_uint8_add(v___x_50_, v___x_51_);
v___x_53_ = lean_byte_array_push(v_b_35_, v___x_52_);
return v___x_53_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNat___boxed(lean_object* v_b_54_, lean_object* v_n_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_LeanExport_Scan_pushNat(v_b_54_, v_n_55_);
lean_dec(v_n_55_);
return v_res_56_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__1(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = ((lean_object*)(l_LeanExport_Scan_pushBool___closed__0));
v___x_59_ = lean_string_to_utf8(v___x_58_);
return v___x_59_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__2(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_61_ = lean_byte_array_size(v___x_60_);
return v___x_61_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__4(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = ((lean_object*)(l_LeanExport_Scan_pushBool___closed__3));
v___x_64_ = lean_string_to_utf8(v___x_63_);
return v___x_64_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBool___closed__5(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_66_ = lean_byte_array_size(v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBool(lean_object* v_b_67_, uint8_t v_x_68_){
_start:
{
if (v_x_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_69_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_70_ = lean_unsigned_to_nat(0u);
v___x_71_ = lean_byte_array_size(v_b_67_);
v___x_72_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_73_ = lean_byte_array_copy_slice(v___x_69_, v___x_70_, v_b_67_, v___x_71_, v___x_72_, v_x_68_);
return v___x_73_;
}
else
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; uint8_t v___x_78_; lean_object* v___x_79_; 
v___x_74_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = lean_byte_array_size(v_b_67_);
v___x_77_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_78_ = 0;
v___x_79_ = lean_byte_array_copy_slice(v___x_74_, v___x_75_, v_b_67_, v___x_76_, v___x_77_, v___x_78_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBool___boxed(lean_object* v_b_80_, lean_object* v_x_81_){
_start:
{
uint8_t v_x_boxed_82_; lean_object* v_res_83_; 
v_x_boxed_82_ = lean_unbox(v_x_81_);
v_res_83_ = l_LeanExport_Scan_pushBool(v_b_80_, v_x_boxed_82_);
return v_res_83_;
}
}
LEAN_EXPORT uint8_t l_LeanExport_Scan_hexDigit(uint8_t v_n_84_){
_start:
{
uint8_t v___x_85_; uint8_t v___x_86_; 
v___x_85_ = 10;
v___x_86_ = lean_uint8_dec_lt(v_n_84_, v___x_85_);
if (v___x_86_ == 0)
{
uint8_t v___x_87_; uint8_t v___x_88_; 
v___x_87_ = 87;
v___x_88_ = lean_uint8_add(v___x_87_, v_n_84_);
return v___x_88_;
}
else
{
uint8_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 48;
v___x_90_ = lean_uint8_add(v___x_89_, v_n_84_);
return v___x_90_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_hexDigit___boxed(lean_object* v_n_91_){
_start:
{
uint8_t v_n_boxed_92_; uint8_t v_res_93_; lean_object* v_r_94_; 
v_n_boxed_92_ = lean_unbox(v_n_91_);
v_res_93_ = l_LeanExport_Scan_hexDigit(v_n_boxed_92_);
v_r_94_ = lean_box(v_res_93_);
return v_r_94_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushEscaped___closed__1(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = ((lean_object*)(l_LeanExport_Scan_pushEscaped___closed__0));
v___x_97_ = lean_string_to_utf8(v___x_96_);
return v___x_97_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushEscaped___closed__2(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_obj_once(&l_LeanExport_Scan_pushEscaped___closed__1, &l_LeanExport_Scan_pushEscaped___closed__1_once, _init_l_LeanExport_Scan_pushEscaped___closed__1);
v___x_99_ = lean_byte_array_size(v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushEscaped(lean_object* v_b_100_, lean_object* v_s_101_, lean_object* v_i_102_){
_start:
{
lean_object* v___y_104_; lean_object* v___y_109_; uint8_t v___y_110_; lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_112_ = lean_string_utf8_byte_size(v_s_101_);
v___x_113_ = lean_nat_dec_lt(v_i_102_, v___x_112_);
if (v___x_113_ == 0)
{
lean_dec(v_i_102_);
return v_b_100_;
}
else
{
uint8_t v_c_114_; uint8_t v___x_115_; uint8_t v___x_116_; 
lean_inc(v_i_102_);
v_c_114_ = lean_string_get_byte_fast(v_s_101_, v_i_102_);
v___x_115_ = 34;
v___x_116_ = lean_uint8_dec_eq(v_c_114_, v___x_115_);
if (v___x_116_ == 0)
{
uint8_t v___x_117_; uint8_t v___x_118_; 
v___x_117_ = 92;
v___x_118_ = lean_uint8_dec_eq(v_c_114_, v___x_117_);
if (v___x_118_ == 0)
{
uint8_t v___x_119_; uint8_t v___x_120_; 
v___x_119_ = 32;
v___x_120_ = lean_uint8_dec_lt(v_c_114_, v___x_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; 
v___x_121_ = lean_byte_array_push(v_b_100_, v_c_114_);
v___y_104_ = v___x_121_;
goto v___jp_103_;
}
else
{
uint8_t v___x_122_; uint8_t v___x_123_; 
v___x_122_ = 10;
v___x_123_ = lean_uint8_dec_eq(v_c_114_, v___x_122_);
if (v___x_123_ == 0)
{
uint8_t v___x_124_; uint8_t v___x_125_; 
v___x_124_ = 13;
v___x_125_ = lean_uint8_dec_eq(v_c_114_, v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v___x_131_; uint8_t v___y_133_; uint8_t v___x_141_; uint8_t v___x_142_; uint8_t v___x_143_; 
v___x_126_ = lean_obj_once(&l_LeanExport_Scan_pushEscaped___closed__1, &l_LeanExport_Scan_pushEscaped___closed__1_once, _init_l_LeanExport_Scan_pushEscaped___closed__1);
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_byte_array_size(v_b_100_);
v___x_129_ = lean_obj_once(&l_LeanExport_Scan_pushEscaped___closed__2, &l_LeanExport_Scan_pushEscaped___closed__2_once, _init_l_LeanExport_Scan_pushEscaped___closed__2);
v___x_130_ = lean_byte_array_copy_slice(v___x_126_, v___x_127_, v_b_100_, v___x_128_, v___x_129_, v___x_125_);
v___x_131_ = 16;
v___x_141_ = 4;
v___x_142_ = lean_uint8_shift_right(v_c_114_, v___x_141_);
v___x_143_ = lean_uint8_dec_lt(v___x_142_, v___x_122_);
if (v___x_143_ == 0)
{
uint8_t v___x_144_; uint8_t v___x_145_; 
v___x_144_ = 87;
v___x_145_ = lean_uint8_add(v___x_144_, v___x_142_);
v___y_133_ = v___x_145_;
goto v___jp_132_;
}
else
{
uint8_t v___x_146_; uint8_t v___x_147_; 
v___x_146_ = 48;
v___x_147_ = lean_uint8_add(v___x_146_, v___x_142_);
v___y_133_ = v___x_147_;
goto v___jp_132_;
}
v___jp_132_:
{
lean_object* v___x_134_; uint8_t v___x_135_; uint8_t v___x_136_; 
v___x_134_ = lean_byte_array_push(v___x_130_, v___y_133_);
v___x_135_ = lean_uint8_mod(v_c_114_, v___x_131_);
v___x_136_ = lean_uint8_dec_lt(v___x_135_, v___x_122_);
if (v___x_136_ == 0)
{
uint8_t v___x_137_; uint8_t v___x_138_; 
v___x_137_ = 87;
v___x_138_ = lean_uint8_add(v___x_137_, v___x_135_);
v___y_109_ = v___x_134_;
v___y_110_ = v___x_138_;
goto v___jp_108_;
}
else
{
uint8_t v___x_139_; uint8_t v___x_140_; 
v___x_139_ = 48;
v___x_140_ = lean_uint8_add(v___x_139_, v___x_135_);
v___y_109_ = v___x_134_;
v___y_110_ = v___x_140_;
goto v___jp_108_;
}
}
}
else
{
lean_object* v___x_148_; uint8_t v___x_149_; lean_object* v___x_150_; 
v___x_148_ = lean_byte_array_push(v_b_100_, v___x_117_);
v___x_149_ = 114;
v___x_150_ = lean_byte_array_push(v___x_148_, v___x_149_);
v___y_104_ = v___x_150_;
goto v___jp_103_;
}
}
else
{
lean_object* v___x_151_; uint8_t v___x_152_; lean_object* v___x_153_; 
v___x_151_ = lean_byte_array_push(v_b_100_, v___x_117_);
v___x_152_ = 110;
v___x_153_ = lean_byte_array_push(v___x_151_, v___x_152_);
v___y_104_ = v___x_153_;
goto v___jp_103_;
}
}
}
else
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = lean_byte_array_push(v_b_100_, v___x_117_);
v___x_155_ = lean_byte_array_push(v___x_154_, v___x_117_);
v___y_104_ = v___x_155_;
goto v___jp_103_;
}
}
else
{
uint8_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = 92;
v___x_157_ = lean_byte_array_push(v_b_100_, v___x_156_);
v___x_158_ = lean_byte_array_push(v___x_157_, v___x_115_);
v___y_104_ = v___x_158_;
goto v___jp_103_;
}
}
v___jp_103_:
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = lean_nat_add(v_i_102_, v___x_105_);
lean_dec(v_i_102_);
v_b_100_ = v___y_104_;
v_i_102_ = v___x_106_;
goto _start;
}
v___jp_108_:
{
lean_object* v___x_111_; 
v___x_111_ = lean_byte_array_push(v___y_109_, v___y_110_);
v___y_104_ = v___x_111_;
goto v___jp_103_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushEscaped___boxed(lean_object* v_b_159_, lean_object* v_s_160_, lean_object* v_i_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_LeanExport_Scan_pushEscaped(v_b_159_, v_s_160_, v_i_161_);
lean_dec_ref(v_s_160_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushStr(lean_object* v_b_163_, lean_object* v_s_164_){
_start:
{
uint8_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_165_ = 34;
v___x_166_ = lean_byte_array_push(v_b_163_, v___x_165_);
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = l_LeanExport_Scan_pushEscaped(v___x_166_, v_s_164_, v___x_167_);
v___x_169_ = lean_byte_array_push(v___x_168_, v___x_165_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushStr___boxed(lean_object* v_b_170_, lean_object* v_s_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_LeanExport_Scan_pushStr(v_b_170_, v_s_171_);
lean_dec_ref(v_s_171_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHexFrom(lean_object* v_b_173_, lean_object* v_a_174_, lean_object* v_i_175_){
_start:
{
lean_object* v___y_177_; uint8_t v___y_178_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_183_ = lean_byte_array_size(v_a_174_);
v___x_184_ = lean_nat_dec_lt(v_i_175_, v___x_183_);
if (v___x_184_ == 0)
{
lean_dec(v_i_175_);
return v_b_173_;
}
else
{
uint8_t v___x_185_; uint8_t v___x_186_; uint8_t v___y_188_; uint8_t v___x_197_; uint8_t v___x_198_; uint8_t v___x_199_; uint8_t v___x_200_; 
v___x_185_ = lean_byte_array_fget(v_a_174_, v_i_175_);
v___x_186_ = 16;
v___x_197_ = 4;
v___x_198_ = lean_uint8_shift_right(v___x_185_, v___x_197_);
v___x_199_ = 10;
v___x_200_ = lean_uint8_dec_lt(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
uint8_t v___x_201_; uint8_t v___x_202_; 
v___x_201_ = 87;
v___x_202_ = lean_uint8_add(v___x_201_, v___x_198_);
v___y_188_ = v___x_202_;
goto v___jp_187_;
}
else
{
uint8_t v___x_203_; uint8_t v___x_204_; 
v___x_203_ = 48;
v___x_204_ = lean_uint8_add(v___x_203_, v___x_198_);
v___y_188_ = v___x_204_;
goto v___jp_187_;
}
v___jp_187_:
{
lean_object* v___x_189_; uint8_t v___x_190_; uint8_t v___x_191_; uint8_t v___x_192_; 
v___x_189_ = lean_byte_array_push(v_b_173_, v___y_188_);
v___x_190_ = lean_uint8_mod(v___x_185_, v___x_186_);
v___x_191_ = 10;
v___x_192_ = lean_uint8_dec_lt(v___x_190_, v___x_191_);
if (v___x_192_ == 0)
{
uint8_t v___x_193_; uint8_t v___x_194_; 
v___x_193_ = 87;
v___x_194_ = lean_uint8_add(v___x_193_, v___x_190_);
v___y_177_ = v___x_189_;
v___y_178_ = v___x_194_;
goto v___jp_176_;
}
else
{
uint8_t v___x_195_; uint8_t v___x_196_; 
v___x_195_ = 48;
v___x_196_ = lean_uint8_add(v___x_195_, v___x_190_);
v___y_177_ = v___x_189_;
v___y_178_ = v___x_196_;
goto v___jp_176_;
}
}
}
v___jp_176_:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = lean_byte_array_push(v___y_177_, v___y_178_);
v___x_180_ = lean_unsigned_to_nat(1u);
v___x_181_ = lean_nat_add(v_i_175_, v___x_180_);
lean_dec(v_i_175_);
v_b_173_ = v___x_179_;
v_i_175_ = v___x_181_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHexFrom___boxed(lean_object* v_b_205_, lean_object* v_a_206_, lean_object* v_i_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_LeanExport_Scan_pushHexFrom(v_b_205_, v_a_206_, v_i_207_);
lean_dec_ref(v_a_206_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHex(lean_object* v_b_209_, lean_object* v_a_210_){
_start:
{
uint8_t v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_211_ = 34;
v___x_212_ = lean_byte_array_push(v_b_209_, v___x_211_);
v___x_213_ = lean_unsigned_to_nat(0u);
v___x_214_ = l_LeanExport_Scan_pushHexFrom(v___x_212_, v_a_210_, v___x_213_);
v___x_215_ = lean_byte_array_push(v___x_214_, v___x_211_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHex___boxed(lean_object* v_b_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_LeanExport_Scan_pushHex(v_b_216_, v_a_217_);
lean_dec_ref(v_a_217_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatListRest(lean_object* v_b_219_, lean_object* v_x_220_){
_start:
{
if (!lean_is_scalar(v_x_220_))
{
lean_object* v_head_221_; lean_object* v_tail_222_; uint8_t v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v_head_221_ = lean_ctor_get(v_x_220_, 0);
v_tail_222_ = lean_ctor_get(v_x_220_, 1);
v___x_223_ = 44;
v___x_224_ = lean_byte_array_push(v_b_219_, v___x_223_);
v___x_225_ = l_LeanExport_Scan_pushNat(v___x_224_, v_head_221_);
v_b_219_ = v___x_225_;
v_x_220_ = v_tail_222_;
goto _start;
}
else
{
return v_b_219_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatListRest___boxed(lean_object* v_b_227_, lean_object* v_x_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_LeanExport_Scan_pushNatListRest(v_b_227_, v_x_228_);
lean_dec(v_x_228_);
return v_res_229_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushNatList___closed__1(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = ((lean_object*)(l_LeanExport_Scan_pushNatList___closed__0));
v___x_232_ = lean_string_to_utf8(v___x_231_);
return v___x_232_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushNatList___closed__2(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_234_ = lean_byte_array_size(v___x_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatList(lean_object* v_b_235_, lean_object* v_x_236_){
_start:
{
if (!lean_is_scalar(v_x_236_))
{
lean_object* v_head_243_; lean_object* v_tail_244_; uint8_t v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v___x_249_; lean_object* v___x_250_; 
v_head_243_ = lean_ctor_get(v_x_236_, 0);
v_tail_244_ = lean_ctor_get(v_x_236_, 1);
v___x_245_ = 91;
v___x_246_ = lean_byte_array_push(v_b_235_, v___x_245_);
v___x_247_ = l_LeanExport_Scan_pushNat(v___x_246_, v_head_243_);
v___x_248_ = l_LeanExport_Scan_pushNatListRest(v___x_247_, v_tail_244_);
v___x_249_ = 93;
v___x_250_ = lean_byte_array_push(v___x_248_, v___x_249_);
return v___x_250_;
}
else
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; lean_object* v___x_242_; 
v___x_237_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = lean_byte_array_size(v_b_235_);
v___x_240_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_241_ = 0;
v___x_242_ = lean_byte_array_copy_slice(v___x_237_, v___x_238_, v_b_235_, v___x_239_, v___x_240_, v___x_241_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushNatList___boxed(lean_object* v_b_251_, lean_object* v_x_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_LeanExport_Scan_pushNatList(v_b_251_, v_x_252_);
lean_dec(v_x_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_spelling(uint8_t v_x_258_){
_start:
{
switch(v_x_258_)
{
case 0:
{
lean_object* v___x_259_; 
v___x_259_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__0));
return v___x_259_;
}
case 1:
{
lean_object* v___x_260_; 
v___x_260_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__1));
return v___x_260_;
}
case 2:
{
lean_object* v___x_261_; 
v___x_261_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__2));
return v___x_261_;
}
case 3:
{
lean_object* v___x_262_; 
v___x_262_ = ((lean_object*)(l_LeanExport_Scan_BinderInfoRec_spelling___closed__3));
return v___x_262_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_spelling___boxed(lean_object* v_x_263_){
_start:
{
uint8_t v_x_40__boxed_264_; lean_object* v_res_265_; 
v_x_40__boxed_264_ = lean_unbox(v_x_263_);
v_res_265_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_x_40__boxed_264_);
return v_res_265_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__1(void){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = ((lean_object*)(l_LeanExport_Scan_pushHints___closed__0));
v___x_268_ = lean_string_to_utf8(v___x_267_);
return v___x_268_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__2(void){
_start:
{
lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_269_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__1, &l_LeanExport_Scan_pushHints___closed__1_once, _init_l_LeanExport_Scan_pushHints___closed__1);
v___x_270_ = lean_byte_array_size(v___x_269_);
return v___x_270_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__4(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = ((lean_object*)(l_LeanExport_Scan_pushHints___closed__3));
v___x_273_ = lean_string_to_utf8(v___x_272_);
return v___x_273_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__5(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__4, &l_LeanExport_Scan_pushHints___closed__4_once, _init_l_LeanExport_Scan_pushHints___closed__4);
v___x_275_ = lean_byte_array_size(v___x_274_);
return v___x_275_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__7(void){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = ((lean_object*)(l_LeanExport_Scan_pushHints___closed__6));
v___x_278_ = lean_string_to_utf8(v___x_277_);
return v___x_278_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushHints___closed__8(void){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__7, &l_LeanExport_Scan_pushHints___closed__7_once, _init_l_LeanExport_Scan_pushHints___closed__7);
v___x_280_ = lean_byte_array_size(v___x_279_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHints(lean_object* v_b_281_, lean_object* v_x_282_){
_start:
{
if (!lean_is_scalar(v_x_282_))
{
lean_object* v_n_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; lean_object* v___x_304_; 
v_n_295_ = lean_ctor_get(v_x_282_, 0);
v___x_296_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__7, &l_LeanExport_Scan_pushHints___closed__7_once, _init_l_LeanExport_Scan_pushHints___closed__7);
v___x_297_ = lean_unsigned_to_nat(0u);
v___x_298_ = lean_byte_array_size(v_b_281_);
v___x_299_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__8, &l_LeanExport_Scan_pushHints___closed__8_once, _init_l_LeanExport_Scan_pushHints___closed__8);
v___x_300_ = 0;
v___x_301_ = lean_byte_array_copy_slice(v___x_296_, v___x_297_, v_b_281_, v___x_298_, v___x_299_, v___x_300_);
v___x_302_ = l_LeanExport_Scan_pushNat(v___x_301_, v_n_295_);
v___x_303_ = 125;
v___x_304_ = lean_byte_array_push(v___x_302_, v___x_303_);
return v___x_304_;
}
else
switch(lean_unbox(v_x_282_))
{
case 0:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; lean_object* v___x_288_; 
v___x_283_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__1, &l_LeanExport_Scan_pushHints___closed__1_once, _init_l_LeanExport_Scan_pushHints___closed__1);
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_byte_array_size(v_b_281_);
v___x_286_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__2, &l_LeanExport_Scan_pushHints___closed__2_once, _init_l_LeanExport_Scan_pushHints___closed__2);
v___x_287_ = 0;
v___x_288_ = lean_byte_array_copy_slice(v___x_283_, v___x_284_, v_b_281_, v___x_285_, v___x_286_, v___x_287_);
return v___x_288_;
}
case 1:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v___x_293_; lean_object* v___x_294_; 
v___x_289_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__4, &l_LeanExport_Scan_pushHints___closed__4_once, _init_l_LeanExport_Scan_pushHints___closed__4);
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = lean_byte_array_size(v_b_281_);
v___x_292_ = lean_obj_once(&l_LeanExport_Scan_pushHints___closed__5, &l_LeanExport_Scan_pushHints___closed__5_once, _init_l_LeanExport_Scan_pushHints___closed__5);
v___x_293_ = 0;
v___x_294_ = lean_byte_array_copy_slice(v___x_289_, v___x_290_, v_b_281_, v___x_291_, v___x_292_, v___x_293_);
return v___x_294_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushHints___boxed(lean_object* v_b_305_, lean_object* v_x_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_LeanExport_Scan_pushHints(v_b_305_, v_x_306_);
lean_dec(v_x_306_);
return v_res_307_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__1(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = ((lean_object*)(l_LeanExport_Scan_pushRule___closed__0));
v___x_310_ = lean_string_to_utf8(v___x_309_);
return v___x_310_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__2(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__1, &l_LeanExport_Scan_pushRule___closed__1_once, _init_l_LeanExport_Scan_pushRule___closed__1);
v___x_312_ = lean_byte_array_size(v___x_311_);
return v___x_312_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__4(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = ((lean_object*)(l_LeanExport_Scan_pushRule___closed__3));
v___x_315_ = lean_string_to_utf8(v___x_314_);
return v___x_315_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__5(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__4, &l_LeanExport_Scan_pushRule___closed__4_once, _init_l_LeanExport_Scan_pushRule___closed__4);
v___x_317_ = lean_byte_array_size(v___x_316_);
return v___x_317_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__7(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = ((lean_object*)(l_LeanExport_Scan_pushRule___closed__6));
v___x_320_ = lean_string_to_utf8(v___x_319_);
return v___x_320_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushRule___closed__8(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__7, &l_LeanExport_Scan_pushRule___closed__7_once, _init_l_LeanExport_Scan_pushRule___closed__7);
v___x_322_ = lean_byte_array_size(v___x_321_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRule(lean_object* v_b_323_, lean_object* v_r_324_){
_start:
{
lean_object* v_ctor_325_; lean_object* v_nfields_326_; lean_object* v_rhs_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; uint8_t v___x_332_; lean_object* v___x_333_; lean_object* v_b_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_b_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; uint8_t v___x_345_; lean_object* v___x_346_; 
v_ctor_325_ = lean_ctor_get(v_r_324_, 0);
v_nfields_326_ = lean_ctor_get(v_r_324_, 1);
v_rhs_327_ = lean_ctor_get(v_r_324_, 2);
v___x_328_ = lean_byte_array_size(v_b_323_);
v___x_329_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__1, &l_LeanExport_Scan_pushRule___closed__1_once, _init_l_LeanExport_Scan_pushRule___closed__1);
v___x_330_ = lean_unsigned_to_nat(0u);
v___x_331_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__2, &l_LeanExport_Scan_pushRule___closed__2_once, _init_l_LeanExport_Scan_pushRule___closed__2);
v___x_332_ = 0;
v___x_333_ = lean_byte_array_copy_slice(v___x_329_, v___x_330_, v_b_323_, v___x_328_, v___x_331_, v___x_332_);
v_b_334_ = l_LeanExport_Scan_pushNat(v___x_333_, v_ctor_325_);
v___x_335_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__4, &l_LeanExport_Scan_pushRule___closed__4_once, _init_l_LeanExport_Scan_pushRule___closed__4);
v___x_336_ = lean_byte_array_size(v_b_334_);
v___x_337_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__5, &l_LeanExport_Scan_pushRule___closed__5_once, _init_l_LeanExport_Scan_pushRule___closed__5);
v___x_338_ = lean_byte_array_copy_slice(v___x_335_, v___x_330_, v_b_334_, v___x_336_, v___x_337_, v___x_332_);
v_b_339_ = l_LeanExport_Scan_pushNat(v___x_338_, v_nfields_326_);
v___x_340_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__7, &l_LeanExport_Scan_pushRule___closed__7_once, _init_l_LeanExport_Scan_pushRule___closed__7);
v___x_341_ = lean_byte_array_size(v_b_339_);
v___x_342_ = lean_obj_once(&l_LeanExport_Scan_pushRule___closed__8, &l_LeanExport_Scan_pushRule___closed__8_once, _init_l_LeanExport_Scan_pushRule___closed__8);
v___x_343_ = lean_byte_array_copy_slice(v___x_340_, v___x_330_, v_b_339_, v___x_341_, v___x_342_, v___x_332_);
v___x_344_ = l_LeanExport_Scan_pushNat(v___x_343_, v_rhs_327_);
v___x_345_ = 125;
v___x_346_ = lean_byte_array_push(v___x_344_, v___x_345_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRule___boxed(lean_object* v_b_347_, lean_object* v_r_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l_LeanExport_Scan_pushRule(v_b_347_, v_r_348_);
lean_dec_ref(v_r_348_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRulesRest(lean_object* v_b_350_, lean_object* v_x_351_){
_start:
{
if (!lean_is_scalar(v_x_351_))
{
lean_object* v_head_352_; lean_object* v_tail_353_; uint8_t v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_head_352_ = lean_ctor_get(v_x_351_, 0);
v_tail_353_ = lean_ctor_get(v_x_351_, 1);
v___x_354_ = 44;
v___x_355_ = lean_byte_array_push(v_b_350_, v___x_354_);
v___x_356_ = l_LeanExport_Scan_pushRule(v___x_355_, v_head_352_);
v_b_350_ = v___x_356_;
v_x_351_ = v_tail_353_;
goto _start;
}
else
{
return v_b_350_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRulesRest___boxed(lean_object* v_b_358_, lean_object* v_x_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_LeanExport_Scan_pushRulesRest(v_b_358_, v_x_359_);
lean_dec(v_x_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRules(lean_object* v_b_361_, lean_object* v_x_362_){
_start:
{
if (!lean_is_scalar(v_x_362_))
{
lean_object* v_head_369_; lean_object* v_tail_370_; uint8_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___x_376_; 
v_head_369_ = lean_ctor_get(v_x_362_, 0);
v_tail_370_ = lean_ctor_get(v_x_362_, 1);
v___x_371_ = 91;
v___x_372_ = lean_byte_array_push(v_b_361_, v___x_371_);
v___x_373_ = l_LeanExport_Scan_pushRule(v___x_372_, v_head_369_);
v___x_374_ = l_LeanExport_Scan_pushRulesRest(v___x_373_, v_tail_370_);
v___x_375_ = 93;
v___x_376_ = lean_byte_array_push(v___x_374_, v___x_375_);
return v___x_376_;
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; lean_object* v___x_368_; 
v___x_363_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_364_ = lean_unsigned_to_nat(0u);
v___x_365_ = lean_byte_array_size(v_b_361_);
v___x_366_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_367_ = 0;
v___x_368_ = lean_byte_array_copy_slice(v___x_363_, v___x_364_, v_b_361_, v___x_365_, v___x_366_, v___x_367_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushRules___boxed(lean_object* v_b_377_, lean_object* v_x_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_LeanExport_Scan_pushRules(v_b_377_, v_x_378_);
lean_dec(v_x_378_);
return v_res_379_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__1(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_381_ = ((lean_object*)(l_LeanExport_Scan_pushLevelParamsName___closed__0));
v___x_382_ = lean_string_to_utf8(v___x_381_);
return v___x_382_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__2(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_384_ = lean_byte_array_size(v___x_383_);
return v___x_384_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__4(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_386_ = ((lean_object*)(l_LeanExport_Scan_pushLevelParamsName___closed__3));
v___x_387_ = lean_string_to_utf8(v___x_386_);
return v___x_387_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushLevelParamsName___closed__5(void){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_388_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_389_ = lean_byte_array_size(v___x_388_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLevelParamsName(lean_object* v_b_390_, lean_object* v_cv_391_){
_start:
{
lean_object* v_name_392_; lean_object* v_levelParams_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v___x_398_; lean_object* v___x_399_; lean_object* v_b_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_name_392_ = lean_ctor_get(v_cv_391_, 0);
v_levelParams_393_ = lean_ctor_get(v_cv_391_, 1);
v___x_394_ = lean_byte_array_size(v_b_390_);
v___x_395_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_396_ = lean_unsigned_to_nat(0u);
v___x_397_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_398_ = 0;
v___x_399_ = lean_byte_array_copy_slice(v___x_395_, v___x_396_, v_b_390_, v___x_394_, v___x_397_, v___x_398_);
v_b_400_ = l_LeanExport_Scan_pushNatList(v___x_399_, v_levelParams_393_);
v___x_401_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_402_ = lean_byte_array_size(v_b_400_);
v___x_403_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_404_ = lean_byte_array_copy_slice(v___x_401_, v___x_396_, v_b_400_, v___x_402_, v___x_403_, v___x_398_);
v___x_405_ = l_LeanExport_Scan_pushNat(v___x_404_, v_name_392_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushLevelParamsName___boxed(lean_object* v_b_406_, lean_object* v_cv_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_LeanExport_Scan_pushLevelParamsName(v_b_406_, v_cv_407_);
lean_dec_ref(v_cv_407_);
return v_res_408_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__1(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__0));
v___x_411_ = lean_string_to_utf8(v___x_410_);
return v___x_411_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__2(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__1, &l_LeanExport_Scan_pushIndType___closed__1_once, _init_l_LeanExport_Scan_pushIndType___closed__1);
v___x_413_ = lean_byte_array_size(v___x_412_);
return v___x_413_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__4(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__3));
v___x_416_ = lean_string_to_utf8(v___x_415_);
return v___x_416_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__5(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__4, &l_LeanExport_Scan_pushIndType___closed__4_once, _init_l_LeanExport_Scan_pushIndType___closed__4);
v___x_418_ = lean_byte_array_size(v___x_417_);
return v___x_418_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__7(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__6));
v___x_421_ = lean_string_to_utf8(v___x_420_);
return v___x_421_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__8(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_423_ = lean_byte_array_size(v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__10(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__9));
v___x_426_ = lean_string_to_utf8(v___x_425_);
return v___x_426_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__11(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_428_ = lean_byte_array_size(v___x_427_);
return v___x_428_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__13(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__12));
v___x_431_ = lean_string_to_utf8(v___x_430_);
return v___x_431_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__14(void){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_433_ = lean_byte_array_size(v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__16(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__15));
v___x_436_ = lean_string_to_utf8(v___x_435_);
return v___x_436_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__17(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__16, &l_LeanExport_Scan_pushIndType___closed__16_once, _init_l_LeanExport_Scan_pushIndType___closed__16);
v___x_438_ = lean_byte_array_size(v___x_437_);
return v___x_438_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__19(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__18));
v___x_441_ = lean_string_to_utf8(v___x_440_);
return v___x_441_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__20(void){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__19, &l_LeanExport_Scan_pushIndType___closed__19_once, _init_l_LeanExport_Scan_pushIndType___closed__19);
v___x_443_ = lean_byte_array_size(v___x_442_);
return v___x_443_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__22(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__21));
v___x_446_ = lean_string_to_utf8(v___x_445_);
return v___x_446_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__23(void){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_447_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__22, &l_LeanExport_Scan_pushIndType___closed__22_once, _init_l_LeanExport_Scan_pushIndType___closed__22);
v___x_448_ = lean_byte_array_size(v___x_447_);
return v___x_448_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__25(void){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_450_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__24));
v___x_451_ = lean_string_to_utf8(v___x_450_);
return v___x_451_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__26(void){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__25, &l_LeanExport_Scan_pushIndType___closed__25_once, _init_l_LeanExport_Scan_pushIndType___closed__25);
v___x_453_ = lean_byte_array_size(v___x_452_);
return v___x_453_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__28(void){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__27));
v___x_456_ = lean_string_to_utf8(v___x_455_);
return v___x_456_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__29(void){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__28, &l_LeanExport_Scan_pushIndType___closed__28_once, _init_l_LeanExport_Scan_pushIndType___closed__28);
v___x_458_ = lean_byte_array_size(v___x_457_);
return v___x_458_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__31(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_460_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__30));
v___x_461_ = lean_string_to_utf8(v___x_460_);
return v___x_461_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__32(void){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__31, &l_LeanExport_Scan_pushIndType___closed__31_once, _init_l_LeanExport_Scan_pushIndType___closed__31);
v___x_463_ = lean_byte_array_size(v___x_462_);
return v___x_463_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__34(void){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__33));
v___x_466_ = lean_string_to_utf8(v___x_465_);
return v___x_466_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__35(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_467_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__34, &l_LeanExport_Scan_pushIndType___closed__34_once, _init_l_LeanExport_Scan_pushIndType___closed__34);
v___x_468_ = lean_byte_array_size(v___x_467_);
return v___x_468_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__37(void){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = ((lean_object*)(l_LeanExport_Scan_pushIndType___closed__36));
v___x_471_ = lean_string_to_utf8(v___x_470_);
return v___x_471_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndType___closed__38(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__37, &l_LeanExport_Scan_pushIndType___closed__37_once, _init_l_LeanExport_Scan_pushIndType___closed__37);
v___x_473_ = lean_byte_array_size(v___x_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndType(lean_object* v_b_474_, lean_object* v_t_475_){
_start:
{
lean_object* v_cv_476_; lean_object* v_ctors_477_; uint8_t v_isRec_478_; uint8_t v_isUnsafe_479_; lean_object* v_numIndices_480_; lean_object* v_numNested_481_; lean_object* v_numParams_482_; lean_object* v_all_483_; uint8_t v_isImpredicative_484_; uint8_t v_isK_485_; uint8_t v_hasProjections_486_; uint8_t v_hasEta_487_; uint8_t v_hasLargeElim_488_; lean_object* v___y_490_; lean_object* v___y_531_; lean_object* v___y_547_; lean_object* v___y_563_; lean_object* v___y_579_; lean_object* v___y_595_; lean_object* v___y_611_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; uint8_t v___x_630_; lean_object* v___x_631_; lean_object* v_b_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v_b_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v_cv_476_ = lean_ctor_get(v_t_475_, 0);
v_ctors_477_ = lean_ctor_get(v_t_475_, 1);
v_isRec_478_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6);
v_isUnsafe_479_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6 + 1);
v_numIndices_480_ = lean_ctor_get(v_t_475_, 2);
v_numNested_481_ = lean_ctor_get(v_t_475_, 3);
v_numParams_482_ = lean_ctor_get(v_t_475_, 4);
v_all_483_ = lean_ctor_get(v_t_475_, 5);
v_isImpredicative_484_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6 + 2);
v_isK_485_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6 + 3);
v_hasProjections_486_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6 + 4);
v_hasEta_487_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6 + 5);
v_hasLargeElim_488_ = lean_ctor_get_uint8(v_t_475_, sizeof(void*)*6 + 6);
v___x_626_ = lean_byte_array_size(v_b_474_);
v___x_627_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__31, &l_LeanExport_Scan_pushIndType___closed__31_once, _init_l_LeanExport_Scan_pushIndType___closed__31);
v___x_628_ = lean_unsigned_to_nat(0u);
v___x_629_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__32, &l_LeanExport_Scan_pushIndType___closed__32_once, _init_l_LeanExport_Scan_pushIndType___closed__32);
v___x_630_ = 0;
v___x_631_ = lean_byte_array_copy_slice(v___x_627_, v___x_628_, v_b_474_, v___x_626_, v___x_629_, v___x_630_);
v_b_632_ = l_LeanExport_Scan_pushNatList(v___x_631_, v_all_483_);
v___x_633_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__34, &l_LeanExport_Scan_pushIndType___closed__34_once, _init_l_LeanExport_Scan_pushIndType___closed__34);
v___x_634_ = lean_byte_array_size(v_b_632_);
v___x_635_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__35, &l_LeanExport_Scan_pushIndType___closed__35_once, _init_l_LeanExport_Scan_pushIndType___closed__35);
v___x_636_ = lean_byte_array_copy_slice(v___x_633_, v___x_628_, v_b_632_, v___x_634_, v___x_635_, v___x_630_);
v_b_637_ = l_LeanExport_Scan_pushNatList(v___x_636_, v_ctors_477_);
v___x_638_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__37, &l_LeanExport_Scan_pushIndType___closed__37_once, _init_l_LeanExport_Scan_pushIndType___closed__37);
v___x_639_ = lean_byte_array_size(v_b_637_);
v___x_640_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__38, &l_LeanExport_Scan_pushIndType___closed__38_once, _init_l_LeanExport_Scan_pushIndType___closed__38);
v___x_641_ = lean_byte_array_copy_slice(v___x_638_, v___x_628_, v_b_637_, v___x_639_, v___x_640_, v___x_630_);
if (v_hasEta_487_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_642_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_643_ = lean_byte_array_size(v___x_641_);
v___x_644_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_645_ = lean_byte_array_copy_slice(v___x_642_, v___x_628_, v___x_641_, v___x_643_, v___x_644_, v_hasEta_487_);
v___y_611_ = v___x_645_;
goto v___jp_610_;
}
else
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_646_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_647_ = lean_byte_array_size(v___x_641_);
v___x_648_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_649_ = lean_byte_array_copy_slice(v___x_646_, v___x_628_, v___x_641_, v___x_647_, v___x_648_, v___x_630_);
v___y_611_ = v___x_649_;
goto v___jp_610_;
}
v___jp_489_:
{
lean_object* v_name_491_; lean_object* v_levelParams_492_; lean_object* v_type_493_; uint8_t v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; lean_object* v___x_501_; lean_object* v_b_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v_b_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v_b_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_b_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v_b_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; uint8_t v___x_528_; lean_object* v___x_529_; 
v_name_491_ = lean_ctor_get(v_cv_476_, 0);
v_levelParams_492_ = lean_ctor_get(v_cv_476_, 1);
v_type_493_ = lean_ctor_get(v_cv_476_, 2);
v___x_494_ = 44;
v___x_495_ = lean_byte_array_push(v___y_490_, v___x_494_);
v___x_496_ = lean_byte_array_size(v___x_495_);
v___x_497_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_498_ = lean_unsigned_to_nat(0u);
v___x_499_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_500_ = 0;
v___x_501_ = lean_byte_array_copy_slice(v___x_497_, v___x_498_, v___x_495_, v___x_496_, v___x_499_, v___x_500_);
v_b_502_ = l_LeanExport_Scan_pushNatList(v___x_501_, v_levelParams_492_);
v___x_503_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_504_ = lean_byte_array_size(v_b_502_);
v___x_505_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_506_ = lean_byte_array_copy_slice(v___x_503_, v___x_498_, v_b_502_, v___x_504_, v___x_505_, v___x_500_);
v_b_507_ = l_LeanExport_Scan_pushNat(v___x_506_, v_name_491_);
v___x_508_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__1, &l_LeanExport_Scan_pushIndType___closed__1_once, _init_l_LeanExport_Scan_pushIndType___closed__1);
v___x_509_ = lean_byte_array_size(v_b_507_);
v___x_510_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__2, &l_LeanExport_Scan_pushIndType___closed__2_once, _init_l_LeanExport_Scan_pushIndType___closed__2);
v___x_511_ = lean_byte_array_copy_slice(v___x_508_, v___x_498_, v_b_507_, v___x_509_, v___x_510_, v___x_500_);
v_b_512_ = l_LeanExport_Scan_pushNat(v___x_511_, v_numIndices_480_);
v___x_513_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__4, &l_LeanExport_Scan_pushIndType___closed__4_once, _init_l_LeanExport_Scan_pushIndType___closed__4);
v___x_514_ = lean_byte_array_size(v_b_512_);
v___x_515_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__5, &l_LeanExport_Scan_pushIndType___closed__5_once, _init_l_LeanExport_Scan_pushIndType___closed__5);
v___x_516_ = lean_byte_array_copy_slice(v___x_513_, v___x_498_, v_b_512_, v___x_514_, v___x_515_, v___x_500_);
v_b_517_ = l_LeanExport_Scan_pushNat(v___x_516_, v_numNested_481_);
v___x_518_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_519_ = lean_byte_array_size(v_b_517_);
v___x_520_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__8, &l_LeanExport_Scan_pushIndType___closed__8_once, _init_l_LeanExport_Scan_pushIndType___closed__8);
v___x_521_ = lean_byte_array_copy_slice(v___x_518_, v___x_498_, v_b_517_, v___x_519_, v___x_520_, v___x_500_);
v_b_522_ = l_LeanExport_Scan_pushNat(v___x_521_, v_numParams_482_);
v___x_523_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_524_ = lean_byte_array_size(v_b_522_);
v___x_525_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_526_ = lean_byte_array_copy_slice(v___x_523_, v___x_498_, v_b_522_, v___x_524_, v___x_525_, v___x_500_);
v___x_527_ = l_LeanExport_Scan_pushNat(v___x_526_, v_type_493_);
v___x_528_ = 125;
v___x_529_ = lean_byte_array_push(v___x_527_, v___x_528_);
return v___x_529_;
}
v___jp_530_:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; lean_object* v___x_537_; 
v___x_532_ = lean_byte_array_size(v___y_531_);
v___x_533_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_534_ = lean_unsigned_to_nat(0u);
v___x_535_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_536_ = 0;
v___x_537_ = lean_byte_array_copy_slice(v___x_533_, v___x_534_, v___y_531_, v___x_532_, v___x_535_, v___x_536_);
if (v_isUnsafe_479_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_538_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_539_ = lean_byte_array_size(v___x_537_);
v___x_540_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_541_ = lean_byte_array_copy_slice(v___x_538_, v___x_534_, v___x_537_, v___x_539_, v___x_540_, v_isUnsafe_479_);
v___y_490_ = v___x_541_;
goto v___jp_489_;
}
else
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_542_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_543_ = lean_byte_array_size(v___x_537_);
v___x_544_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_545_ = lean_byte_array_copy_slice(v___x_542_, v___x_534_, v___x_537_, v___x_543_, v___x_544_, v___x_536_);
v___y_490_ = v___x_545_;
goto v___jp_489_;
}
}
v___jp_546_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v___x_552_; lean_object* v___x_553_; 
v___x_548_ = lean_byte_array_size(v___y_547_);
v___x_549_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__16, &l_LeanExport_Scan_pushIndType___closed__16_once, _init_l_LeanExport_Scan_pushIndType___closed__16);
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__17, &l_LeanExport_Scan_pushIndType___closed__17_once, _init_l_LeanExport_Scan_pushIndType___closed__17);
v___x_552_ = 0;
v___x_553_ = lean_byte_array_copy_slice(v___x_549_, v___x_550_, v___y_547_, v___x_548_, v___x_551_, v___x_552_);
if (v_isRec_478_ == 0)
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_554_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_555_ = lean_byte_array_size(v___x_553_);
v___x_556_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_557_ = lean_byte_array_copy_slice(v___x_554_, v___x_550_, v___x_553_, v___x_555_, v___x_556_, v_isRec_478_);
v___y_531_ = v___x_557_;
goto v___jp_530_;
}
else
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_558_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_559_ = lean_byte_array_size(v___x_553_);
v___x_560_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_561_ = lean_byte_array_copy_slice(v___x_558_, v___x_550_, v___x_553_, v___x_559_, v___x_560_, v___x_552_);
v___y_531_ = v___x_561_;
goto v___jp_530_;
}
}
v___jp_562_:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; lean_object* v___x_569_; 
v___x_564_ = lean_byte_array_size(v___y_563_);
v___x_565_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__19, &l_LeanExport_Scan_pushIndType___closed__19_once, _init_l_LeanExport_Scan_pushIndType___closed__19);
v___x_566_ = lean_unsigned_to_nat(0u);
v___x_567_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__20, &l_LeanExport_Scan_pushIndType___closed__20_once, _init_l_LeanExport_Scan_pushIndType___closed__20);
v___x_568_ = 0;
v___x_569_ = lean_byte_array_copy_slice(v___x_565_, v___x_566_, v___y_563_, v___x_564_, v___x_567_, v___x_568_);
if (v_isK_485_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_570_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_571_ = lean_byte_array_size(v___x_569_);
v___x_572_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_573_ = lean_byte_array_copy_slice(v___x_570_, v___x_566_, v___x_569_, v___x_571_, v___x_572_, v_isK_485_);
v___y_547_ = v___x_573_;
goto v___jp_546_;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_574_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_575_ = lean_byte_array_size(v___x_569_);
v___x_576_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_577_ = lean_byte_array_copy_slice(v___x_574_, v___x_566_, v___x_569_, v___x_575_, v___x_576_, v___x_568_);
v___y_547_ = v___x_577_;
goto v___jp_546_;
}
}
v___jp_578_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v___x_584_; lean_object* v___x_585_; 
v___x_580_ = lean_byte_array_size(v___y_579_);
v___x_581_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__22, &l_LeanExport_Scan_pushIndType___closed__22_once, _init_l_LeanExport_Scan_pushIndType___closed__22);
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__23, &l_LeanExport_Scan_pushIndType___closed__23_once, _init_l_LeanExport_Scan_pushIndType___closed__23);
v___x_584_ = 0;
v___x_585_ = lean_byte_array_copy_slice(v___x_581_, v___x_582_, v___y_579_, v___x_580_, v___x_583_, v___x_584_);
if (v_isImpredicative_484_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_586_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_587_ = lean_byte_array_size(v___x_585_);
v___x_588_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_589_ = lean_byte_array_copy_slice(v___x_586_, v___x_582_, v___x_585_, v___x_587_, v___x_588_, v_isImpredicative_484_);
v___y_563_ = v___x_589_;
goto v___jp_562_;
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_590_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_591_ = lean_byte_array_size(v___x_585_);
v___x_592_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_593_ = lean_byte_array_copy_slice(v___x_590_, v___x_582_, v___x_585_, v___x_591_, v___x_592_, v___x_584_);
v___y_563_ = v___x_593_;
goto v___jp_562_;
}
}
v___jp_594_:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; lean_object* v___x_601_; 
v___x_596_ = lean_byte_array_size(v___y_595_);
v___x_597_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__25, &l_LeanExport_Scan_pushIndType___closed__25_once, _init_l_LeanExport_Scan_pushIndType___closed__25);
v___x_598_ = lean_unsigned_to_nat(0u);
v___x_599_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__26, &l_LeanExport_Scan_pushIndType___closed__26_once, _init_l_LeanExport_Scan_pushIndType___closed__26);
v___x_600_ = 0;
v___x_601_ = lean_byte_array_copy_slice(v___x_597_, v___x_598_, v___y_595_, v___x_596_, v___x_599_, v___x_600_);
if (v_hasProjections_486_ == 0)
{
lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_602_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_603_ = lean_byte_array_size(v___x_601_);
v___x_604_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_605_ = lean_byte_array_copy_slice(v___x_602_, v___x_598_, v___x_601_, v___x_603_, v___x_604_, v_hasProjections_486_);
v___y_579_ = v___x_605_;
goto v___jp_578_;
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_606_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_607_ = lean_byte_array_size(v___x_601_);
v___x_608_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_609_ = lean_byte_array_copy_slice(v___x_606_, v___x_598_, v___x_601_, v___x_607_, v___x_608_, v___x_600_);
v___y_579_ = v___x_609_;
goto v___jp_578_;
}
}
v___jp_610_:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; lean_object* v___x_617_; 
v___x_612_ = lean_byte_array_size(v___y_611_);
v___x_613_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__28, &l_LeanExport_Scan_pushIndType___closed__28_once, _init_l_LeanExport_Scan_pushIndType___closed__28);
v___x_614_ = lean_unsigned_to_nat(0u);
v___x_615_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__29, &l_LeanExport_Scan_pushIndType___closed__29_once, _init_l_LeanExport_Scan_pushIndType___closed__29);
v___x_616_ = 0;
v___x_617_ = lean_byte_array_copy_slice(v___x_613_, v___x_614_, v___y_611_, v___x_612_, v___x_615_, v___x_616_);
if (v_hasLargeElim_488_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_618_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_619_ = lean_byte_array_size(v___x_617_);
v___x_620_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_621_ = lean_byte_array_copy_slice(v___x_618_, v___x_614_, v___x_617_, v___x_619_, v___x_620_, v_hasLargeElim_488_);
v___y_595_ = v___x_621_;
goto v___jp_594_;
}
else
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_622_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_623_ = lean_byte_array_size(v___x_617_);
v___x_624_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_625_ = lean_byte_array_copy_slice(v___x_622_, v___x_614_, v___x_617_, v___x_623_, v___x_624_, v___x_616_);
v___y_595_ = v___x_625_;
goto v___jp_594_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndType___boxed(lean_object* v_b_650_, lean_object* v_t_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_LeanExport_Scan_pushIndType(v_b_650_, v_t_651_);
lean_dec_ref(v_t_651_);
return v_res_652_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__1(void){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = ((lean_object*)(l_LeanExport_Scan_pushIndCtor___closed__0));
v___x_655_ = lean_string_to_utf8(v___x_654_);
return v___x_655_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__2(void){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__1, &l_LeanExport_Scan_pushIndCtor___closed__1_once, _init_l_LeanExport_Scan_pushIndCtor___closed__1);
v___x_657_ = lean_byte_array_size(v___x_656_);
return v___x_657_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__4(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = ((lean_object*)(l_LeanExport_Scan_pushIndCtor___closed__3));
v___x_660_ = lean_string_to_utf8(v___x_659_);
return v___x_660_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__5(void){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__4, &l_LeanExport_Scan_pushIndCtor___closed__4_once, _init_l_LeanExport_Scan_pushIndCtor___closed__4);
v___x_662_ = lean_byte_array_size(v___x_661_);
return v___x_662_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__7(void){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = ((lean_object*)(l_LeanExport_Scan_pushIndCtor___closed__6));
v___x_665_ = lean_string_to_utf8(v___x_664_);
return v___x_665_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndCtor___closed__8(void){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_666_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__7, &l_LeanExport_Scan_pushIndCtor___closed__7_once, _init_l_LeanExport_Scan_pushIndCtor___closed__7);
v___x_667_ = lean_byte_array_size(v___x_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndCtor(lean_object* v_b_668_, lean_object* v_c_669_){
_start:
{
lean_object* v_cv_670_; uint8_t v_isUnsafe_671_; lean_object* v_numFields_672_; lean_object* v_numParams_673_; lean_object* v_cidx_674_; lean_object* v_induct_675_; lean_object* v___y_677_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; lean_object* v___x_717_; lean_object* v_b_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v_b_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v_cv_670_ = lean_ctor_get(v_c_669_, 0);
v_isUnsafe_671_ = lean_ctor_get_uint8(v_c_669_, sizeof(void*)*5);
v_numFields_672_ = lean_ctor_get(v_c_669_, 1);
v_numParams_673_ = lean_ctor_get(v_c_669_, 2);
v_cidx_674_ = lean_ctor_get(v_c_669_, 3);
v_induct_675_ = lean_ctor_get(v_c_669_, 4);
v___x_712_ = lean_byte_array_size(v_b_668_);
v___x_713_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__4, &l_LeanExport_Scan_pushIndCtor___closed__4_once, _init_l_LeanExport_Scan_pushIndCtor___closed__4);
v___x_714_ = lean_unsigned_to_nat(0u);
v___x_715_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__5, &l_LeanExport_Scan_pushIndCtor___closed__5_once, _init_l_LeanExport_Scan_pushIndCtor___closed__5);
v___x_716_ = 0;
v___x_717_ = lean_byte_array_copy_slice(v___x_713_, v___x_714_, v_b_668_, v___x_712_, v___x_715_, v___x_716_);
v_b_718_ = l_LeanExport_Scan_pushNat(v___x_717_, v_cidx_674_);
v___x_719_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__7, &l_LeanExport_Scan_pushIndCtor___closed__7_once, _init_l_LeanExport_Scan_pushIndCtor___closed__7);
v___x_720_ = lean_byte_array_size(v_b_718_);
v___x_721_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__8, &l_LeanExport_Scan_pushIndCtor___closed__8_once, _init_l_LeanExport_Scan_pushIndCtor___closed__8);
v___x_722_ = lean_byte_array_copy_slice(v___x_719_, v___x_714_, v_b_718_, v___x_720_, v___x_721_, v___x_716_);
v_b_723_ = l_LeanExport_Scan_pushNat(v___x_722_, v_induct_675_);
v___x_724_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_725_ = lean_byte_array_size(v_b_723_);
v___x_726_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_727_ = lean_byte_array_copy_slice(v___x_724_, v___x_714_, v_b_723_, v___x_725_, v___x_726_, v___x_716_);
if (v_isUnsafe_671_ == 0)
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_728_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_729_ = lean_byte_array_size(v___x_727_);
v___x_730_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_731_ = lean_byte_array_copy_slice(v___x_728_, v___x_714_, v___x_727_, v___x_729_, v___x_730_, v_isUnsafe_671_);
v___y_677_ = v___x_731_;
goto v___jp_676_;
}
else
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_732_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_733_ = lean_byte_array_size(v___x_727_);
v___x_734_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_735_ = lean_byte_array_copy_slice(v___x_732_, v___x_714_, v___x_727_, v___x_733_, v___x_734_, v___x_716_);
v___y_677_ = v___x_735_;
goto v___jp_676_;
}
v___jp_676_:
{
lean_object* v_name_678_; lean_object* v_levelParams_679_; lean_object* v_type_680_; uint8_t v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; lean_object* v___x_688_; lean_object* v_b_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_b_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v_b_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v_b_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; uint8_t v___x_710_; lean_object* v___x_711_; 
v_name_678_ = lean_ctor_get(v_cv_670_, 0);
v_levelParams_679_ = lean_ctor_get(v_cv_670_, 1);
v_type_680_ = lean_ctor_get(v_cv_670_, 2);
v___x_681_ = 44;
v___x_682_ = lean_byte_array_push(v___y_677_, v___x_681_);
v___x_683_ = lean_byte_array_size(v___x_682_);
v___x_684_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_685_ = lean_unsigned_to_nat(0u);
v___x_686_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_687_ = 0;
v___x_688_ = lean_byte_array_copy_slice(v___x_684_, v___x_685_, v___x_682_, v___x_683_, v___x_686_, v___x_687_);
v_b_689_ = l_LeanExport_Scan_pushNatList(v___x_688_, v_levelParams_679_);
v___x_690_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_691_ = lean_byte_array_size(v_b_689_);
v___x_692_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_693_ = lean_byte_array_copy_slice(v___x_690_, v___x_685_, v_b_689_, v___x_691_, v___x_692_, v___x_687_);
v_b_694_ = l_LeanExport_Scan_pushNat(v___x_693_, v_name_678_);
v___x_695_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__1, &l_LeanExport_Scan_pushIndCtor___closed__1_once, _init_l_LeanExport_Scan_pushIndCtor___closed__1);
v___x_696_ = lean_byte_array_size(v_b_694_);
v___x_697_ = lean_obj_once(&l_LeanExport_Scan_pushIndCtor___closed__2, &l_LeanExport_Scan_pushIndCtor___closed__2_once, _init_l_LeanExport_Scan_pushIndCtor___closed__2);
v___x_698_ = lean_byte_array_copy_slice(v___x_695_, v___x_685_, v_b_694_, v___x_696_, v___x_697_, v___x_687_);
v_b_699_ = l_LeanExport_Scan_pushNat(v___x_698_, v_numFields_672_);
v___x_700_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_701_ = lean_byte_array_size(v_b_699_);
v___x_702_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__8, &l_LeanExport_Scan_pushIndType___closed__8_once, _init_l_LeanExport_Scan_pushIndType___closed__8);
v___x_703_ = lean_byte_array_copy_slice(v___x_700_, v___x_685_, v_b_699_, v___x_701_, v___x_702_, v___x_687_);
v_b_704_ = l_LeanExport_Scan_pushNat(v___x_703_, v_numParams_673_);
v___x_705_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_706_ = lean_byte_array_size(v_b_704_);
v___x_707_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_708_ = lean_byte_array_copy_slice(v___x_705_, v___x_685_, v_b_704_, v___x_706_, v___x_707_, v___x_687_);
v___x_709_ = l_LeanExport_Scan_pushNat(v___x_708_, v_type_680_);
v___x_710_ = 125;
v___x_711_ = lean_byte_array_push(v___x_709_, v___x_710_);
return v___x_711_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndCtor___boxed(lean_object* v_b_736_, lean_object* v_c_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_LeanExport_Scan_pushIndCtor(v_b_736_, v_c_737_);
lean_dec_ref(v_c_737_);
return v_res_738_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__1(void){
_start:
{
lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_740_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__0));
v___x_741_ = lean_string_to_utf8(v___x_740_);
return v___x_741_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__2(void){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_742_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__1, &l_LeanExport_Scan_pushIndRec___closed__1_once, _init_l_LeanExport_Scan_pushIndRec___closed__1);
v___x_743_ = lean_byte_array_size(v___x_742_);
return v___x_743_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__4(void){
_start:
{
lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_745_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__3));
v___x_746_ = lean_string_to_utf8(v___x_745_);
return v___x_746_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__5(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__4, &l_LeanExport_Scan_pushIndRec___closed__4_once, _init_l_LeanExport_Scan_pushIndRec___closed__4);
v___x_748_ = lean_byte_array_size(v___x_747_);
return v___x_748_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__7(void){
_start:
{
lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_750_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__6));
v___x_751_ = lean_string_to_utf8(v___x_750_);
return v___x_751_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__8(void){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__7, &l_LeanExport_Scan_pushIndRec___closed__7_once, _init_l_LeanExport_Scan_pushIndRec___closed__7);
v___x_753_ = lean_byte_array_size(v___x_752_);
return v___x_753_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__10(void){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = ((lean_object*)(l_LeanExport_Scan_pushIndRec___closed__9));
v___x_756_ = lean_string_to_utf8(v___x_755_);
return v___x_756_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushIndRec___closed__11(void){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_757_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__10, &l_LeanExport_Scan_pushIndRec___closed__10_once, _init_l_LeanExport_Scan_pushIndRec___closed__10);
v___x_758_ = lean_byte_array_size(v___x_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndRec(lean_object* v_b_759_, lean_object* v_r_760_){
_start:
{
lean_object* v_cv_761_; uint8_t v_isUnsafe_762_; uint8_t v_k_763_; lean_object* v_numIndices_764_; lean_object* v_numMinors_765_; lean_object* v_numMotives_766_; lean_object* v_numParams_767_; lean_object* v_rules_768_; lean_object* v_all_769_; lean_object* v___y_771_; lean_object* v___y_822_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; lean_object* v___x_842_; lean_object* v_b_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v_cv_761_ = lean_ctor_get(v_r_760_, 0);
v_isUnsafe_762_ = lean_ctor_get_uint8(v_r_760_, sizeof(void*)*7);
v_k_763_ = lean_ctor_get_uint8(v_r_760_, sizeof(void*)*7 + 1);
v_numIndices_764_ = lean_ctor_get(v_r_760_, 1);
v_numMinors_765_ = lean_ctor_get(v_r_760_, 2);
v_numMotives_766_ = lean_ctor_get(v_r_760_, 3);
v_numParams_767_ = lean_ctor_get(v_r_760_, 4);
v_rules_768_ = lean_ctor_get(v_r_760_, 5);
v_all_769_ = lean_ctor_get(v_r_760_, 6);
v___x_837_ = lean_byte_array_size(v_b_759_);
v___x_838_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__31, &l_LeanExport_Scan_pushIndType___closed__31_once, _init_l_LeanExport_Scan_pushIndType___closed__31);
v___x_839_ = lean_unsigned_to_nat(0u);
v___x_840_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__32, &l_LeanExport_Scan_pushIndType___closed__32_once, _init_l_LeanExport_Scan_pushIndType___closed__32);
v___x_841_ = 0;
v___x_842_ = lean_byte_array_copy_slice(v___x_838_, v___x_839_, v_b_759_, v___x_837_, v___x_840_, v___x_841_);
v_b_843_ = l_LeanExport_Scan_pushNatList(v___x_842_, v_all_769_);
v___x_844_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_845_ = lean_byte_array_size(v_b_843_);
v___x_846_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_847_ = lean_byte_array_copy_slice(v___x_844_, v___x_839_, v_b_843_, v___x_845_, v___x_846_, v___x_841_);
if (v_isUnsafe_762_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_848_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_849_ = lean_byte_array_size(v___x_847_);
v___x_850_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_851_ = lean_byte_array_copy_slice(v___x_848_, v___x_839_, v___x_847_, v___x_849_, v___x_850_, v_isUnsafe_762_);
v___y_822_ = v___x_851_;
goto v___jp_821_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_852_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_853_ = lean_byte_array_size(v___x_847_);
v___x_854_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_855_ = lean_byte_array_copy_slice(v___x_852_, v___x_839_, v___x_847_, v___x_853_, v___x_854_, v___x_841_);
v___y_822_ = v___x_855_;
goto v___jp_821_;
}
v___jp_770_:
{
lean_object* v_name_772_; lean_object* v_levelParams_773_; lean_object* v_type_774_; uint8_t v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v___x_781_; lean_object* v___x_782_; lean_object* v_b_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v_b_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v_b_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v_b_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v_b_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v_b_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v_b_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; lean_object* v___x_820_; 
v_name_772_ = lean_ctor_get(v_cv_761_, 0);
v_levelParams_773_ = lean_ctor_get(v_cv_761_, 1);
v_type_774_ = lean_ctor_get(v_cv_761_, 2);
v___x_775_ = 44;
v___x_776_ = lean_byte_array_push(v___y_771_, v___x_775_);
v___x_777_ = lean_byte_array_size(v___x_776_);
v___x_778_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_779_ = lean_unsigned_to_nat(0u);
v___x_780_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_781_ = 0;
v___x_782_ = lean_byte_array_copy_slice(v___x_778_, v___x_779_, v___x_776_, v___x_777_, v___x_780_, v___x_781_);
v_b_783_ = l_LeanExport_Scan_pushNatList(v___x_782_, v_levelParams_773_);
v___x_784_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_785_ = lean_byte_array_size(v_b_783_);
v___x_786_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_787_ = lean_byte_array_copy_slice(v___x_784_, v___x_779_, v_b_783_, v___x_785_, v___x_786_, v___x_781_);
v_b_788_ = l_LeanExport_Scan_pushNat(v___x_787_, v_name_772_);
v___x_789_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__1, &l_LeanExport_Scan_pushIndType___closed__1_once, _init_l_LeanExport_Scan_pushIndType___closed__1);
v___x_790_ = lean_byte_array_size(v_b_788_);
v___x_791_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__2, &l_LeanExport_Scan_pushIndType___closed__2_once, _init_l_LeanExport_Scan_pushIndType___closed__2);
v___x_792_ = lean_byte_array_copy_slice(v___x_789_, v___x_779_, v_b_788_, v___x_790_, v___x_791_, v___x_781_);
v_b_793_ = l_LeanExport_Scan_pushNat(v___x_792_, v_numIndices_764_);
v___x_794_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__1, &l_LeanExport_Scan_pushIndRec___closed__1_once, _init_l_LeanExport_Scan_pushIndRec___closed__1);
v___x_795_ = lean_byte_array_size(v_b_793_);
v___x_796_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__2, &l_LeanExport_Scan_pushIndRec___closed__2_once, _init_l_LeanExport_Scan_pushIndRec___closed__2);
v___x_797_ = lean_byte_array_copy_slice(v___x_794_, v___x_779_, v_b_793_, v___x_795_, v___x_796_, v___x_781_);
v_b_798_ = l_LeanExport_Scan_pushNat(v___x_797_, v_numMinors_765_);
v___x_799_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__4, &l_LeanExport_Scan_pushIndRec___closed__4_once, _init_l_LeanExport_Scan_pushIndRec___closed__4);
v___x_800_ = lean_byte_array_size(v_b_798_);
v___x_801_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__5, &l_LeanExport_Scan_pushIndRec___closed__5_once, _init_l_LeanExport_Scan_pushIndRec___closed__5);
v___x_802_ = lean_byte_array_copy_slice(v___x_799_, v___x_779_, v_b_798_, v___x_800_, v___x_801_, v___x_781_);
v_b_803_ = l_LeanExport_Scan_pushNat(v___x_802_, v_numMotives_766_);
v___x_804_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__7, &l_LeanExport_Scan_pushIndType___closed__7_once, _init_l_LeanExport_Scan_pushIndType___closed__7);
v___x_805_ = lean_byte_array_size(v_b_803_);
v___x_806_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__8, &l_LeanExport_Scan_pushIndType___closed__8_once, _init_l_LeanExport_Scan_pushIndType___closed__8);
v___x_807_ = lean_byte_array_copy_slice(v___x_804_, v___x_779_, v_b_803_, v___x_805_, v___x_806_, v___x_781_);
v_b_808_ = l_LeanExport_Scan_pushNat(v___x_807_, v_numParams_767_);
v___x_809_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__7, &l_LeanExport_Scan_pushIndRec___closed__7_once, _init_l_LeanExport_Scan_pushIndRec___closed__7);
v___x_810_ = lean_byte_array_size(v_b_808_);
v___x_811_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__8, &l_LeanExport_Scan_pushIndRec___closed__8_once, _init_l_LeanExport_Scan_pushIndRec___closed__8);
v___x_812_ = lean_byte_array_copy_slice(v___x_809_, v___x_779_, v_b_808_, v___x_810_, v___x_811_, v___x_781_);
v_b_813_ = l_LeanExport_Scan_pushRules(v___x_812_, v_rules_768_);
v___x_814_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_815_ = lean_byte_array_size(v_b_813_);
v___x_816_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_817_ = lean_byte_array_copy_slice(v___x_814_, v___x_779_, v_b_813_, v___x_815_, v___x_816_, v___x_781_);
v___x_818_ = l_LeanExport_Scan_pushNat(v___x_817_, v_type_774_);
v___x_819_ = 125;
v___x_820_ = lean_byte_array_push(v___x_818_, v___x_819_);
return v___x_820_;
}
v___jp_821_:
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; lean_object* v___x_828_; 
v___x_823_ = lean_byte_array_size(v___y_822_);
v___x_824_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__10, &l_LeanExport_Scan_pushIndRec___closed__10_once, _init_l_LeanExport_Scan_pushIndRec___closed__10);
v___x_825_ = lean_unsigned_to_nat(0u);
v___x_826_ = lean_obj_once(&l_LeanExport_Scan_pushIndRec___closed__11, &l_LeanExport_Scan_pushIndRec___closed__11_once, _init_l_LeanExport_Scan_pushIndRec___closed__11);
v___x_827_ = 0;
v___x_828_ = lean_byte_array_copy_slice(v___x_824_, v___x_825_, v___y_822_, v___x_823_, v___x_826_, v___x_827_);
if (v_k_763_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_829_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_830_ = lean_byte_array_size(v___x_828_);
v___x_831_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_832_ = lean_byte_array_copy_slice(v___x_829_, v___x_825_, v___x_828_, v___x_830_, v___x_831_, v_k_763_);
v___y_771_ = v___x_832_;
goto v___jp_770_;
}
else
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_833_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_834_ = lean_byte_array_size(v___x_828_);
v___x_835_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_836_ = lean_byte_array_copy_slice(v___x_833_, v___x_825_, v___x_828_, v___x_834_, v___x_835_, v___x_827_);
v___y_771_ = v___x_836_;
goto v___jp_770_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushIndRec___boxed(lean_object* v_b_856_, lean_object* v_r_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l_LeanExport_Scan_pushIndRec(v_b_856_, v_r_857_);
lean_dec_ref(v_r_857_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(lean_object* v_f_859_, lean_object* v_b_860_, lean_object* v_a_861_){
_start:
{
if (!lean_is_scalar(v_a_861_))
{
lean_object* v_head_862_; lean_object* v_tail_863_; uint8_t v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_head_862_ = lean_ctor_get(v_a_861_, 0);
lean_inc(v_head_862_);
v_tail_863_ = lean_ctor_get(v_a_861_, 1);
lean_inc(v_tail_863_);
lean_dec_ref_known(v_a_861_, 2);
v___x_864_ = 44;
v___x_865_ = lean_byte_array_push(v_b_860_, v___x_864_);
lean_inc_ref(v_f_859_);
v___x_866_ = lean_apply_2(v_f_859_, v___x_865_, v_head_862_);
v_b_860_ = v___x_866_;
v_a_861_ = v_tail_863_;
goto _start;
}
else
{
lean_dec_ref(v_f_859_);
return v_b_860_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go(lean_object* v_00_u03b1_868_, lean_object* v_f_869_, lean_object* v_b_870_, lean_object* v_a_871_){
_start:
{
lean_object* v___x_872_; 
v___x_872_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v_f_869_, v_b_870_, v_a_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___redArg(lean_object* v_f_873_, lean_object* v_b_874_, lean_object* v_x_875_){
_start:
{
if (!lean_is_scalar(v_x_875_))
{
lean_object* v_head_882_; lean_object* v_tail_883_; uint8_t v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; uint8_t v___x_888_; lean_object* v___x_889_; 
v_head_882_ = lean_ctor_get(v_x_875_, 0);
lean_inc(v_head_882_);
v_tail_883_ = lean_ctor_get(v_x_875_, 1);
lean_inc(v_tail_883_);
lean_dec_ref_known(v_x_875_, 2);
v___x_884_ = 91;
v___x_885_ = lean_byte_array_push(v_b_874_, v___x_884_);
lean_inc_ref(v_f_873_);
v___x_886_ = lean_apply_2(v_f_873_, v___x_885_, v_head_882_);
v___x_887_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v_f_873_, v___x_886_, v_tail_883_);
v___x_888_ = 93;
v___x_889_ = lean_byte_array_push(v___x_887_, v___x_888_);
return v___x_889_;
}
else
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; uint8_t v___x_880_; lean_object* v___x_881_; 
lean_dec_ref(v_f_873_);
v___x_876_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_877_ = lean_unsigned_to_nat(0u);
v___x_878_ = lean_byte_array_size(v_b_874_);
v___x_879_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_880_ = 0;
v___x_881_ = lean_byte_array_copy_slice(v___x_876_, v___x_877_, v_b_874_, v___x_878_, v___x_879_, v___x_880_);
return v___x_881_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith(lean_object* v_00_u03b1_890_, lean_object* v_f_891_, lean_object* v_b_892_, lean_object* v_x_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_LeanExport_Scan_pushListWith___redArg(v_f_891_, v_b_892_, v_x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0(lean_object* v_b_896_, lean_object* v_x_897_){
_start:
{
if (!lean_is_scalar(v_x_897_))
{
lean_object* v_head_904_; lean_object* v_tail_905_; lean_object* v___x_906_; uint8_t v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v___x_911_; lean_object* v___x_912_; 
v_head_904_ = lean_ctor_get(v_x_897_, 0);
lean_inc(v_head_904_);
v_tail_905_ = lean_ctor_get(v_x_897_, 1);
lean_inc(v_tail_905_);
lean_dec_ref_known(v_x_897_, 2);
v___x_906_ = ((lean_object*)(l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0___closed__0));
v___x_907_ = 91;
v___x_908_ = lean_byte_array_push(v_b_896_, v___x_907_);
v___x_909_ = l_LeanExport_Scan_pushIndCtor(v___x_908_, v_head_904_);
lean_dec(v_head_904_);
v___x_910_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v___x_906_, v___x_909_, v_tail_905_);
v___x_911_ = 93;
v___x_912_ = lean_byte_array_push(v___x_910_, v___x_911_);
return v___x_912_;
}
else
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; uint8_t v___x_902_; lean_object* v___x_903_; 
v___x_898_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_899_ = lean_unsigned_to_nat(0u);
v___x_900_ = lean_byte_array_size(v_b_896_);
v___x_901_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_902_ = 0;
v___x_903_ = lean_byte_array_copy_slice(v___x_898_, v___x_899_, v_b_896_, v___x_900_, v___x_901_, v___x_902_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1(lean_object* v_b_914_, lean_object* v_x_915_){
_start:
{
if (!lean_is_scalar(v_x_915_))
{
lean_object* v_head_922_; lean_object* v_tail_923_; lean_object* v___x_924_; uint8_t v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; uint8_t v___x_929_; lean_object* v___x_930_; 
v_head_922_ = lean_ctor_get(v_x_915_, 0);
lean_inc(v_head_922_);
v_tail_923_ = lean_ctor_get(v_x_915_, 1);
lean_inc(v_tail_923_);
lean_dec_ref_known(v_x_915_, 2);
v___x_924_ = ((lean_object*)(l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1___closed__0));
v___x_925_ = 91;
v___x_926_ = lean_byte_array_push(v_b_914_, v___x_925_);
v___x_927_ = l_LeanExport_Scan_pushIndRec(v___x_926_, v_head_922_);
lean_dec(v_head_922_);
v___x_928_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v___x_924_, v___x_927_, v_tail_923_);
v___x_929_ = 93;
v___x_930_ = lean_byte_array_push(v___x_928_, v___x_929_);
return v___x_930_;
}
else
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; uint8_t v___x_920_; lean_object* v___x_921_; 
v___x_916_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_917_ = lean_unsigned_to_nat(0u);
v___x_918_ = lean_byte_array_size(v_b_914_);
v___x_919_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_920_ = 0;
v___x_921_ = lean_byte_array_copy_slice(v___x_916_, v___x_917_, v_b_914_, v___x_918_, v___x_919_, v___x_920_);
return v___x_921_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2(lean_object* v_b_932_, lean_object* v_x_933_){
_start:
{
if (!lean_is_scalar(v_x_933_))
{
lean_object* v_head_940_; lean_object* v_tail_941_; lean_object* v___x_942_; uint8_t v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; lean_object* v___x_948_; 
v_head_940_ = lean_ctor_get(v_x_933_, 0);
lean_inc(v_head_940_);
v_tail_941_ = lean_ctor_get(v_x_933_, 1);
lean_inc(v_tail_941_);
lean_dec_ref_known(v_x_933_, 2);
v___x_942_ = ((lean_object*)(l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2___closed__0));
v___x_943_ = 91;
v___x_944_ = lean_byte_array_push(v_b_932_, v___x_943_);
v___x_945_ = l_LeanExport_Scan_pushIndType(v___x_944_, v_head_940_);
lean_dec(v_head_940_);
v___x_946_ = l___private_LeanExport_Scan_Writer_0__LeanExport_Scan_pushListWith_go___redArg(v___x_942_, v___x_945_, v_tail_941_);
v___x_947_ = 93;
v___x_948_ = lean_byte_array_push(v___x_946_, v___x_947_);
return v___x_948_;
}
else
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; uint8_t v___x_938_; lean_object* v___x_939_; 
v___x_934_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__1, &l_LeanExport_Scan_pushNatList___closed__1_once, _init_l_LeanExport_Scan_pushNatList___closed__1);
v___x_935_ = lean_unsigned_to_nat(0u);
v___x_936_ = lean_byte_array_size(v_b_932_);
v___x_937_ = lean_obj_once(&l_LeanExport_Scan_pushNatList___closed__2, &l_LeanExport_Scan_pushNatList___closed__2_once, _init_l_LeanExport_Scan_pushNatList___closed__2);
v___x_938_ = 0;
v___x_939_ = lean_byte_array_copy_slice(v___x_934_, v___x_935_, v_b_932_, v___x_936_, v___x_937_, v___x_938_);
return v___x_939_;
}
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__1(void){
_start:
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__0));
v___x_951_ = lean_string_to_utf8(v___x_950_);
return v___x_951_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__2(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__1, &l_LeanExport_Scan_pushDecl___closed__1_once, _init_l_LeanExport_Scan_pushDecl___closed__1);
v___x_953_ = lean_byte_array_size(v___x_952_);
return v___x_953_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__4(void){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__3));
v___x_956_ = lean_string_to_utf8(v___x_955_);
return v___x_956_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__5(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__4, &l_LeanExport_Scan_pushDecl___closed__4_once, _init_l_LeanExport_Scan_pushDecl___closed__4);
v___x_958_ = lean_byte_array_size(v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__7(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__6));
v___x_961_ = lean_string_to_utf8(v___x_960_);
return v___x_961_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__8(void){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__7, &l_LeanExport_Scan_pushDecl___closed__7_once, _init_l_LeanExport_Scan_pushDecl___closed__7);
v___x_963_ = lean_byte_array_size(v___x_962_);
return v___x_963_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__10(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__9));
v___x_966_ = lean_string_to_utf8(v___x_965_);
return v___x_966_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__11(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__10, &l_LeanExport_Scan_pushDecl___closed__10_once, _init_l_LeanExport_Scan_pushDecl___closed__10);
v___x_968_ = lean_byte_array_size(v___x_967_);
return v___x_968_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__13(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__12));
v___x_971_ = lean_string_to_utf8(v___x_970_);
return v___x_971_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__14(void){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_973_ = lean_byte_array_size(v___x_972_);
return v___x_973_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__16(void){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__15));
v___x_976_ = lean_string_to_utf8(v___x_975_);
return v___x_976_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__17(void){
_start:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__16, &l_LeanExport_Scan_pushDecl___closed__16_once, _init_l_LeanExport_Scan_pushDecl___closed__16);
v___x_978_ = lean_byte_array_size(v___x_977_);
return v___x_978_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__19(void){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_980_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__18));
v___x_981_ = lean_string_to_utf8(v___x_980_);
return v___x_981_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__20(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__19, &l_LeanExport_Scan_pushDecl___closed__19_once, _init_l_LeanExport_Scan_pushDecl___closed__19);
v___x_983_ = lean_byte_array_size(v___x_982_);
return v___x_983_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__22(void){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_985_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__21));
v___x_986_ = lean_string_to_utf8(v___x_985_);
return v___x_986_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__23(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_987_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__22, &l_LeanExport_Scan_pushDecl___closed__22_once, _init_l_LeanExport_Scan_pushDecl___closed__22);
v___x_988_ = lean_byte_array_size(v___x_987_);
return v___x_988_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__25(void){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_990_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__24));
v___x_991_ = lean_string_to_utf8(v___x_990_);
return v___x_991_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__26(void){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_992_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__25, &l_LeanExport_Scan_pushDecl___closed__25_once, _init_l_LeanExport_Scan_pushDecl___closed__25);
v___x_993_ = lean_byte_array_size(v___x_992_);
return v___x_993_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__28(void){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_995_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__27));
v___x_996_ = lean_string_to_utf8(v___x_995_);
return v___x_996_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__29(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_997_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__28, &l_LeanExport_Scan_pushDecl___closed__28_once, _init_l_LeanExport_Scan_pushDecl___closed__28);
v___x_998_ = lean_byte_array_size(v___x_997_);
return v___x_998_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__31(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = ((lean_object*)(l_LeanExport_Scan_pushDecl___closed__30));
v___x_1001_ = lean_string_to_utf8(v___x_1000_);
return v___x_1001_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushDecl___closed__32(void){
_start:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__31, &l_LeanExport_Scan_pushDecl___closed__31_once, _init_l_LeanExport_Scan_pushDecl___closed__31);
v___x_1003_ = lean_byte_array_size(v___x_1002_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushDecl(lean_object* v_b_1004_, lean_object* v_x_1005_){
_start:
{
switch(lean_ptr_tag(v_x_1005_))
{
case 0:
{
lean_object* v_cv_1006_; uint8_t v_isUnsafe_1007_; lean_object* v___y_1009_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; lean_object* v___x_1039_; 
v_cv_1006_ = lean_ctor_get(v_x_1005_, 0);
lean_inc_ref(v_cv_1006_);
v_isUnsafe_1007_ = lean_ctor_get_uint8(v_x_1005_, sizeof(void*)*1);
lean_dec_ref_known(v_x_1005_, 1);
v___x_1034_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__1, &l_LeanExport_Scan_pushDecl___closed__1_once, _init_l_LeanExport_Scan_pushDecl___closed__1);
v___x_1035_ = lean_unsigned_to_nat(0u);
v___x_1036_ = lean_byte_array_size(v_b_1004_);
v___x_1037_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__2, &l_LeanExport_Scan_pushDecl___closed__2_once, _init_l_LeanExport_Scan_pushDecl___closed__2);
v___x_1038_ = 0;
v___x_1039_ = lean_byte_array_copy_slice(v___x_1034_, v___x_1035_, v_b_1004_, v___x_1036_, v___x_1037_, v___x_1038_);
if (v_isUnsafe_1007_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1040_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_1041_ = lean_byte_array_size(v___x_1039_);
v___x_1042_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_1043_ = lean_byte_array_copy_slice(v___x_1040_, v___x_1035_, v___x_1039_, v___x_1041_, v___x_1042_, v_isUnsafe_1007_);
v___y_1009_ = v___x_1043_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1044_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_1045_ = lean_byte_array_size(v___x_1039_);
v___x_1046_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_1047_ = lean_byte_array_copy_slice(v___x_1044_, v___x_1035_, v___x_1039_, v___x_1045_, v___x_1046_, v___x_1038_);
v___y_1009_ = v___x_1047_;
goto v___jp_1008_;
}
v___jp_1008_:
{
lean_object* v_name_1010_; lean_object* v_levelParams_1011_; lean_object* v_type_1012_; uint8_t v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; lean_object* v___x_1020_; lean_object* v_b_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v_b_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; uint8_t v___x_1032_; lean_object* v___x_1033_; 
v_name_1010_ = lean_ctor_get(v_cv_1006_, 0);
lean_inc(v_name_1010_);
v_levelParams_1011_ = lean_ctor_get(v_cv_1006_, 1);
lean_inc(v_levelParams_1011_);
v_type_1012_ = lean_ctor_get(v_cv_1006_, 2);
lean_inc(v_type_1012_);
lean_dec_ref(v_cv_1006_);
v___x_1013_ = 44;
v___x_1014_ = lean_byte_array_push(v___y_1009_, v___x_1013_);
v___x_1015_ = lean_byte_array_size(v___x_1014_);
v___x_1016_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1017_ = lean_unsigned_to_nat(0u);
v___x_1018_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1019_ = 0;
v___x_1020_ = lean_byte_array_copy_slice(v___x_1016_, v___x_1017_, v___x_1014_, v___x_1015_, v___x_1018_, v___x_1019_);
v_b_1021_ = l_LeanExport_Scan_pushNatList(v___x_1020_, v_levelParams_1011_);
lean_dec(v_levelParams_1011_);
v___x_1022_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1023_ = lean_byte_array_size(v_b_1021_);
v___x_1024_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1025_ = lean_byte_array_copy_slice(v___x_1022_, v___x_1017_, v_b_1021_, v___x_1023_, v___x_1024_, v___x_1019_);
v_b_1026_ = l_LeanExport_Scan_pushNat(v___x_1025_, v_name_1010_);
lean_dec(v_name_1010_);
v___x_1027_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1028_ = lean_byte_array_size(v_b_1026_);
v___x_1029_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1030_ = lean_byte_array_copy_slice(v___x_1027_, v___x_1017_, v_b_1026_, v___x_1028_, v___x_1029_, v___x_1019_);
v___x_1031_ = l_LeanExport_Scan_pushNat(v___x_1030_, v_type_1012_);
lean_dec(v_type_1012_);
v___x_1032_ = 125;
v___x_1033_ = lean_byte_array_push(v___x_1031_, v___x_1032_);
return v___x_1033_;
}
}
case 1:
{
lean_object* v_cv_1048_; lean_object* v_value_1049_; lean_object* v_hints_1050_; lean_object* v_safety_1051_; lean_object* v_all_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v_b_1059_; lean_object* v___x_1060_; lean_object* v_name_1061_; lean_object* v_levelParams_1062_; lean_object* v_type_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v_b_1067_; uint8_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v_b_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v_b_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v_b_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v_b_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; uint8_t v___x_1095_; lean_object* v___x_1096_; 
v_cv_1048_ = lean_ctor_get(v_x_1005_, 0);
lean_inc_ref(v_cv_1048_);
v_value_1049_ = lean_ctor_get(v_x_1005_, 1);
lean_inc(v_value_1049_);
v_hints_1050_ = lean_ctor_get(v_x_1005_, 2);
lean_inc(v_hints_1050_);
v_safety_1051_ = lean_ctor_get(v_x_1005_, 3);
lean_inc_ref(v_safety_1051_);
v_all_1052_ = lean_ctor_get(v_x_1005_, 4);
lean_inc(v_all_1052_);
lean_dec_ref_known(v_x_1005_, 5);
v___x_1053_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__4, &l_LeanExport_Scan_pushDecl___closed__4_once, _init_l_LeanExport_Scan_pushDecl___closed__4);
v___x_1054_ = lean_unsigned_to_nat(0u);
v___x_1055_ = lean_byte_array_size(v_b_1004_);
v___x_1056_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__5, &l_LeanExport_Scan_pushDecl___closed__5_once, _init_l_LeanExport_Scan_pushDecl___closed__5);
v___x_1057_ = 0;
v___x_1058_ = lean_byte_array_copy_slice(v___x_1053_, v___x_1054_, v_b_1004_, v___x_1055_, v___x_1056_, v___x_1057_);
v_b_1059_ = l_LeanExport_Scan_pushNatList(v___x_1058_, v_all_1052_);
lean_dec(v_all_1052_);
v___x_1060_ = lean_byte_array_size(v_b_1059_);
v_name_1061_ = lean_ctor_get(v_cv_1048_, 0);
lean_inc(v_name_1061_);
v_levelParams_1062_ = lean_ctor_get(v_cv_1048_, 1);
lean_inc(v_levelParams_1062_);
v_type_1063_ = lean_ctor_get(v_cv_1048_, 2);
lean_inc(v_type_1063_);
lean_dec_ref(v_cv_1048_);
v___x_1064_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__7, &l_LeanExport_Scan_pushDecl___closed__7_once, _init_l_LeanExport_Scan_pushDecl___closed__7);
v___x_1065_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__8, &l_LeanExport_Scan_pushDecl___closed__8_once, _init_l_LeanExport_Scan_pushDecl___closed__8);
v___x_1066_ = lean_byte_array_copy_slice(v___x_1064_, v___x_1054_, v_b_1059_, v___x_1060_, v___x_1065_, v___x_1057_);
v_b_1067_ = l_LeanExport_Scan_pushHints(v___x_1066_, v_hints_1050_);
lean_dec(v_hints_1050_);
v___x_1068_ = 44;
v___x_1069_ = lean_byte_array_push(v_b_1067_, v___x_1068_);
v___x_1070_ = lean_byte_array_size(v___x_1069_);
v___x_1071_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1072_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1073_ = lean_byte_array_copy_slice(v___x_1071_, v___x_1054_, v___x_1069_, v___x_1070_, v___x_1072_, v___x_1057_);
v_b_1074_ = l_LeanExport_Scan_pushNatList(v___x_1073_, v_levelParams_1062_);
lean_dec(v_levelParams_1062_);
v___x_1075_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1076_ = lean_byte_array_size(v_b_1074_);
v___x_1077_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1078_ = lean_byte_array_copy_slice(v___x_1075_, v___x_1054_, v_b_1074_, v___x_1076_, v___x_1077_, v___x_1057_);
v_b_1079_ = l_LeanExport_Scan_pushNat(v___x_1078_, v_name_1061_);
lean_dec(v_name_1061_);
v___x_1080_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__10, &l_LeanExport_Scan_pushDecl___closed__10_once, _init_l_LeanExport_Scan_pushDecl___closed__10);
v___x_1081_ = lean_byte_array_size(v_b_1079_);
v___x_1082_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__11, &l_LeanExport_Scan_pushDecl___closed__11_once, _init_l_LeanExport_Scan_pushDecl___closed__11);
v___x_1083_ = lean_byte_array_copy_slice(v___x_1080_, v___x_1054_, v_b_1079_, v___x_1081_, v___x_1082_, v___x_1057_);
v_b_1084_ = l_LeanExport_Scan_pushStr(v___x_1083_, v_safety_1051_);
lean_dec_ref(v_safety_1051_);
v___x_1085_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1086_ = lean_byte_array_size(v_b_1084_);
v___x_1087_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1088_ = lean_byte_array_copy_slice(v___x_1085_, v___x_1054_, v_b_1084_, v___x_1086_, v___x_1087_, v___x_1057_);
v_b_1089_ = l_LeanExport_Scan_pushNat(v___x_1088_, v_type_1063_);
lean_dec(v_type_1063_);
v___x_1090_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1091_ = lean_byte_array_size(v_b_1089_);
v___x_1092_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1093_ = lean_byte_array_copy_slice(v___x_1090_, v___x_1054_, v_b_1089_, v___x_1091_, v___x_1092_, v___x_1057_);
v___x_1094_ = l_LeanExport_Scan_pushNat(v___x_1093_, v_value_1049_);
lean_dec(v_value_1049_);
v___x_1095_ = 125;
v___x_1096_ = lean_byte_array_push(v___x_1094_, v___x_1095_);
return v___x_1096_;
}
case 2:
{
lean_object* v_cv_1097_; lean_object* v_value_1098_; lean_object* v_all_1099_; lean_object* v___x_1100_; lean_object* v_name_1101_; lean_object* v_levelParams_1102_; lean_object* v_type_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; lean_object* v___x_1108_; lean_object* v_b_1109_; uint8_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v_b_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v_b_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v_b_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; lean_object* v___x_1133_; 
v_cv_1097_ = lean_ctor_get(v_x_1005_, 0);
lean_inc_ref(v_cv_1097_);
v_value_1098_ = lean_ctor_get(v_x_1005_, 1);
lean_inc(v_value_1098_);
v_all_1099_ = lean_ctor_get(v_x_1005_, 2);
lean_inc(v_all_1099_);
lean_dec_ref_known(v_x_1005_, 3);
v___x_1100_ = lean_byte_array_size(v_b_1004_);
v_name_1101_ = lean_ctor_get(v_cv_1097_, 0);
lean_inc(v_name_1101_);
v_levelParams_1102_ = lean_ctor_get(v_cv_1097_, 1);
lean_inc(v_levelParams_1102_);
v_type_1103_ = lean_ctor_get(v_cv_1097_, 2);
lean_inc(v_type_1103_);
lean_dec_ref(v_cv_1097_);
v___x_1104_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__16, &l_LeanExport_Scan_pushDecl___closed__16_once, _init_l_LeanExport_Scan_pushDecl___closed__16);
v___x_1105_ = lean_unsigned_to_nat(0u);
v___x_1106_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__17, &l_LeanExport_Scan_pushDecl___closed__17_once, _init_l_LeanExport_Scan_pushDecl___closed__17);
v___x_1107_ = 0;
v___x_1108_ = lean_byte_array_copy_slice(v___x_1104_, v___x_1105_, v_b_1004_, v___x_1100_, v___x_1106_, v___x_1107_);
v_b_1109_ = l_LeanExport_Scan_pushNatList(v___x_1108_, v_all_1099_);
lean_dec(v_all_1099_);
v___x_1110_ = 44;
v___x_1111_ = lean_byte_array_push(v_b_1109_, v___x_1110_);
v___x_1112_ = lean_byte_array_size(v___x_1111_);
v___x_1113_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1114_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1115_ = lean_byte_array_copy_slice(v___x_1113_, v___x_1105_, v___x_1111_, v___x_1112_, v___x_1114_, v___x_1107_);
v_b_1116_ = l_LeanExport_Scan_pushNatList(v___x_1115_, v_levelParams_1102_);
lean_dec(v_levelParams_1102_);
v___x_1117_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1118_ = lean_byte_array_size(v_b_1116_);
v___x_1119_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1120_ = lean_byte_array_copy_slice(v___x_1117_, v___x_1105_, v_b_1116_, v___x_1118_, v___x_1119_, v___x_1107_);
v_b_1121_ = l_LeanExport_Scan_pushNat(v___x_1120_, v_name_1101_);
lean_dec(v_name_1101_);
v___x_1122_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1123_ = lean_byte_array_size(v_b_1121_);
v___x_1124_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1125_ = lean_byte_array_copy_slice(v___x_1122_, v___x_1105_, v_b_1121_, v___x_1123_, v___x_1124_, v___x_1107_);
v_b_1126_ = l_LeanExport_Scan_pushNat(v___x_1125_, v_type_1103_);
lean_dec(v_type_1103_);
v___x_1127_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1128_ = lean_byte_array_size(v_b_1126_);
v___x_1129_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1130_ = lean_byte_array_copy_slice(v___x_1127_, v___x_1105_, v_b_1126_, v___x_1128_, v___x_1129_, v___x_1107_);
v___x_1131_ = l_LeanExport_Scan_pushNat(v___x_1130_, v_value_1098_);
lean_dec(v_value_1098_);
v___x_1132_ = 125;
v___x_1133_ = lean_byte_array_push(v___x_1131_, v___x_1132_);
return v___x_1133_;
}
case 3:
{
lean_object* v_cv_1134_; lean_object* v_value_1135_; uint8_t v_isUnsafe_1136_; lean_object* v_all_1137_; lean_object* v___y_1139_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; uint8_t v___x_1173_; lean_object* v___x_1174_; lean_object* v_b_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v_cv_1134_ = lean_ctor_get(v_x_1005_, 0);
lean_inc_ref(v_cv_1134_);
v_value_1135_ = lean_ctor_get(v_x_1005_, 1);
lean_inc(v_value_1135_);
v_isUnsafe_1136_ = lean_ctor_get_uint8(v_x_1005_, sizeof(void*)*3);
v_all_1137_ = lean_ctor_get(v_x_1005_, 2);
lean_inc(v_all_1137_);
lean_dec_ref_known(v_x_1005_, 3);
v___x_1169_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__19, &l_LeanExport_Scan_pushDecl___closed__19_once, _init_l_LeanExport_Scan_pushDecl___closed__19);
v___x_1170_ = lean_unsigned_to_nat(0u);
v___x_1171_ = lean_byte_array_size(v_b_1004_);
v___x_1172_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__20, &l_LeanExport_Scan_pushDecl___closed__20_once, _init_l_LeanExport_Scan_pushDecl___closed__20);
v___x_1173_ = 0;
v___x_1174_ = lean_byte_array_copy_slice(v___x_1169_, v___x_1170_, v_b_1004_, v___x_1171_, v___x_1172_, v___x_1173_);
v_b_1175_ = l_LeanExport_Scan_pushNatList(v___x_1174_, v_all_1137_);
lean_dec(v_all_1137_);
v___x_1176_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__13, &l_LeanExport_Scan_pushIndType___closed__13_once, _init_l_LeanExport_Scan_pushIndType___closed__13);
v___x_1177_ = lean_byte_array_size(v_b_1175_);
v___x_1178_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__14, &l_LeanExport_Scan_pushIndType___closed__14_once, _init_l_LeanExport_Scan_pushIndType___closed__14);
v___x_1179_ = lean_byte_array_copy_slice(v___x_1176_, v___x_1170_, v_b_1175_, v___x_1177_, v___x_1178_, v___x_1173_);
if (v_isUnsafe_1136_ == 0)
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1180_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_1181_ = lean_byte_array_size(v___x_1179_);
v___x_1182_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_1183_ = lean_byte_array_copy_slice(v___x_1180_, v___x_1170_, v___x_1179_, v___x_1181_, v___x_1182_, v_isUnsafe_1136_);
v___y_1139_ = v___x_1183_;
goto v___jp_1138_;
}
else
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1184_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_1185_ = lean_byte_array_size(v___x_1179_);
v___x_1186_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_1187_ = lean_byte_array_copy_slice(v___x_1184_, v___x_1170_, v___x_1179_, v___x_1185_, v___x_1186_, v___x_1173_);
v___y_1139_ = v___x_1187_;
goto v___jp_1138_;
}
v___jp_1138_:
{
lean_object* v_name_1140_; lean_object* v_levelParams_1141_; lean_object* v_type_1142_; uint8_t v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; uint8_t v___x_1149_; lean_object* v___x_1150_; lean_object* v_b_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v_b_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v_b_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; uint8_t v___x_1167_; lean_object* v___x_1168_; 
v_name_1140_ = lean_ctor_get(v_cv_1134_, 0);
lean_inc(v_name_1140_);
v_levelParams_1141_ = lean_ctor_get(v_cv_1134_, 1);
lean_inc(v_levelParams_1141_);
v_type_1142_ = lean_ctor_get(v_cv_1134_, 2);
lean_inc(v_type_1142_);
lean_dec_ref(v_cv_1134_);
v___x_1143_ = 44;
v___x_1144_ = lean_byte_array_push(v___y_1139_, v___x_1143_);
v___x_1145_ = lean_byte_array_size(v___x_1144_);
v___x_1146_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1147_ = lean_unsigned_to_nat(0u);
v___x_1148_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1149_ = 0;
v___x_1150_ = lean_byte_array_copy_slice(v___x_1146_, v___x_1147_, v___x_1144_, v___x_1145_, v___x_1148_, v___x_1149_);
v_b_1151_ = l_LeanExport_Scan_pushNatList(v___x_1150_, v_levelParams_1141_);
lean_dec(v_levelParams_1141_);
v___x_1152_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1153_ = lean_byte_array_size(v_b_1151_);
v___x_1154_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1155_ = lean_byte_array_copy_slice(v___x_1152_, v___x_1147_, v_b_1151_, v___x_1153_, v___x_1154_, v___x_1149_);
v_b_1156_ = l_LeanExport_Scan_pushNat(v___x_1155_, v_name_1140_);
lean_dec(v_name_1140_);
v___x_1157_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1158_ = lean_byte_array_size(v_b_1156_);
v___x_1159_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1160_ = lean_byte_array_copy_slice(v___x_1157_, v___x_1147_, v_b_1156_, v___x_1158_, v___x_1159_, v___x_1149_);
v_b_1161_ = l_LeanExport_Scan_pushNat(v___x_1160_, v_type_1142_);
lean_dec(v_type_1142_);
v___x_1162_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1163_ = lean_byte_array_size(v_b_1161_);
v___x_1164_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1165_ = lean_byte_array_copy_slice(v___x_1162_, v___x_1147_, v_b_1161_, v___x_1163_, v___x_1164_, v___x_1149_);
v___x_1166_ = l_LeanExport_Scan_pushNat(v___x_1165_, v_value_1135_);
lean_dec(v_value_1135_);
v___x_1167_ = 125;
v___x_1168_ = lean_byte_array_push(v___x_1166_, v___x_1167_);
return v___x_1168_;
}
}
case 4:
{
lean_object* v_cv_1188_; lean_object* v_kind_1189_; lean_object* v___x_1190_; lean_object* v_name_1191_; lean_object* v_levelParams_1192_; lean_object* v_type_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; uint8_t v___x_1197_; lean_object* v___x_1198_; lean_object* v_b_1199_; uint8_t v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v_b_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v_b_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; uint8_t v___x_1217_; lean_object* v___x_1218_; 
v_cv_1188_ = lean_ctor_get(v_x_1005_, 0);
lean_inc_ref(v_cv_1188_);
v_kind_1189_ = lean_ctor_get(v_x_1005_, 1);
lean_inc_ref(v_kind_1189_);
lean_dec_ref_known(v_x_1005_, 2);
v___x_1190_ = lean_byte_array_size(v_b_1004_);
v_name_1191_ = lean_ctor_get(v_cv_1188_, 0);
lean_inc(v_name_1191_);
v_levelParams_1192_ = lean_ctor_get(v_cv_1188_, 1);
lean_inc(v_levelParams_1192_);
v_type_1193_ = lean_ctor_get(v_cv_1188_, 2);
lean_inc(v_type_1193_);
lean_dec_ref(v_cv_1188_);
v___x_1194_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__22, &l_LeanExport_Scan_pushDecl___closed__22_once, _init_l_LeanExport_Scan_pushDecl___closed__22);
v___x_1195_ = lean_unsigned_to_nat(0u);
v___x_1196_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__23, &l_LeanExport_Scan_pushDecl___closed__23_once, _init_l_LeanExport_Scan_pushDecl___closed__23);
v___x_1197_ = 0;
v___x_1198_ = lean_byte_array_copy_slice(v___x_1194_, v___x_1195_, v_b_1004_, v___x_1190_, v___x_1196_, v___x_1197_);
v_b_1199_ = l_LeanExport_Scan_pushStr(v___x_1198_, v_kind_1189_);
lean_dec_ref(v_kind_1189_);
v___x_1200_ = 44;
v___x_1201_ = lean_byte_array_push(v_b_1199_, v___x_1200_);
v___x_1202_ = lean_byte_array_size(v___x_1201_);
v___x_1203_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__1, &l_LeanExport_Scan_pushLevelParamsName___closed__1_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__1);
v___x_1204_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__2, &l_LeanExport_Scan_pushLevelParamsName___closed__2_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__2);
v___x_1205_ = lean_byte_array_copy_slice(v___x_1203_, v___x_1195_, v___x_1201_, v___x_1202_, v___x_1204_, v___x_1197_);
v_b_1206_ = l_LeanExport_Scan_pushNatList(v___x_1205_, v_levelParams_1192_);
lean_dec(v_levelParams_1192_);
v___x_1207_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1208_ = lean_byte_array_size(v_b_1206_);
v___x_1209_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1210_ = lean_byte_array_copy_slice(v___x_1207_, v___x_1195_, v_b_1206_, v___x_1208_, v___x_1209_, v___x_1197_);
v_b_1211_ = l_LeanExport_Scan_pushNat(v___x_1210_, v_name_1191_);
lean_dec(v_name_1191_);
v___x_1212_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1213_ = lean_byte_array_size(v_b_1211_);
v___x_1214_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1215_ = lean_byte_array_copy_slice(v___x_1212_, v___x_1195_, v_b_1211_, v___x_1213_, v___x_1214_, v___x_1197_);
v___x_1216_ = l_LeanExport_Scan_pushNat(v___x_1215_, v_type_1193_);
lean_dec(v_type_1193_);
v___x_1217_ = 125;
v___x_1218_ = lean_byte_array_push(v___x_1216_, v___x_1217_);
return v___x_1218_;
}
case 5:
{
lean_object* v_types_1219_; lean_object* v_ctors_1220_; lean_object* v_recs_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; lean_object* v___x_1227_; lean_object* v_b_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v_b_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; lean_object* v___x_1240_; 
v_types_1219_ = lean_ctor_get(v_x_1005_, 0);
lean_inc(v_types_1219_);
v_ctors_1220_ = lean_ctor_get(v_x_1005_, 1);
lean_inc(v_ctors_1220_);
v_recs_1221_ = lean_ctor_get(v_x_1005_, 2);
lean_inc(v_recs_1221_);
lean_dec_ref_known(v_x_1005_, 3);
v___x_1222_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__25, &l_LeanExport_Scan_pushDecl___closed__25_once, _init_l_LeanExport_Scan_pushDecl___closed__25);
v___x_1223_ = lean_unsigned_to_nat(0u);
v___x_1224_ = lean_byte_array_size(v_b_1004_);
v___x_1225_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__26, &l_LeanExport_Scan_pushDecl___closed__26_once, _init_l_LeanExport_Scan_pushDecl___closed__26);
v___x_1226_ = 0;
v___x_1227_ = lean_byte_array_copy_slice(v___x_1222_, v___x_1223_, v_b_1004_, v___x_1224_, v___x_1225_, v___x_1226_);
v_b_1228_ = l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__0(v___x_1227_, v_ctors_1220_);
v___x_1229_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__28, &l_LeanExport_Scan_pushDecl___closed__28_once, _init_l_LeanExport_Scan_pushDecl___closed__28);
v___x_1230_ = lean_byte_array_size(v_b_1228_);
v___x_1231_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__29, &l_LeanExport_Scan_pushDecl___closed__29_once, _init_l_LeanExport_Scan_pushDecl___closed__29);
v___x_1232_ = lean_byte_array_copy_slice(v___x_1229_, v___x_1223_, v_b_1228_, v___x_1230_, v___x_1231_, v___x_1226_);
v_b_1233_ = l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__1(v___x_1232_, v_recs_1221_);
v___x_1234_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__31, &l_LeanExport_Scan_pushDecl___closed__31_once, _init_l_LeanExport_Scan_pushDecl___closed__31);
v___x_1235_ = lean_byte_array_size(v_b_1233_);
v___x_1236_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__32, &l_LeanExport_Scan_pushDecl___closed__32_once, _init_l_LeanExport_Scan_pushDecl___closed__32);
v___x_1237_ = lean_byte_array_copy_slice(v___x_1234_, v___x_1223_, v_b_1233_, v___x_1235_, v___x_1236_, v___x_1226_);
v___x_1238_ = l_LeanExport_Scan_pushListWith___at___00LeanExport_Scan_pushDecl_spec__2(v___x_1237_, v_types_1219_);
v___x_1239_ = 125;
v___x_1240_ = lean_byte_array_push(v___x_1238_, v___x_1239_);
return v___x_1240_;
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__1(void){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1242_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__0));
v___x_1243_ = lean_string_to_utf8(v___x_1242_);
return v___x_1243_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__2(void){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1244_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1245_ = lean_byte_array_size(v___x_1244_);
return v___x_1245_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__4(void){
_start:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1247_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__3));
v___x_1248_ = lean_string_to_utf8(v___x_1247_);
return v___x_1248_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__5(void){
_start:
{
lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1249_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__4, &l_LeanExport_Scan_writeMdataLine___closed__4_once, _init_l_LeanExport_Scan_writeMdataLine___closed__4);
v___x_1250_ = lean_byte_array_size(v___x_1249_);
return v___x_1250_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__7(void){
_start:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1252_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__6));
v___x_1253_ = lean_string_to_utf8(v___x_1252_);
return v___x_1253_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__8(void){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1254_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__7, &l_LeanExport_Scan_writeMdataLine___closed__7_once, _init_l_LeanExport_Scan_writeMdataLine___closed__7);
v___x_1255_ = lean_byte_array_size(v___x_1254_);
return v___x_1255_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__10(void){
_start:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = ((lean_object*)(l_LeanExport_Scan_writeMdataLine___closed__9));
v___x_1258_ = lean_string_to_utf8(v___x_1257_);
return v___x_1258_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeMdataLine___closed__11(void){
_start:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; 
v___x_1259_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1260_ = lean_byte_array_size(v___x_1259_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeMdataLine(lean_object* v_i_1261_, lean_object* v_data_1262_, lean_object* v_e_1263_, lean_object* v_b_1264_){
_start:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v_b_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v_b_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1265_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1266_ = lean_unsigned_to_nat(0u);
v___x_1267_ = lean_byte_array_size(v_b_1264_);
v___x_1268_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1269_ = 0;
v___x_1270_ = lean_byte_array_copy_slice(v___x_1265_, v___x_1266_, v_b_1264_, v___x_1267_, v___x_1268_, v___x_1269_);
v_b_1271_ = l_LeanExport_Scan_pushNat(v___x_1270_, v_i_1261_);
v___x_1272_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__4, &l_LeanExport_Scan_writeMdataLine___closed__4_once, _init_l_LeanExport_Scan_writeMdataLine___closed__4);
v___x_1273_ = lean_byte_array_size(v_b_1271_);
v___x_1274_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__5, &l_LeanExport_Scan_writeMdataLine___closed__5_once, _init_l_LeanExport_Scan_writeMdataLine___closed__5);
v___x_1275_ = lean_byte_array_copy_slice(v___x_1272_, v___x_1266_, v_b_1271_, v___x_1273_, v___x_1274_, v___x_1269_);
lean_inc_ref(v_data_1262_);
v___x_1276_ = lean_string_to_utf8(v_data_1262_);
v___x_1277_ = lean_byte_array_size(v___x_1275_);
v___x_1278_ = lean_byte_array_size(v___x_1276_);
v_b_1279_ = lean_byte_array_copy_slice(v___x_1276_, v___x_1266_, v___x_1275_, v___x_1277_, v___x_1278_, v___x_1269_);
lean_dec_ref(v___x_1276_);
v___x_1280_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__7, &l_LeanExport_Scan_writeMdataLine___closed__7_once, _init_l_LeanExport_Scan_writeMdataLine___closed__7);
v___x_1281_ = lean_byte_array_size(v_b_1279_);
v___x_1282_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__8, &l_LeanExport_Scan_writeMdataLine___closed__8_once, _init_l_LeanExport_Scan_writeMdataLine___closed__8);
v___x_1283_ = lean_byte_array_copy_slice(v___x_1280_, v___x_1266_, v_b_1279_, v___x_1281_, v___x_1282_, v___x_1269_);
v___x_1284_ = l_LeanExport_Scan_pushNat(v___x_1283_, v_e_1263_);
v___x_1285_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1286_ = lean_byte_array_size(v___x_1284_);
v___x_1287_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1288_ = lean_byte_array_copy_slice(v___x_1285_, v___x_1266_, v___x_1284_, v___x_1286_, v___x_1287_, v___x_1269_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeMdataLine___boxed(lean_object* v_i_1289_, lean_object* v_data_1290_, lean_object* v_e_1291_, lean_object* v_b_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l_LeanExport_Scan_writeMdataLine(v_i_1289_, v_data_1290_, v_e_1291_, v_b_1292_);
lean_dec(v_e_1291_);
lean_dec_ref(v_data_1290_);
lean_dec(v_i_1289_);
return v_res_1293_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__1(void){
_start:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1295_ = ((lean_object*)(l_LeanExport_Scan_writeHeaderLine___closed__0));
v___x_1296_ = lean_string_to_utf8(v___x_1295_);
return v___x_1296_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__2(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1297_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__1, &l_LeanExport_Scan_writeHeaderLine___closed__1_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__1);
v___x_1298_ = lean_byte_array_size(v___x_1297_);
return v___x_1298_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__4(void){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1300_ = ((lean_object*)(l_LeanExport_Scan_writeHeaderLine___closed__3));
v___x_1301_ = lean_string_to_utf8(v___x_1300_);
return v___x_1301_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeHeaderLine___closed__5(void){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1302_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1303_ = lean_byte_array_size(v___x_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeHeaderLine(lean_object* v_m_1304_, lean_object* v_b_1305_){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; uint8_t v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v___x_1306_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__1, &l_LeanExport_Scan_writeHeaderLine___closed__1_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__1);
v___x_1307_ = lean_unsigned_to_nat(0u);
v___x_1308_ = lean_byte_array_size(v_b_1305_);
v___x_1309_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__2, &l_LeanExport_Scan_writeHeaderLine___closed__2_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__2);
v___x_1310_ = 0;
v___x_1311_ = lean_byte_array_copy_slice(v___x_1306_, v___x_1307_, v_b_1305_, v___x_1308_, v___x_1309_, v___x_1310_);
lean_inc_ref(v_m_1304_);
v___x_1312_ = lean_string_to_utf8(v_m_1304_);
v___x_1313_ = lean_byte_array_size(v___x_1311_);
v___x_1314_ = lean_byte_array_size(v___x_1312_);
v___x_1315_ = lean_byte_array_copy_slice(v___x_1312_, v___x_1307_, v___x_1311_, v___x_1313_, v___x_1314_, v___x_1310_);
lean_dec_ref(v___x_1312_);
v___x_1316_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1317_ = lean_byte_array_size(v___x_1315_);
v___x_1318_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1319_ = lean_byte_array_copy_slice(v___x_1316_, v___x_1307_, v___x_1315_, v___x_1317_, v___x_1318_, v___x_1310_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeHeaderLine___boxed(lean_object* v_m_1320_, lean_object* v_b_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_LeanExport_Scan_writeHeaderLine(v_m_1320_, v_b_1321_);
lean_dec_ref(v_m_1320_);
return v_res_1322_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__1(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__0));
v___x_1325_ = lean_string_to_utf8(v___x_1324_);
return v___x_1325_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__2(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__1, &l_LeanExport_Scan_writeNameLine___closed__1_once, _init_l_LeanExport_Scan_writeNameLine___closed__1);
v___x_1327_ = lean_byte_array_size(v___x_1326_);
return v___x_1327_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__4(void){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1329_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__3));
v___x_1330_ = lean_string_to_utf8(v___x_1329_);
return v___x_1330_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__5(void){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__4, &l_LeanExport_Scan_writeNameLine___closed__4_once, _init_l_LeanExport_Scan_writeNameLine___closed__4);
v___x_1332_ = lean_byte_array_size(v___x_1331_);
return v___x_1332_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__7(void){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1334_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__6));
v___x_1335_ = lean_string_to_utf8(v___x_1334_);
return v___x_1335_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__8(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__7, &l_LeanExport_Scan_writeNameLine___closed__7_once, _init_l_LeanExport_Scan_writeNameLine___closed__7);
v___x_1337_ = lean_byte_array_size(v___x_1336_);
return v___x_1337_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__10(void){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1339_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__9));
v___x_1340_ = lean_string_to_utf8(v___x_1339_);
return v___x_1340_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__11(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1341_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__10, &l_LeanExport_Scan_writeNameLine___closed__10_once, _init_l_LeanExport_Scan_writeNameLine___closed__10);
v___x_1342_ = lean_byte_array_size(v___x_1341_);
return v___x_1342_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__13(void){
_start:
{
lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1344_ = ((lean_object*)(l_LeanExport_Scan_writeNameLine___closed__12));
v___x_1345_ = lean_string_to_utf8(v___x_1344_);
return v___x_1345_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeNameLine___closed__14(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__13, &l_LeanExport_Scan_writeNameLine___closed__13_once, _init_l_LeanExport_Scan_writeNameLine___closed__13);
v___x_1347_ = lean_byte_array_size(v___x_1346_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeNameLine(lean_object* v_i_1348_, lean_object* v_r_1349_, lean_object* v_b_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; uint8_t v___x_1355_; lean_object* v___x_1356_; lean_object* v_b_1357_; 
v___x_1351_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__1, &l_LeanExport_Scan_writeNameLine___closed__1_once, _init_l_LeanExport_Scan_writeNameLine___closed__1);
v___x_1352_ = lean_unsigned_to_nat(0u);
v___x_1353_ = lean_byte_array_size(v_b_1350_);
v___x_1354_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__2, &l_LeanExport_Scan_writeNameLine___closed__2_once, _init_l_LeanExport_Scan_writeNameLine___closed__2);
v___x_1355_ = 0;
v___x_1356_ = lean_byte_array_copy_slice(v___x_1351_, v___x_1352_, v_b_1350_, v___x_1353_, v___x_1354_, v___x_1355_);
v_b_1357_ = l_LeanExport_Scan_pushNat(v___x_1356_, v_i_1348_);
if (lean_ptr_tag(v_r_1349_) == 0)
{
lean_object* v_pre_1358_; lean_object* v_s_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v_b_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v_pre_1358_ = lean_ctor_get(v_r_1349_, 0);
v_s_1359_ = lean_ctor_get(v_r_1349_, 1);
v___x_1360_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__4, &l_LeanExport_Scan_writeNameLine___closed__4_once, _init_l_LeanExport_Scan_writeNameLine___closed__4);
v___x_1361_ = lean_byte_array_size(v_b_1357_);
v___x_1362_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__5, &l_LeanExport_Scan_writeNameLine___closed__5_once, _init_l_LeanExport_Scan_writeNameLine___closed__5);
v___x_1363_ = lean_byte_array_copy_slice(v___x_1360_, v___x_1352_, v_b_1357_, v___x_1361_, v___x_1362_, v___x_1355_);
v_b_1364_ = l_LeanExport_Scan_pushNat(v___x_1363_, v_pre_1358_);
v___x_1365_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__7, &l_LeanExport_Scan_writeNameLine___closed__7_once, _init_l_LeanExport_Scan_writeNameLine___closed__7);
v___x_1366_ = lean_byte_array_size(v_b_1364_);
v___x_1367_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__8, &l_LeanExport_Scan_writeNameLine___closed__8_once, _init_l_LeanExport_Scan_writeNameLine___closed__8);
v___x_1368_ = lean_byte_array_copy_slice(v___x_1365_, v___x_1352_, v_b_1364_, v___x_1366_, v___x_1367_, v___x_1355_);
v___x_1369_ = l_LeanExport_Scan_pushStr(v___x_1368_, v_s_1359_);
v___x_1370_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1371_ = lean_byte_array_size(v___x_1369_);
v___x_1372_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1373_ = lean_byte_array_copy_slice(v___x_1370_, v___x_1352_, v___x_1369_, v___x_1371_, v___x_1372_, v___x_1355_);
return v___x_1373_;
}
else
{
lean_object* v_pre_1374_; lean_object* v_n_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v_b_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v_pre_1374_ = lean_ctor_get(v_r_1349_, 0);
v_n_1375_ = lean_ctor_get(v_r_1349_, 1);
v___x_1376_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__10, &l_LeanExport_Scan_writeNameLine___closed__10_once, _init_l_LeanExport_Scan_writeNameLine___closed__10);
v___x_1377_ = lean_byte_array_size(v_b_1357_);
v___x_1378_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__11, &l_LeanExport_Scan_writeNameLine___closed__11_once, _init_l_LeanExport_Scan_writeNameLine___closed__11);
v___x_1379_ = lean_byte_array_copy_slice(v___x_1376_, v___x_1352_, v_b_1357_, v___x_1377_, v___x_1378_, v___x_1355_);
v_b_1380_ = l_LeanExport_Scan_pushNat(v___x_1379_, v_n_1375_);
v___x_1381_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__13, &l_LeanExport_Scan_writeNameLine___closed__13_once, _init_l_LeanExport_Scan_writeNameLine___closed__13);
v___x_1382_ = lean_byte_array_size(v_b_1380_);
v___x_1383_ = lean_obj_once(&l_LeanExport_Scan_writeNameLine___closed__14, &l_LeanExport_Scan_writeNameLine___closed__14_once, _init_l_LeanExport_Scan_writeNameLine___closed__14);
v___x_1384_ = lean_byte_array_copy_slice(v___x_1381_, v___x_1352_, v_b_1380_, v___x_1382_, v___x_1383_, v___x_1355_);
v___x_1385_ = l_LeanExport_Scan_pushNat(v___x_1384_, v_pre_1374_);
v___x_1386_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1387_ = lean_byte_array_size(v___x_1385_);
v___x_1388_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1389_ = lean_byte_array_copy_slice(v___x_1386_, v___x_1352_, v___x_1385_, v___x_1387_, v___x_1388_, v___x_1355_);
return v___x_1389_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeNameLine___boxed(lean_object* v_i_1390_, lean_object* v_r_1391_, lean_object* v_b_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_LeanExport_Scan_writeNameLine(v_i_1390_, v_r_1391_, v_b_1392_);
lean_dec_ref(v_r_1391_);
lean_dec(v_i_1390_);
return v_res_1393_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__1(void){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; 
v___x_1395_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__0));
v___x_1396_ = lean_string_to_utf8(v___x_1395_);
return v___x_1396_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__2(void){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1397_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__1, &l_LeanExport_Scan_writeLevelLine___closed__1_once, _init_l_LeanExport_Scan_writeLevelLine___closed__1);
v___x_1398_ = lean_byte_array_size(v___x_1397_);
return v___x_1398_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__4(void){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; 
v___x_1400_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__3));
v___x_1401_ = lean_string_to_utf8(v___x_1400_);
return v___x_1401_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__5(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__4, &l_LeanExport_Scan_writeLevelLine___closed__4_once, _init_l_LeanExport_Scan_writeLevelLine___closed__4);
v___x_1403_ = lean_byte_array_size(v___x_1402_);
return v___x_1403_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__7(void){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1405_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__6));
v___x_1406_ = lean_string_to_utf8(v___x_1405_);
return v___x_1406_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__8(void){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1407_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__7, &l_LeanExport_Scan_writeLevelLine___closed__7_once, _init_l_LeanExport_Scan_writeLevelLine___closed__7);
v___x_1408_ = lean_byte_array_size(v___x_1407_);
return v___x_1408_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__10(void){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__9));
v___x_1411_ = lean_string_to_utf8(v___x_1410_);
return v___x_1411_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__11(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1412_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__10, &l_LeanExport_Scan_writeLevelLine___closed__10_once, _init_l_LeanExport_Scan_writeLevelLine___closed__10);
v___x_1413_ = lean_byte_array_size(v___x_1412_);
return v___x_1413_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__13(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = ((lean_object*)(l_LeanExport_Scan_writeLevelLine___closed__12));
v___x_1416_ = lean_string_to_utf8(v___x_1415_);
return v___x_1416_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLevelLine___closed__14(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1417_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__13, &l_LeanExport_Scan_writeLevelLine___closed__13_once, _init_l_LeanExport_Scan_writeLevelLine___closed__13);
v___x_1418_ = lean_byte_array_size(v___x_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLevelLine(lean_object* v_i_1419_, lean_object* v_r_1420_, lean_object* v_b_1421_){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; lean_object* v___x_1427_; lean_object* v_b_1428_; 
v___x_1422_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__1, &l_LeanExport_Scan_writeLevelLine___closed__1_once, _init_l_LeanExport_Scan_writeLevelLine___closed__1);
v___x_1423_ = lean_unsigned_to_nat(0u);
v___x_1424_ = lean_byte_array_size(v_b_1421_);
v___x_1425_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__2, &l_LeanExport_Scan_writeLevelLine___closed__2_once, _init_l_LeanExport_Scan_writeLevelLine___closed__2);
v___x_1426_ = 0;
v___x_1427_ = lean_byte_array_copy_slice(v___x_1422_, v___x_1423_, v_b_1421_, v___x_1424_, v___x_1425_, v___x_1426_);
v_b_1428_ = l_LeanExport_Scan_pushNat(v___x_1427_, v_i_1419_);
switch(lean_ptr_tag(v_r_1420_))
{
case 0:
{
lean_object* v_u_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; 
v_u_1429_ = lean_ctor_get(v_r_1420_, 0);
lean_inc(v_u_1429_);
lean_dec_ref_known(v_r_1420_, 1);
v___x_1430_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__4, &l_LeanExport_Scan_writeLevelLine___closed__4_once, _init_l_LeanExport_Scan_writeLevelLine___closed__4);
v___x_1431_ = lean_byte_array_size(v_b_1428_);
v___x_1432_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__5, &l_LeanExport_Scan_writeLevelLine___closed__5_once, _init_l_LeanExport_Scan_writeLevelLine___closed__5);
v___x_1433_ = lean_byte_array_copy_slice(v___x_1430_, v___x_1423_, v_b_1428_, v___x_1431_, v___x_1432_, v___x_1426_);
v___x_1434_ = l_LeanExport_Scan_pushNat(v___x_1433_, v_u_1429_);
lean_dec(v_u_1429_);
v___x_1435_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1436_ = lean_byte_array_size(v___x_1434_);
v___x_1437_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1438_ = lean_byte_array_copy_slice(v___x_1435_, v___x_1423_, v___x_1434_, v___x_1436_, v___x_1437_, v___x_1426_);
return v___x_1438_;
}
case 1:
{
lean_object* v_u_1439_; lean_object* v_v_1440_; lean_object* v___x_1442_; uint8_t v_isShared_1443_; uint8_t v_isSharedCheck_1458_; 
v_u_1439_ = lean_ctor_get(v_r_1420_, 0);
v_v_1440_ = lean_ctor_get(v_r_1420_, 1);
v_isSharedCheck_1458_ = !lean_is_exclusive(v_r_1420_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1442_ = v_r_1420_;
v_isShared_1443_ = v_isSharedCheck_1458_;
goto v_resetjp_1441_;
}
else
{
lean_inc(v_v_1440_);
lean_inc(v_u_1439_);
lean_dec(v_r_1420_);
v___x_1442_ = lean_box(0);
v_isShared_1443_ = v_isSharedCheck_1458_;
goto v_resetjp_1441_;
}
v_resetjp_1441_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1450_; 
v___x_1444_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__7, &l_LeanExport_Scan_writeLevelLine___closed__7_once, _init_l_LeanExport_Scan_writeLevelLine___closed__7);
v___x_1445_ = lean_byte_array_size(v_b_1428_);
v___x_1446_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__8, &l_LeanExport_Scan_writeLevelLine___closed__8_once, _init_l_LeanExport_Scan_writeLevelLine___closed__8);
v___x_1447_ = lean_byte_array_copy_slice(v___x_1444_, v___x_1423_, v_b_1428_, v___x_1445_, v___x_1446_, v___x_1426_);
v___x_1448_ = lean_box(0);
if (v_isShared_1443_ == 0)
{
lean_ctor_set(v___x_1442_, 1, v___x_1448_);
lean_ctor_set(v___x_1442_, 0, v_v_1440_);
v___x_1450_ = v___x_1442_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_v_1440_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v___x_1448_);
v___x_1450_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1451_, 0, v_u_1439_);
lean_ctor_set(v___x_1451_, 1, v___x_1450_);
v___x_1452_ = l_LeanExport_Scan_pushNatList(v___x_1447_, v___x_1451_);
lean_dec_ref_known(v___x_1451_, 2);
v___x_1453_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1454_ = lean_byte_array_size(v___x_1452_);
v___x_1455_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1456_ = lean_byte_array_copy_slice(v___x_1453_, v___x_1423_, v___x_1452_, v___x_1454_, v___x_1455_, v___x_1426_);
return v___x_1456_;
}
}
}
case 2:
{
lean_object* v_u_1459_; lean_object* v_v_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1478_; 
v_u_1459_ = lean_ctor_get(v_r_1420_, 0);
v_v_1460_ = lean_ctor_get(v_r_1420_, 1);
v_isSharedCheck_1478_ = !lean_is_exclusive(v_r_1420_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1462_ = v_r_1420_;
v_isShared_1463_ = v_isSharedCheck_1478_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_v_1460_);
lean_inc(v_u_1459_);
lean_dec(v_r_1420_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1478_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1470_; 
v___x_1464_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__10, &l_LeanExport_Scan_writeLevelLine___closed__10_once, _init_l_LeanExport_Scan_writeLevelLine___closed__10);
v___x_1465_ = lean_byte_array_size(v_b_1428_);
v___x_1466_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__11, &l_LeanExport_Scan_writeLevelLine___closed__11_once, _init_l_LeanExport_Scan_writeLevelLine___closed__11);
v___x_1467_ = lean_byte_array_copy_slice(v___x_1464_, v___x_1423_, v_b_1428_, v___x_1465_, v___x_1466_, v___x_1426_);
v___x_1468_ = lean_box(0);
if (v_isShared_1463_ == 0)
{
lean_ctor_set_tag(v___x_1462_, 1);
lean_ctor_set(v___x_1462_, 1, v___x_1468_);
lean_ctor_set(v___x_1462_, 0, v_v_1460_);
v___x_1470_ = v___x_1462_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_v_1460_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v___x_1468_);
v___x_1470_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1471_, 0, v_u_1459_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
v___x_1472_ = l_LeanExport_Scan_pushNatList(v___x_1467_, v___x_1471_);
lean_dec_ref_known(v___x_1471_, 2);
v___x_1473_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1474_ = lean_byte_array_size(v___x_1472_);
v___x_1475_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1476_ = lean_byte_array_copy_slice(v___x_1473_, v___x_1423_, v___x_1472_, v___x_1474_, v___x_1475_, v___x_1426_);
return v___x_1476_;
}
}
}
case 3:
{
lean_object* v_n_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v_n_1479_ = lean_ctor_get(v_r_1420_, 0);
lean_inc(v_n_1479_);
lean_dec_ref_known(v_r_1420_, 1);
v___x_1480_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__13, &l_LeanExport_Scan_writeLevelLine___closed__13_once, _init_l_LeanExport_Scan_writeLevelLine___closed__13);
v___x_1481_ = lean_byte_array_size(v_b_1428_);
v___x_1482_ = lean_obj_once(&l_LeanExport_Scan_writeLevelLine___closed__14, &l_LeanExport_Scan_writeLevelLine___closed__14_once, _init_l_LeanExport_Scan_writeLevelLine___closed__14);
v___x_1483_ = lean_byte_array_copy_slice(v___x_1480_, v___x_1423_, v_b_1428_, v___x_1481_, v___x_1482_, v___x_1426_);
v___x_1484_ = l_LeanExport_Scan_pushNat(v___x_1483_, v_n_1479_);
lean_dec(v_n_1479_);
v___x_1485_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1486_ = lean_byte_array_size(v___x_1484_);
v___x_1487_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1488_ = lean_byte_array_copy_slice(v___x_1485_, v___x_1423_, v___x_1484_, v___x_1486_, v___x_1487_, v___x_1426_);
return v___x_1488_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLevelLine___boxed(lean_object* v_i_1489_, lean_object* v_r_1490_, lean_object* v_b_1491_){
_start:
{
lean_object* v_res_1492_; 
v_res_1492_ = l_LeanExport_Scan_writeLevelLine(v_i_1489_, v_r_1490_, v_b_1491_);
lean_dec(v_i_1489_);
return v_res_1492_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__1(void){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = ((lean_object*)(l_LeanExport_Scan_pushBinder___closed__0));
v___x_1495_ = lean_string_to_utf8(v___x_1494_);
return v___x_1495_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__2(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1496_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__1, &l_LeanExport_Scan_pushBinder___closed__1_once, _init_l_LeanExport_Scan_pushBinder___closed__1);
v___x_1497_ = lean_byte_array_size(v___x_1496_);
return v___x_1497_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__4(void){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1499_ = ((lean_object*)(l_LeanExport_Scan_pushBinder___closed__3));
v___x_1500_ = lean_string_to_utf8(v___x_1499_);
return v___x_1500_;
}
}
static lean_object* _init_l_LeanExport_Scan_pushBinder___closed__5(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1502_ = lean_byte_array_size(v___x_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBinder(lean_object* v_b_1503_, lean_object* v_name_1504_, uint8_t v_bi_1505_, lean_object* v_type_1506_, lean_object* v_body_1507_){
_start:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v_b_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v_b_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v_b_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1508_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__1, &l_LeanExport_Scan_pushBinder___closed__1_once, _init_l_LeanExport_Scan_pushBinder___closed__1);
v___x_1509_ = lean_unsigned_to_nat(0u);
v___x_1510_ = lean_byte_array_size(v_b_1503_);
v___x_1511_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__2, &l_LeanExport_Scan_pushBinder___closed__2_once, _init_l_LeanExport_Scan_pushBinder___closed__2);
v___x_1512_ = 0;
v___x_1513_ = lean_byte_array_copy_slice(v___x_1508_, v___x_1509_, v_b_1503_, v___x_1510_, v___x_1511_, v___x_1512_);
v___x_1514_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_bi_1505_);
v_b_1515_ = l_LeanExport_Scan_pushStr(v___x_1513_, v___x_1514_);
lean_dec_ref(v___x_1514_);
v___x_1516_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1517_ = lean_byte_array_size(v_b_1515_);
v___x_1518_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__5, &l_LeanExport_Scan_pushBinder___closed__5_once, _init_l_LeanExport_Scan_pushBinder___closed__5);
v___x_1519_ = lean_byte_array_copy_slice(v___x_1516_, v___x_1509_, v_b_1515_, v___x_1517_, v___x_1518_, v___x_1512_);
v_b_1520_ = l_LeanExport_Scan_pushNat(v___x_1519_, v_body_1507_);
v___x_1521_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1522_ = lean_byte_array_size(v_b_1520_);
v___x_1523_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1524_ = lean_byte_array_copy_slice(v___x_1521_, v___x_1509_, v_b_1520_, v___x_1522_, v___x_1523_, v___x_1512_);
v_b_1525_ = l_LeanExport_Scan_pushNat(v___x_1524_, v_name_1504_);
v___x_1526_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1527_ = lean_byte_array_size(v_b_1525_);
v___x_1528_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1529_ = lean_byte_array_copy_slice(v___x_1526_, v___x_1509_, v_b_1525_, v___x_1527_, v___x_1528_, v___x_1512_);
v___x_1530_ = l_LeanExport_Scan_pushNat(v___x_1529_, v_type_1506_);
v___x_1531_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1532_ = lean_byte_array_size(v___x_1530_);
v___x_1533_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1534_ = lean_byte_array_copy_slice(v___x_1531_, v___x_1509_, v___x_1530_, v___x_1532_, v___x_1533_, v___x_1512_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_pushBinder___boxed(lean_object* v_b_1535_, lean_object* v_name_1536_, lean_object* v_bi_1537_, lean_object* v_type_1538_, lean_object* v_body_1539_){
_start:
{
uint8_t v_bi_boxed_1540_; lean_object* v_res_1541_; 
v_bi_boxed_1540_ = lean_unbox(v_bi_1537_);
v_res_1541_ = l_LeanExport_Scan_pushBinder(v_b_1535_, v_name_1536_, v_bi_boxed_1540_, v_type_1538_, v_body_1539_);
lean_dec(v_body_1539_);
lean_dec(v_type_1538_);
lean_dec(v_name_1536_);
return v_res_1541_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__1(void){
_start:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1543_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__0));
v___x_1544_ = lean_string_to_utf8(v___x_1543_);
return v___x_1544_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__2(void){
_start:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__1, &l_LeanExport_Scan_writeExprLine___closed__1_once, _init_l_LeanExport_Scan_writeExprLine___closed__1);
v___x_1546_ = lean_byte_array_size(v___x_1545_);
return v___x_1546_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__4(void){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__3));
v___x_1549_ = lean_string_to_utf8(v___x_1548_);
return v___x_1549_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__5(void){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__4, &l_LeanExport_Scan_writeExprLine___closed__4_once, _init_l_LeanExport_Scan_writeExprLine___closed__4);
v___x_1551_ = lean_byte_array_size(v___x_1550_);
return v___x_1551_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__7(void){
_start:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1553_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__6));
v___x_1554_ = lean_string_to_utf8(v___x_1553_);
return v___x_1554_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__8(void){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__7, &l_LeanExport_Scan_writeExprLine___closed__7_once, _init_l_LeanExport_Scan_writeExprLine___closed__7);
v___x_1556_ = lean_byte_array_size(v___x_1555_);
return v___x_1556_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__10(void){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1558_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__9));
v___x_1559_ = lean_string_to_utf8(v___x_1558_);
return v___x_1559_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__11(void){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__10, &l_LeanExport_Scan_writeExprLine___closed__10_once, _init_l_LeanExport_Scan_writeExprLine___closed__10);
v___x_1561_ = lean_byte_array_size(v___x_1560_);
return v___x_1561_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__13(void){
_start:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__12));
v___x_1564_ = lean_string_to_utf8(v___x_1563_);
return v___x_1564_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__14(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__13, &l_LeanExport_Scan_writeExprLine___closed__13_once, _init_l_LeanExport_Scan_writeExprLine___closed__13);
v___x_1566_ = lean_byte_array_size(v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__16(void){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__15));
v___x_1569_ = lean_string_to_utf8(v___x_1568_);
return v___x_1569_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__17(void){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; 
v___x_1570_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1571_ = lean_byte_array_size(v___x_1570_);
return v___x_1571_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__19(void){
_start:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1573_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__18));
v___x_1574_ = lean_string_to_utf8(v___x_1573_);
return v___x_1574_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__20(void){
_start:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1575_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__19, &l_LeanExport_Scan_writeExprLine___closed__19_once, _init_l_LeanExport_Scan_writeExprLine___closed__19);
v___x_1576_ = lean_byte_array_size(v___x_1575_);
return v___x_1576_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__22(void){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1578_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__21));
v___x_1579_ = lean_string_to_utf8(v___x_1578_);
return v___x_1579_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__23(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__22, &l_LeanExport_Scan_writeExprLine___closed__22_once, _init_l_LeanExport_Scan_writeExprLine___closed__22);
v___x_1581_ = lean_byte_array_size(v___x_1580_);
return v___x_1581_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__25(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__24));
v___x_1584_ = lean_string_to_utf8(v___x_1583_);
return v___x_1584_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__26(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1585_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__25, &l_LeanExport_Scan_writeExprLine___closed__25_once, _init_l_LeanExport_Scan_writeExprLine___closed__25);
v___x_1586_ = lean_byte_array_size(v___x_1585_);
return v___x_1586_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__28(void){
_start:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__27));
v___x_1589_ = lean_string_to_utf8(v___x_1588_);
return v___x_1589_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__29(void){
_start:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__28, &l_LeanExport_Scan_writeExprLine___closed__28_once, _init_l_LeanExport_Scan_writeExprLine___closed__28);
v___x_1591_ = lean_byte_array_size(v___x_1590_);
return v___x_1591_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__31(void){
_start:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__30));
v___x_1594_ = lean_string_to_utf8(v___x_1593_);
return v___x_1594_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__32(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__31, &l_LeanExport_Scan_writeExprLine___closed__31_once, _init_l_LeanExport_Scan_writeExprLine___closed__31);
v___x_1596_ = lean_byte_array_size(v___x_1595_);
return v___x_1596_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__34(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__33));
v___x_1599_ = lean_string_to_utf8(v___x_1598_);
return v___x_1599_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__35(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__34, &l_LeanExport_Scan_writeExprLine___closed__34_once, _init_l_LeanExport_Scan_writeExprLine___closed__34);
v___x_1601_ = lean_byte_array_size(v___x_1600_);
return v___x_1601_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__37(void){
_start:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1603_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__36));
v___x_1604_ = lean_string_to_utf8(v___x_1603_);
return v___x_1604_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__38(void){
_start:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1605_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__37, &l_LeanExport_Scan_writeExprLine___closed__37_once, _init_l_LeanExport_Scan_writeExprLine___closed__37);
v___x_1606_ = lean_byte_array_size(v___x_1605_);
return v___x_1606_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__40(void){
_start:
{
lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1608_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__39));
v___x_1609_ = lean_string_to_utf8(v___x_1608_);
return v___x_1609_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__41(void){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__40, &l_LeanExport_Scan_writeExprLine___closed__40_once, _init_l_LeanExport_Scan_writeExprLine___closed__40);
v___x_1611_ = lean_byte_array_size(v___x_1610_);
return v___x_1611_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__43(void){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1613_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__42));
v___x_1614_ = lean_string_to_utf8(v___x_1613_);
return v___x_1614_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__44(void){
_start:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1615_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__43, &l_LeanExport_Scan_writeExprLine___closed__43_once, _init_l_LeanExport_Scan_writeExprLine___closed__43);
v___x_1616_ = lean_byte_array_size(v___x_1615_);
return v___x_1616_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__46(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__45));
v___x_1619_ = lean_string_to_utf8(v___x_1618_);
return v___x_1619_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__47(void){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__46, &l_LeanExport_Scan_writeExprLine___closed__46_once, _init_l_LeanExport_Scan_writeExprLine___closed__46);
v___x_1621_ = lean_byte_array_size(v___x_1620_);
return v___x_1621_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__49(void){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1623_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__48));
v___x_1624_ = lean_string_to_utf8(v___x_1623_);
return v___x_1624_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__50(void){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__49, &l_LeanExport_Scan_writeExprLine___closed__49_once, _init_l_LeanExport_Scan_writeExprLine___closed__49);
v___x_1626_ = lean_byte_array_size(v___x_1625_);
return v___x_1626_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__52(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__51));
v___x_1629_ = lean_string_to_utf8(v___x_1628_);
return v___x_1629_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__53(void){
_start:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1630_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__52, &l_LeanExport_Scan_writeExprLine___closed__52_once, _init_l_LeanExport_Scan_writeExprLine___closed__52);
v___x_1631_ = lean_byte_array_size(v___x_1630_);
return v___x_1631_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__55(void){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1633_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__54));
v___x_1634_ = lean_string_to_utf8(v___x_1633_);
return v___x_1634_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeExprLine___closed__56(void){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1635_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__55, &l_LeanExport_Scan_writeExprLine___closed__55_once, _init_l_LeanExport_Scan_writeExprLine___closed__55);
v___x_1636_ = lean_byte_array_size(v___x_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeExprLine(lean_object* v_i_1638_, lean_object* v_r_1639_, lean_object* v_b_1640_){
_start:
{
switch(lean_ptr_tag(v_r_1639_))
{
case 0:
{
lean_object* v_k_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; uint8_t v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v_k_1641_ = lean_ctor_get(v_r_1639_, 0);
v___x_1642_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__1, &l_LeanExport_Scan_writeExprLine___closed__1_once, _init_l_LeanExport_Scan_writeExprLine___closed__1);
v___x_1643_ = lean_unsigned_to_nat(0u);
v___x_1644_ = lean_byte_array_size(v_b_1640_);
v___x_1645_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__2, &l_LeanExport_Scan_writeExprLine___closed__2_once, _init_l_LeanExport_Scan_writeExprLine___closed__2);
v___x_1646_ = 0;
v___x_1647_ = lean_byte_array_copy_slice(v___x_1642_, v___x_1643_, v_b_1640_, v___x_1644_, v___x_1645_, v___x_1646_);
v___x_1648_ = l_LeanExport_Scan_pushNat(v___x_1647_, v_k_1641_);
v___x_1649_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__4, &l_LeanExport_Scan_writeExprLine___closed__4_once, _init_l_LeanExport_Scan_writeExprLine___closed__4);
v___x_1650_ = lean_byte_array_size(v___x_1648_);
v___x_1651_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__5, &l_LeanExport_Scan_writeExprLine___closed__5_once, _init_l_LeanExport_Scan_writeExprLine___closed__5);
v___x_1652_ = lean_byte_array_copy_slice(v___x_1649_, v___x_1643_, v___x_1648_, v___x_1650_, v___x_1651_, v___x_1646_);
v___x_1653_ = l_LeanExport_Scan_pushNat(v___x_1652_, v_i_1638_);
v___x_1654_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1655_ = lean_byte_array_size(v___x_1653_);
v___x_1656_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1657_ = lean_byte_array_copy_slice(v___x_1654_, v___x_1643_, v___x_1653_, v___x_1655_, v___x_1656_, v___x_1646_);
return v___x_1657_;
}
case 1:
{
lean_object* v_u_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v_u_1658_ = lean_ctor_get(v_r_1639_, 0);
v___x_1659_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1660_ = lean_unsigned_to_nat(0u);
v___x_1661_ = lean_byte_array_size(v_b_1640_);
v___x_1662_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1663_ = 0;
v___x_1664_ = lean_byte_array_copy_slice(v___x_1659_, v___x_1660_, v_b_1640_, v___x_1661_, v___x_1662_, v___x_1663_);
v___x_1665_ = l_LeanExport_Scan_pushNat(v___x_1664_, v_i_1638_);
v___x_1666_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__7, &l_LeanExport_Scan_writeExprLine___closed__7_once, _init_l_LeanExport_Scan_writeExprLine___closed__7);
v___x_1667_ = lean_byte_array_size(v___x_1665_);
v___x_1668_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__8, &l_LeanExport_Scan_writeExprLine___closed__8_once, _init_l_LeanExport_Scan_writeExprLine___closed__8);
v___x_1669_ = lean_byte_array_copy_slice(v___x_1666_, v___x_1660_, v___x_1665_, v___x_1667_, v___x_1668_, v___x_1663_);
v___x_1670_ = l_LeanExport_Scan_pushNat(v___x_1669_, v_u_1658_);
v___x_1671_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1672_ = lean_byte_array_size(v___x_1670_);
v___x_1673_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1674_ = lean_byte_array_copy_slice(v___x_1671_, v___x_1660_, v___x_1670_, v___x_1672_, v___x_1673_, v___x_1663_);
return v___x_1674_;
}
case 2:
{
lean_object* v_name_1675_; lean_object* v_us_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; uint8_t v___x_1681_; lean_object* v___x_1682_; lean_object* v_b_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v_b_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v_name_1675_ = lean_ctor_get(v_r_1639_, 0);
v_us_1676_ = lean_ctor_get(v_r_1639_, 1);
v___x_1677_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__10, &l_LeanExport_Scan_writeExprLine___closed__10_once, _init_l_LeanExport_Scan_writeExprLine___closed__10);
v___x_1678_ = lean_unsigned_to_nat(0u);
v___x_1679_ = lean_byte_array_size(v_b_1640_);
v___x_1680_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__11, &l_LeanExport_Scan_writeExprLine___closed__11_once, _init_l_LeanExport_Scan_writeExprLine___closed__11);
v___x_1681_ = 0;
v___x_1682_ = lean_byte_array_copy_slice(v___x_1677_, v___x_1678_, v_b_1640_, v___x_1679_, v___x_1680_, v___x_1681_);
v_b_1683_ = l_LeanExport_Scan_pushNat(v___x_1682_, v_name_1675_);
v___x_1684_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__13, &l_LeanExport_Scan_writeExprLine___closed__13_once, _init_l_LeanExport_Scan_writeExprLine___closed__13);
v___x_1685_ = lean_byte_array_size(v_b_1683_);
v___x_1686_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__14, &l_LeanExport_Scan_writeExprLine___closed__14_once, _init_l_LeanExport_Scan_writeExprLine___closed__14);
v___x_1687_ = lean_byte_array_copy_slice(v___x_1684_, v___x_1678_, v_b_1683_, v___x_1685_, v___x_1686_, v___x_1681_);
v_b_1688_ = l_LeanExport_Scan_pushNatList(v___x_1687_, v_us_1676_);
v___x_1689_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1690_ = lean_byte_array_size(v_b_1688_);
v___x_1691_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__17, &l_LeanExport_Scan_writeExprLine___closed__17_once, _init_l_LeanExport_Scan_writeExprLine___closed__17);
v___x_1692_ = lean_byte_array_copy_slice(v___x_1689_, v___x_1678_, v_b_1688_, v___x_1690_, v___x_1691_, v___x_1681_);
v___x_1693_ = l_LeanExport_Scan_pushNat(v___x_1692_, v_i_1638_);
v___x_1694_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1695_ = lean_byte_array_size(v___x_1693_);
v___x_1696_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1697_ = lean_byte_array_copy_slice(v___x_1694_, v___x_1678_, v___x_1693_, v___x_1695_, v___x_1696_, v___x_1681_);
return v___x_1697_;
}
case 3:
{
lean_object* v_fn_1698_; lean_object* v_arg_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; lean_object* v___x_1705_; lean_object* v_b_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v_b_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v_fn_1698_ = lean_ctor_get(v_r_1639_, 0);
v_arg_1699_ = lean_ctor_get(v_r_1639_, 1);
v___x_1700_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__19, &l_LeanExport_Scan_writeExprLine___closed__19_once, _init_l_LeanExport_Scan_writeExprLine___closed__19);
v___x_1701_ = lean_unsigned_to_nat(0u);
v___x_1702_ = lean_byte_array_size(v_b_1640_);
v___x_1703_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__20, &l_LeanExport_Scan_writeExprLine___closed__20_once, _init_l_LeanExport_Scan_writeExprLine___closed__20);
v___x_1704_ = 0;
v___x_1705_ = lean_byte_array_copy_slice(v___x_1700_, v___x_1701_, v_b_1640_, v___x_1702_, v___x_1703_, v___x_1704_);
v_b_1706_ = l_LeanExport_Scan_pushNat(v___x_1705_, v_arg_1699_);
v___x_1707_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__22, &l_LeanExport_Scan_writeExprLine___closed__22_once, _init_l_LeanExport_Scan_writeExprLine___closed__22);
v___x_1708_ = lean_byte_array_size(v_b_1706_);
v___x_1709_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__23, &l_LeanExport_Scan_writeExprLine___closed__23_once, _init_l_LeanExport_Scan_writeExprLine___closed__23);
v___x_1710_ = lean_byte_array_copy_slice(v___x_1707_, v___x_1701_, v_b_1706_, v___x_1708_, v___x_1709_, v___x_1704_);
v_b_1711_ = l_LeanExport_Scan_pushNat(v___x_1710_, v_fn_1698_);
v___x_1712_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1713_ = lean_byte_array_size(v_b_1711_);
v___x_1714_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__17, &l_LeanExport_Scan_writeExprLine___closed__17_once, _init_l_LeanExport_Scan_writeExprLine___closed__17);
v___x_1715_ = lean_byte_array_copy_slice(v___x_1712_, v___x_1701_, v_b_1711_, v___x_1713_, v___x_1714_, v___x_1704_);
v___x_1716_ = l_LeanExport_Scan_pushNat(v___x_1715_, v_i_1638_);
v___x_1717_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1718_ = lean_byte_array_size(v___x_1716_);
v___x_1719_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1720_ = lean_byte_array_copy_slice(v___x_1717_, v___x_1701_, v___x_1716_, v___x_1718_, v___x_1719_, v___x_1704_);
return v___x_1720_;
}
case 4:
{
lean_object* v_name_1721_; uint8_t v_binderInfo_1722_; lean_object* v_type_1723_; lean_object* v_body_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; uint8_t v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v_b_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v_b_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v_b_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v_name_1721_ = lean_ctor_get(v_r_1639_, 0);
v_binderInfo_1722_ = lean_ctor_get_uint8(v_r_1639_, sizeof(void*)*3);
v_type_1723_ = lean_ctor_get(v_r_1639_, 1);
v_body_1724_ = lean_ctor_get(v_r_1639_, 2);
v___x_1725_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1726_ = lean_unsigned_to_nat(0u);
v___x_1727_ = lean_byte_array_size(v_b_1640_);
v___x_1728_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1729_ = 0;
v___x_1730_ = lean_byte_array_copy_slice(v___x_1725_, v___x_1726_, v_b_1640_, v___x_1727_, v___x_1728_, v___x_1729_);
v___x_1731_ = l_LeanExport_Scan_pushNat(v___x_1730_, v_i_1638_);
v___x_1732_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__25, &l_LeanExport_Scan_writeExprLine___closed__25_once, _init_l_LeanExport_Scan_writeExprLine___closed__25);
v___x_1733_ = lean_byte_array_size(v___x_1731_);
v___x_1734_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__26, &l_LeanExport_Scan_writeExprLine___closed__26_once, _init_l_LeanExport_Scan_writeExprLine___closed__26);
v___x_1735_ = lean_byte_array_copy_slice(v___x_1732_, v___x_1726_, v___x_1731_, v___x_1733_, v___x_1734_, v___x_1729_);
v___x_1736_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__1, &l_LeanExport_Scan_pushBinder___closed__1_once, _init_l_LeanExport_Scan_pushBinder___closed__1);
v___x_1737_ = lean_byte_array_size(v___x_1735_);
v___x_1738_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__2, &l_LeanExport_Scan_pushBinder___closed__2_once, _init_l_LeanExport_Scan_pushBinder___closed__2);
v___x_1739_ = lean_byte_array_copy_slice(v___x_1736_, v___x_1726_, v___x_1735_, v___x_1737_, v___x_1738_, v___x_1729_);
v___x_1740_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_binderInfo_1722_);
v_b_1741_ = l_LeanExport_Scan_pushStr(v___x_1739_, v___x_1740_);
lean_dec_ref(v___x_1740_);
v___x_1742_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1743_ = lean_byte_array_size(v_b_1741_);
v___x_1744_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__5, &l_LeanExport_Scan_pushBinder___closed__5_once, _init_l_LeanExport_Scan_pushBinder___closed__5);
v___x_1745_ = lean_byte_array_copy_slice(v___x_1742_, v___x_1726_, v_b_1741_, v___x_1743_, v___x_1744_, v___x_1729_);
v_b_1746_ = l_LeanExport_Scan_pushNat(v___x_1745_, v_body_1724_);
v___x_1747_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1748_ = lean_byte_array_size(v_b_1746_);
v___x_1749_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1750_ = lean_byte_array_copy_slice(v___x_1747_, v___x_1726_, v_b_1746_, v___x_1748_, v___x_1749_, v___x_1729_);
v_b_1751_ = l_LeanExport_Scan_pushNat(v___x_1750_, v_name_1721_);
v___x_1752_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1753_ = lean_byte_array_size(v_b_1751_);
v___x_1754_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1755_ = lean_byte_array_copy_slice(v___x_1752_, v___x_1726_, v_b_1751_, v___x_1753_, v___x_1754_, v___x_1729_);
v___x_1756_ = l_LeanExport_Scan_pushNat(v___x_1755_, v_type_1723_);
v___x_1757_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1758_ = lean_byte_array_size(v___x_1756_);
v___x_1759_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1760_ = lean_byte_array_copy_slice(v___x_1757_, v___x_1726_, v___x_1756_, v___x_1758_, v___x_1759_, v___x_1729_);
return v___x_1760_;
}
case 5:
{
lean_object* v_name_1761_; uint8_t v_binderInfo_1762_; lean_object* v_type_1763_; lean_object* v_body_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v_b_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v_b_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v_b_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v_b_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v_name_1761_ = lean_ctor_get(v_r_1639_, 0);
v_binderInfo_1762_ = lean_ctor_get_uint8(v_r_1639_, sizeof(void*)*3);
v_type_1763_ = lean_ctor_get(v_r_1639_, 1);
v_body_1764_ = lean_ctor_get(v_r_1639_, 2);
v___x_1765_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__28, &l_LeanExport_Scan_writeExprLine___closed__28_once, _init_l_LeanExport_Scan_writeExprLine___closed__28);
v___x_1766_ = lean_unsigned_to_nat(0u);
v___x_1767_ = lean_byte_array_size(v_b_1640_);
v___x_1768_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__29, &l_LeanExport_Scan_writeExprLine___closed__29_once, _init_l_LeanExport_Scan_writeExprLine___closed__29);
v___x_1769_ = 0;
v___x_1770_ = lean_byte_array_copy_slice(v___x_1765_, v___x_1766_, v_b_1640_, v___x_1767_, v___x_1768_, v___x_1769_);
v___x_1771_ = l_LeanExport_Scan_BinderInfoRec_spelling(v_binderInfo_1762_);
v_b_1772_ = l_LeanExport_Scan_pushStr(v___x_1770_, v___x_1771_);
lean_dec_ref(v___x_1771_);
v___x_1773_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__4, &l_LeanExport_Scan_pushBinder___closed__4_once, _init_l_LeanExport_Scan_pushBinder___closed__4);
v___x_1774_ = lean_byte_array_size(v_b_1772_);
v___x_1775_ = lean_obj_once(&l_LeanExport_Scan_pushBinder___closed__5, &l_LeanExport_Scan_pushBinder___closed__5_once, _init_l_LeanExport_Scan_pushBinder___closed__5);
v___x_1776_ = lean_byte_array_copy_slice(v___x_1773_, v___x_1766_, v_b_1772_, v___x_1774_, v___x_1775_, v___x_1769_);
v_b_1777_ = l_LeanExport_Scan_pushNat(v___x_1776_, v_body_1764_);
v___x_1778_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1779_ = lean_byte_array_size(v_b_1777_);
v___x_1780_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1781_ = lean_byte_array_copy_slice(v___x_1778_, v___x_1766_, v_b_1777_, v___x_1779_, v___x_1780_, v___x_1769_);
v_b_1782_ = l_LeanExport_Scan_pushNat(v___x_1781_, v_name_1761_);
v___x_1783_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1784_ = lean_byte_array_size(v_b_1782_);
v___x_1785_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1786_ = lean_byte_array_copy_slice(v___x_1783_, v___x_1766_, v_b_1782_, v___x_1784_, v___x_1785_, v___x_1769_);
v_b_1787_ = l_LeanExport_Scan_pushNat(v___x_1786_, v_type_1763_);
v___x_1788_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__16, &l_LeanExport_Scan_writeExprLine___closed__16_once, _init_l_LeanExport_Scan_writeExprLine___closed__16);
v___x_1789_ = lean_byte_array_size(v_b_1787_);
v___x_1790_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__17, &l_LeanExport_Scan_writeExprLine___closed__17_once, _init_l_LeanExport_Scan_writeExprLine___closed__17);
v___x_1791_ = lean_byte_array_copy_slice(v___x_1788_, v___x_1766_, v_b_1787_, v___x_1789_, v___x_1790_, v___x_1769_);
v___x_1792_ = l_LeanExport_Scan_pushNat(v___x_1791_, v_i_1638_);
v___x_1793_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1794_ = lean_byte_array_size(v___x_1792_);
v___x_1795_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1796_ = lean_byte_array_copy_slice(v___x_1793_, v___x_1766_, v___x_1792_, v___x_1794_, v___x_1795_, v___x_1769_);
return v___x_1796_;
}
case 6:
{
lean_object* v_name_1797_; lean_object* v_type_1798_; lean_object* v_value_1799_; lean_object* v_body_1800_; uint8_t v_nondep_1801_; lean_object* v___y_1803_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; uint8_t v___x_1824_; lean_object* v___x_1825_; lean_object* v_b_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v_b_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v_b_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; 
v_name_1797_ = lean_ctor_get(v_r_1639_, 0);
v_type_1798_ = lean_ctor_get(v_r_1639_, 1);
v_value_1799_ = lean_ctor_get(v_r_1639_, 2);
v_body_1800_ = lean_ctor_get(v_r_1639_, 3);
v_nondep_1801_ = lean_ctor_get_uint8(v_r_1639_, sizeof(void*)*4);
v___x_1820_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1821_ = lean_unsigned_to_nat(0u);
v___x_1822_ = lean_byte_array_size(v_b_1640_);
v___x_1823_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1824_ = 0;
v___x_1825_ = lean_byte_array_copy_slice(v___x_1820_, v___x_1821_, v_b_1640_, v___x_1822_, v___x_1823_, v___x_1824_);
v_b_1826_ = l_LeanExport_Scan_pushNat(v___x_1825_, v_i_1638_);
v___x_1827_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__31, &l_LeanExport_Scan_writeExprLine___closed__31_once, _init_l_LeanExport_Scan_writeExprLine___closed__31);
v___x_1828_ = lean_byte_array_size(v_b_1826_);
v___x_1829_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__32, &l_LeanExport_Scan_writeExprLine___closed__32_once, _init_l_LeanExport_Scan_writeExprLine___closed__32);
v___x_1830_ = lean_byte_array_copy_slice(v___x_1827_, v___x_1821_, v_b_1826_, v___x_1828_, v___x_1829_, v___x_1824_);
v_b_1831_ = l_LeanExport_Scan_pushNat(v___x_1830_, v_body_1800_);
v___x_1832_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__4, &l_LeanExport_Scan_pushLevelParamsName___closed__4_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__4);
v___x_1833_ = lean_byte_array_size(v_b_1831_);
v___x_1834_ = lean_obj_once(&l_LeanExport_Scan_pushLevelParamsName___closed__5, &l_LeanExport_Scan_pushLevelParamsName___closed__5_once, _init_l_LeanExport_Scan_pushLevelParamsName___closed__5);
v___x_1835_ = lean_byte_array_copy_slice(v___x_1832_, v___x_1821_, v_b_1831_, v___x_1833_, v___x_1834_, v___x_1824_);
v_b_1836_ = l_LeanExport_Scan_pushNat(v___x_1835_, v_name_1797_);
v___x_1837_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__34, &l_LeanExport_Scan_writeExprLine___closed__34_once, _init_l_LeanExport_Scan_writeExprLine___closed__34);
v___x_1838_ = lean_byte_array_size(v_b_1836_);
v___x_1839_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__35, &l_LeanExport_Scan_writeExprLine___closed__35_once, _init_l_LeanExport_Scan_writeExprLine___closed__35);
v___x_1840_ = lean_byte_array_copy_slice(v___x_1837_, v___x_1821_, v_b_1836_, v___x_1838_, v___x_1839_, v___x_1824_);
if (v_nondep_1801_ == 0)
{
lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1841_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__1, &l_LeanExport_Scan_pushBool___closed__1_once, _init_l_LeanExport_Scan_pushBool___closed__1);
v___x_1842_ = lean_byte_array_size(v___x_1840_);
v___x_1843_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__2, &l_LeanExport_Scan_pushBool___closed__2_once, _init_l_LeanExport_Scan_pushBool___closed__2);
v___x_1844_ = lean_byte_array_copy_slice(v___x_1841_, v___x_1821_, v___x_1840_, v___x_1842_, v___x_1843_, v_nondep_1801_);
v___y_1803_ = v___x_1844_;
goto v___jp_1802_;
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1845_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__4, &l_LeanExport_Scan_pushBool___closed__4_once, _init_l_LeanExport_Scan_pushBool___closed__4);
v___x_1846_ = lean_byte_array_size(v___x_1840_);
v___x_1847_ = lean_obj_once(&l_LeanExport_Scan_pushBool___closed__5, &l_LeanExport_Scan_pushBool___closed__5_once, _init_l_LeanExport_Scan_pushBool___closed__5);
v___x_1848_ = lean_byte_array_copy_slice(v___x_1845_, v___x_1821_, v___x_1840_, v___x_1846_, v___x_1847_, v___x_1824_);
v___y_1803_ = v___x_1848_;
goto v___jp_1802_;
}
v___jp_1802_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint8_t v___x_1808_; lean_object* v___x_1809_; lean_object* v_b_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1804_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__10, &l_LeanExport_Scan_pushIndType___closed__10_once, _init_l_LeanExport_Scan_pushIndType___closed__10);
v___x_1805_ = lean_unsigned_to_nat(0u);
v___x_1806_ = lean_byte_array_size(v___y_1803_);
v___x_1807_ = lean_obj_once(&l_LeanExport_Scan_pushIndType___closed__11, &l_LeanExport_Scan_pushIndType___closed__11_once, _init_l_LeanExport_Scan_pushIndType___closed__11);
v___x_1808_ = 0;
v___x_1809_ = lean_byte_array_copy_slice(v___x_1804_, v___x_1805_, v___y_1803_, v___x_1806_, v___x_1807_, v___x_1808_);
v_b_1810_ = l_LeanExport_Scan_pushNat(v___x_1809_, v_type_1798_);
v___x_1811_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__13, &l_LeanExport_Scan_pushDecl___closed__13_once, _init_l_LeanExport_Scan_pushDecl___closed__13);
v___x_1812_ = lean_byte_array_size(v_b_1810_);
v___x_1813_ = lean_obj_once(&l_LeanExport_Scan_pushDecl___closed__14, &l_LeanExport_Scan_pushDecl___closed__14_once, _init_l_LeanExport_Scan_pushDecl___closed__14);
v___x_1814_ = lean_byte_array_copy_slice(v___x_1811_, v___x_1805_, v_b_1810_, v___x_1812_, v___x_1813_, v___x_1808_);
v___x_1815_ = l_LeanExport_Scan_pushNat(v___x_1814_, v_value_1799_);
v___x_1816_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1817_ = lean_byte_array_size(v___x_1815_);
v___x_1818_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1819_ = lean_byte_array_copy_slice(v___x_1816_, v___x_1805_, v___x_1815_, v___x_1817_, v___x_1818_, v___x_1808_);
return v___x_1819_;
}
}
case 7:
{
lean_object* v_typeName_1849_; lean_object* v_idx_1850_; lean_object* v_struct_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; lean_object* v___x_1857_; lean_object* v_b_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v_b_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v_b_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
v_typeName_1849_ = lean_ctor_get(v_r_1639_, 0);
v_idx_1850_ = lean_ctor_get(v_r_1639_, 1);
v_struct_1851_ = lean_ctor_get(v_r_1639_, 2);
v___x_1852_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1853_ = lean_unsigned_to_nat(0u);
v___x_1854_ = lean_byte_array_size(v_b_1640_);
v___x_1855_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1856_ = 0;
v___x_1857_ = lean_byte_array_copy_slice(v___x_1852_, v___x_1853_, v_b_1640_, v___x_1854_, v___x_1855_, v___x_1856_);
v_b_1858_ = l_LeanExport_Scan_pushNat(v___x_1857_, v_i_1638_);
v___x_1859_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__37, &l_LeanExport_Scan_writeExprLine___closed__37_once, _init_l_LeanExport_Scan_writeExprLine___closed__37);
v___x_1860_ = lean_byte_array_size(v_b_1858_);
v___x_1861_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__38, &l_LeanExport_Scan_writeExprLine___closed__38_once, _init_l_LeanExport_Scan_writeExprLine___closed__38);
v___x_1862_ = lean_byte_array_copy_slice(v___x_1859_, v___x_1853_, v_b_1858_, v___x_1860_, v___x_1861_, v___x_1856_);
v_b_1863_ = l_LeanExport_Scan_pushNat(v___x_1862_, v_idx_1850_);
v___x_1864_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__40, &l_LeanExport_Scan_writeExprLine___closed__40_once, _init_l_LeanExport_Scan_writeExprLine___closed__40);
v___x_1865_ = lean_byte_array_size(v_b_1863_);
v___x_1866_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__41, &l_LeanExport_Scan_writeExprLine___closed__41_once, _init_l_LeanExport_Scan_writeExprLine___closed__41);
v___x_1867_ = lean_byte_array_copy_slice(v___x_1864_, v___x_1853_, v_b_1863_, v___x_1865_, v___x_1866_, v___x_1856_);
v_b_1868_ = l_LeanExport_Scan_pushNat(v___x_1867_, v_struct_1851_);
v___x_1869_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__43, &l_LeanExport_Scan_writeExprLine___closed__43_once, _init_l_LeanExport_Scan_writeExprLine___closed__43);
v___x_1870_ = lean_byte_array_size(v_b_1868_);
v___x_1871_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__44, &l_LeanExport_Scan_writeExprLine___closed__44_once, _init_l_LeanExport_Scan_writeExprLine___closed__44);
v___x_1872_ = lean_byte_array_copy_slice(v___x_1869_, v___x_1853_, v_b_1868_, v___x_1870_, v___x_1871_, v___x_1856_);
v___x_1873_ = l_LeanExport_Scan_pushNat(v___x_1872_, v_typeName_1849_);
v___x_1874_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__10, &l_LeanExport_Scan_writeMdataLine___closed__10_once, _init_l_LeanExport_Scan_writeMdataLine___closed__10);
v___x_1875_ = lean_byte_array_size(v___x_1873_);
v___x_1876_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__11, &l_LeanExport_Scan_writeMdataLine___closed__11_once, _init_l_LeanExport_Scan_writeMdataLine___closed__11);
v___x_1877_ = lean_byte_array_copy_slice(v___x_1874_, v___x_1853_, v___x_1873_, v___x_1875_, v___x_1876_, v___x_1856_);
return v___x_1877_;
}
case 8:
{
lean_object* v_n_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; uint8_t v___x_1883_; lean_object* v___x_1884_; lean_object* v_b_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
v_n_1878_ = lean_ctor_get(v_r_1639_, 0);
v___x_1879_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1880_ = lean_unsigned_to_nat(0u);
v___x_1881_ = lean_byte_array_size(v_b_1640_);
v___x_1882_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1883_ = 0;
v___x_1884_ = lean_byte_array_copy_slice(v___x_1879_, v___x_1880_, v_b_1640_, v___x_1881_, v___x_1882_, v___x_1883_);
v_b_1885_ = l_LeanExport_Scan_pushNat(v___x_1884_, v_i_1638_);
v___x_1886_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__46, &l_LeanExport_Scan_writeExprLine___closed__46_once, _init_l_LeanExport_Scan_writeExprLine___closed__46);
v___x_1887_ = lean_byte_array_size(v_b_1885_);
v___x_1888_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__47, &l_LeanExport_Scan_writeExprLine___closed__47_once, _init_l_LeanExport_Scan_writeExprLine___closed__47);
v___x_1889_ = lean_byte_array_copy_slice(v___x_1886_, v___x_1880_, v_b_1885_, v___x_1887_, v___x_1888_, v___x_1883_);
v___x_1890_ = l_LeanExport_Scan_pushNat(v___x_1889_, v_n_1878_);
v___x_1891_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__49, &l_LeanExport_Scan_writeExprLine___closed__49_once, _init_l_LeanExport_Scan_writeExprLine___closed__49);
v___x_1892_ = lean_byte_array_size(v___x_1890_);
v___x_1893_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__50, &l_LeanExport_Scan_writeExprLine___closed__50_once, _init_l_LeanExport_Scan_writeExprLine___closed__50);
v___x_1894_ = lean_byte_array_copy_slice(v___x_1891_, v___x_1880_, v___x_1890_, v___x_1892_, v___x_1893_, v___x_1883_);
return v___x_1894_;
}
case 9:
{
lean_object* v_s_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; uint8_t v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
v_s_1895_ = lean_ctor_get(v_r_1639_, 0);
v___x_1896_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__1, &l_LeanExport_Scan_writeMdataLine___closed__1_once, _init_l_LeanExport_Scan_writeMdataLine___closed__1);
v___x_1897_ = lean_unsigned_to_nat(0u);
v___x_1898_ = lean_byte_array_size(v_b_1640_);
v___x_1899_ = lean_obj_once(&l_LeanExport_Scan_writeMdataLine___closed__2, &l_LeanExport_Scan_writeMdataLine___closed__2_once, _init_l_LeanExport_Scan_writeMdataLine___closed__2);
v___x_1900_ = 0;
v___x_1901_ = lean_byte_array_copy_slice(v___x_1896_, v___x_1897_, v_b_1640_, v___x_1898_, v___x_1899_, v___x_1900_);
v___x_1902_ = l_LeanExport_Scan_pushNat(v___x_1901_, v_i_1638_);
v___x_1903_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__52, &l_LeanExport_Scan_writeExprLine___closed__52_once, _init_l_LeanExport_Scan_writeExprLine___closed__52);
v___x_1904_ = lean_byte_array_size(v___x_1902_);
v___x_1905_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__53, &l_LeanExport_Scan_writeExprLine___closed__53_once, _init_l_LeanExport_Scan_writeExprLine___closed__53);
v___x_1906_ = lean_byte_array_copy_slice(v___x_1903_, v___x_1897_, v___x_1902_, v___x_1904_, v___x_1905_, v___x_1900_);
v___x_1907_ = l_LeanExport_Scan_pushStr(v___x_1906_, v_s_1895_);
v___x_1908_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1909_ = lean_byte_array_size(v___x_1907_);
v___x_1910_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1911_ = lean_byte_array_copy_slice(v___x_1908_, v___x_1897_, v___x_1907_, v___x_1909_, v___x_1910_, v___x_1900_);
return v___x_1911_;
}
case 10:
{
lean_object* v_b_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; lean_object* v___x_1918_; lean_object* v_b_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
v_b_1912_ = lean_ctor_get(v_r_1639_, 0);
v___x_1913_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__55, &l_LeanExport_Scan_writeExprLine___closed__55_once, _init_l_LeanExport_Scan_writeExprLine___closed__55);
v___x_1914_ = lean_unsigned_to_nat(0u);
v___x_1915_ = lean_byte_array_size(v_b_1640_);
v___x_1916_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__56, &l_LeanExport_Scan_writeExprLine___closed__56_once, _init_l_LeanExport_Scan_writeExprLine___closed__56);
v___x_1917_ = 0;
v___x_1918_ = lean_byte_array_copy_slice(v___x_1913_, v___x_1914_, v_b_1640_, v___x_1915_, v___x_1916_, v___x_1917_);
v_b_1919_ = l_LeanExport_Scan_pushHex(v___x_1918_, v_b_1912_);
v___x_1920_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__4, &l_LeanExport_Scan_writeExprLine___closed__4_once, _init_l_LeanExport_Scan_writeExprLine___closed__4);
v___x_1921_ = lean_byte_array_size(v_b_1919_);
v___x_1922_ = lean_obj_once(&l_LeanExport_Scan_writeExprLine___closed__5, &l_LeanExport_Scan_writeExprLine___closed__5_once, _init_l_LeanExport_Scan_writeExprLine___closed__5);
v___x_1923_ = lean_byte_array_copy_slice(v___x_1920_, v___x_1914_, v_b_1919_, v___x_1921_, v___x_1922_, v___x_1917_);
v___x_1924_ = l_LeanExport_Scan_pushNat(v___x_1923_, v_i_1638_);
v___x_1925_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1926_ = lean_byte_array_size(v___x_1924_);
v___x_1927_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1928_ = lean_byte_array_copy_slice(v___x_1925_, v___x_1914_, v___x_1924_, v___x_1926_, v___x_1927_, v___x_1917_);
return v___x_1928_;
}
case 11:
{
lean_object* v_expr_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v_expr_1929_ = lean_ctor_get(v_r_1639_, 0);
v___x_1930_ = ((lean_object*)(l_LeanExport_Scan_writeExprLine___closed__57));
v___x_1931_ = l_LeanExport_Scan_writeMdataLine(v_i_1638_, v___x_1930_, v_expr_1929_, v_b_1640_);
return v___x_1931_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeExprLine___boxed(lean_object* v_i_1932_, lean_object* v_r_1933_, lean_object* v_b_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l_LeanExport_Scan_writeExprLine(v_i_1932_, v_r_1933_, v_b_1934_);
lean_dec_ref(v_r_1933_);
lean_dec(v_i_1932_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeDeclLine(lean_object* v_d_1936_, lean_object* v_b_1937_){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; uint8_t v___x_1943_; lean_object* v___x_1944_; 
v___x_1938_ = l_LeanExport_Scan_pushDecl(v_b_1937_, v_d_1936_);
v___x_1939_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__4, &l_LeanExport_Scan_writeHeaderLine___closed__4_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__4);
v___x_1940_ = lean_unsigned_to_nat(0u);
v___x_1941_ = lean_byte_array_size(v___x_1938_);
v___x_1942_ = lean_obj_once(&l_LeanExport_Scan_writeHeaderLine___closed__5, &l_LeanExport_Scan_writeHeaderLine___closed__5_once, _init_l_LeanExport_Scan_writeHeaderLine___closed__5);
v___x_1943_ = 0;
v___x_1944_ = lean_byte_array_copy_slice(v___x_1939_, v___x_1940_, v___x_1938_, v___x_1941_, v___x_1942_, v___x_1943_);
return v___x_1944_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLine___closed__1(void){
_start:
{
lean_object* v___x_1946_; lean_object* v___x_1947_; 
v___x_1946_ = ((lean_object*)(l_LeanExport_Scan_writeLine___closed__0));
v___x_1947_ = lean_string_to_utf8(v___x_1946_);
return v___x_1947_;
}
}
static lean_object* _init_l_LeanExport_Scan_writeLine___closed__2(void){
_start:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1948_ = lean_obj_once(&l_LeanExport_Scan_writeLine___closed__1, &l_LeanExport_Scan_writeLine___closed__1_once, _init_l_LeanExport_Scan_writeLine___closed__1);
v___x_1949_ = lean_byte_array_size(v___x_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_writeLine(lean_object* v_r_1950_, lean_object* v_b_1951_){
_start:
{
switch(lean_obj_tag(v_r_1950_))
{
case 0:
{
lean_object* v_i_1952_; lean_object* v_r_1953_; lean_object* v___x_1954_; 
v_i_1952_ = lean_ctor_get(v_r_1950_, 0);
lean_inc(v_i_1952_);
v_r_1953_ = lean_ctor_get(v_r_1950_, 1);
lean_inc_ref(v_r_1953_);
lean_dec_ref_known(v_r_1950_, 2);
v___x_1954_ = l_LeanExport_Scan_writeNameLine(v_i_1952_, v_r_1953_, v_b_1951_);
lean_dec_ref(v_r_1953_);
lean_dec(v_i_1952_);
return v___x_1954_;
}
case 1:
{
lean_object* v_i_1955_; lean_object* v_r_1956_; lean_object* v___x_1957_; 
v_i_1955_ = lean_ctor_get(v_r_1950_, 0);
lean_inc(v_i_1955_);
v_r_1956_ = lean_ctor_get(v_r_1950_, 1);
lean_inc_ref(v_r_1956_);
lean_dec_ref_known(v_r_1950_, 2);
v___x_1957_ = l_LeanExport_Scan_writeLevelLine(v_i_1955_, v_r_1956_, v_b_1951_);
lean_dec(v_i_1955_);
return v___x_1957_;
}
case 2:
{
lean_object* v_i_1958_; lean_object* v_r_1959_; lean_object* v___x_1960_; 
v_i_1958_ = lean_ctor_get(v_r_1950_, 0);
lean_inc(v_i_1958_);
v_r_1959_ = lean_ctor_get(v_r_1950_, 1);
lean_inc_ref(v_r_1959_);
lean_dec_ref_known(v_r_1950_, 2);
v___x_1960_ = l_LeanExport_Scan_writeExprLine(v_i_1958_, v_r_1959_, v_b_1951_);
lean_dec_ref(v_r_1959_);
lean_dec(v_i_1958_);
return v___x_1960_;
}
case 3:
{
lean_object* v_d_1961_; lean_object* v___x_1962_; 
v_d_1961_ = lean_ctor_get(v_r_1950_, 0);
lean_inc_ref(v_d_1961_);
lean_dec_ref_known(v_r_1950_, 1);
v___x_1962_ = l_LeanExport_Scan_writeDeclLine(v_d_1961_, v_b_1951_);
return v___x_1962_;
}
case 4:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; lean_object* v___x_1968_; 
v___x_1963_ = lean_obj_once(&l_LeanExport_Scan_writeLine___closed__1, &l_LeanExport_Scan_writeLine___closed__1_once, _init_l_LeanExport_Scan_writeLine___closed__1);
v___x_1964_ = lean_unsigned_to_nat(0u);
v___x_1965_ = lean_byte_array_size(v_b_1951_);
v___x_1966_ = lean_obj_once(&l_LeanExport_Scan_writeLine___closed__2, &l_LeanExport_Scan_writeLine___closed__2_once, _init_l_LeanExport_Scan_writeLine___closed__2);
v___x_1967_ = 0;
v___x_1968_ = lean_byte_array_copy_slice(v___x_1963_, v___x_1964_, v_b_1951_, v___x_1965_, v___x_1966_, v___x_1967_);
return v___x_1968_;
}
default: LEAN_UNREACHABLE();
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
