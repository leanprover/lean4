// Lean compiler output
// Module: LeanExport.Scan.Records
// Imports: public import Init.Data.String.Basic public import Init.Data.ToString.Basic import Init.Data.ToString.Macro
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
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_LeanExport_Scan_ErrTag_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_LeanExport_Scan_instDecidableEqErrTag(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_instDecidableEqErrTag___boxed(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expected a JSON object"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__0 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__0_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected a key"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__1 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__1_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected ':' after a key"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__2 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__2_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected ',' or '}'"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__3 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__3_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected a JSON list"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__4 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__4_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unknown key"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__5 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__5_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "duplicate key"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__6 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__6_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "missing key"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__7 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__7_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "keys of two different record kinds in one line"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__8 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__8_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "expected a decimal number"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__9 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__9_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expected a JSON string"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__10 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__10_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expected true or false"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__11 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__11_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unknown string escape"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__12 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__12_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "string is not valid UTF-8"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__13 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__13_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "string escapes a surrogate without its pair"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__14 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__14_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unknown binderInfo"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__15 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__15_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "malformed hints field"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__16 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__16_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "malformed natVal literal"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__17 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__17_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "malformed byteArrayVal literal"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__18 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__18_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "trailing bytes after the record"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__19 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__19_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "a scanner made no progress"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__20 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__20_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_describe(uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_describe___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ok_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ok_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_err_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_err_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_LeanExport_Scan_ScanErr_render___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " (byte "};
static const lean_object* l_LeanExport_Scan_ScanErr_render___closed__0 = (const lean_object*)&l_LeanExport_Scan_ScanErr_render___closed__0_value;
static const lean_string_object l_LeanExport_Scan_ScanErr_render___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_LeanExport_Scan_ScanErr_render___closed__1 = (const lean_object*)&l_LeanExport_Scan_ScanErr_render___closed__1_value;
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanErr_render(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanErr_render___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_str_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_str_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_succ_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_succ_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_max_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_max_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_imax_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_imax_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_param_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_param_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_bvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_bvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_sort_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_sort_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_app_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_app_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_lam_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_lam_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_forallE_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_forallE_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_letE_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_letE_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_proj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_proj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_natVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_natVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_strVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_strVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_byteArrayVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_byteArrayVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_mdata_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_mdata_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_abbrev_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_abbrev_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_opaque_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_opaque_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_regular_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_regular_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ax_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ax_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_defn_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_defn_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_thm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_thm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_opaq_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_opaq_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_quot_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_quot_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ind_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ind_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_name_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_name_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_level_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_level_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_expr_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_expr_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_decl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_decl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_header_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_header_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_LeanExport_Scan_ErrTag_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_LeanExport_Scan_ErrTag_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_LeanExport_Scan_ErrTag_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim___redArg(lean_object* v_expectedObject_22_){
_start:
{
lean_inc(v_expectedObject_22_);
return v_expectedObject_22_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim___redArg___boxed(lean_object* v_expectedObject_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_LeanExport_Scan_ErrTag_expectedObject_elim___redArg(v_expectedObject_23_);
lean_dec(v_expectedObject_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_expectedObject_28_){
_start:
{
lean_inc(v_expectedObject_28_);
return v_expectedObject_28_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedObject_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_expectedObject_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_LeanExport_Scan_ErrTag_expectedObject_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_expectedObject_32_);
lean_dec(v_expectedObject_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim___redArg(lean_object* v_expectedKey_35_){
_start:
{
lean_inc(v_expectedKey_35_);
return v_expectedKey_35_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim___redArg___boxed(lean_object* v_expectedKey_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_LeanExport_Scan_ErrTag_expectedKey_elim___redArg(v_expectedKey_36_);
lean_dec(v_expectedKey_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_expectedKey_41_){
_start:
{
lean_inc(v_expectedKey_41_);
return v_expectedKey_41_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedKey_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_expectedKey_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_LeanExport_Scan_ErrTag_expectedKey_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_expectedKey_45_);
lean_dec(v_expectedKey_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim___redArg(lean_object* v_expectedColon_48_){
_start:
{
lean_inc(v_expectedColon_48_);
return v_expectedColon_48_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim___redArg___boxed(lean_object* v_expectedColon_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_LeanExport_Scan_ErrTag_expectedColon_elim___redArg(v_expectedColon_49_);
lean_dec(v_expectedColon_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_expectedColon_54_){
_start:
{
lean_inc(v_expectedColon_54_);
return v_expectedColon_54_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedColon_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_expectedColon_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_LeanExport_Scan_ErrTag_expectedColon_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_expectedColon_58_);
lean_dec(v_expectedColon_58_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim___redArg(lean_object* v_expectedComma_61_){
_start:
{
lean_inc(v_expectedComma_61_);
return v_expectedComma_61_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim___redArg___boxed(lean_object* v_expectedComma_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_LeanExport_Scan_ErrTag_expectedComma_elim___redArg(v_expectedComma_62_);
lean_dec(v_expectedComma_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim(lean_object* v_motive_64_, uint8_t v_t_65_, lean_object* v_h_66_, lean_object* v_expectedComma_67_){
_start:
{
lean_inc(v_expectedComma_67_);
return v_expectedComma_67_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedComma_elim___boxed(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_expectedComma_71_){
_start:
{
uint8_t v_t_boxed_72_; lean_object* v_res_73_; 
v_t_boxed_72_ = lean_unbox(v_t_69_);
v_res_73_ = l_LeanExport_Scan_ErrTag_expectedComma_elim(v_motive_68_, v_t_boxed_72_, v_h_70_, v_expectedComma_71_);
lean_dec(v_expectedComma_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim___redArg(lean_object* v_expectedList_74_){
_start:
{
lean_inc(v_expectedList_74_);
return v_expectedList_74_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim___redArg___boxed(lean_object* v_expectedList_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_LeanExport_Scan_ErrTag_expectedList_elim___redArg(v_expectedList_75_);
lean_dec(v_expectedList_75_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim(lean_object* v_motive_77_, uint8_t v_t_78_, lean_object* v_h_79_, lean_object* v_expectedList_80_){
_start:
{
lean_inc(v_expectedList_80_);
return v_expectedList_80_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedList_elim___boxed(lean_object* v_motive_81_, lean_object* v_t_82_, lean_object* v_h_83_, lean_object* v_expectedList_84_){
_start:
{
uint8_t v_t_boxed_85_; lean_object* v_res_86_; 
v_t_boxed_85_ = lean_unbox(v_t_82_);
v_res_86_ = l_LeanExport_Scan_ErrTag_expectedList_elim(v_motive_81_, v_t_boxed_85_, v_h_83_, v_expectedList_84_);
lean_dec(v_expectedList_84_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim___redArg(lean_object* v_unknownKey_87_){
_start:
{
lean_inc(v_unknownKey_87_);
return v_unknownKey_87_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim___redArg___boxed(lean_object* v_unknownKey_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_LeanExport_Scan_ErrTag_unknownKey_elim___redArg(v_unknownKey_88_);
lean_dec(v_unknownKey_88_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim(lean_object* v_motive_90_, uint8_t v_t_91_, lean_object* v_h_92_, lean_object* v_unknownKey_93_){
_start:
{
lean_inc(v_unknownKey_93_);
return v_unknownKey_93_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_unknownKey_elim___boxed(lean_object* v_motive_94_, lean_object* v_t_95_, lean_object* v_h_96_, lean_object* v_unknownKey_97_){
_start:
{
uint8_t v_t_boxed_98_; lean_object* v_res_99_; 
v_t_boxed_98_ = lean_unbox(v_t_95_);
v_res_99_ = l_LeanExport_Scan_ErrTag_unknownKey_elim(v_motive_94_, v_t_boxed_98_, v_h_96_, v_unknownKey_97_);
lean_dec(v_unknownKey_97_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim___redArg(lean_object* v_duplicateKey_100_){
_start:
{
lean_inc(v_duplicateKey_100_);
return v_duplicateKey_100_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim___redArg___boxed(lean_object* v_duplicateKey_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_LeanExport_Scan_ErrTag_duplicateKey_elim___redArg(v_duplicateKey_101_);
lean_dec(v_duplicateKey_101_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim(lean_object* v_motive_103_, uint8_t v_t_104_, lean_object* v_h_105_, lean_object* v_duplicateKey_106_){
_start:
{
lean_inc(v_duplicateKey_106_);
return v_duplicateKey_106_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_duplicateKey_elim___boxed(lean_object* v_motive_107_, lean_object* v_t_108_, lean_object* v_h_109_, lean_object* v_duplicateKey_110_){
_start:
{
uint8_t v_t_boxed_111_; lean_object* v_res_112_; 
v_t_boxed_111_ = lean_unbox(v_t_108_);
v_res_112_ = l_LeanExport_Scan_ErrTag_duplicateKey_elim(v_motive_107_, v_t_boxed_111_, v_h_109_, v_duplicateKey_110_);
lean_dec(v_duplicateKey_110_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim___redArg(lean_object* v_missingKey_113_){
_start:
{
lean_inc(v_missingKey_113_);
return v_missingKey_113_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim___redArg___boxed(lean_object* v_missingKey_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_LeanExport_Scan_ErrTag_missingKey_elim___redArg(v_missingKey_114_);
lean_dec(v_missingKey_114_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim(lean_object* v_motive_116_, uint8_t v_t_117_, lean_object* v_h_118_, lean_object* v_missingKey_119_){
_start:
{
lean_inc(v_missingKey_119_);
return v_missingKey_119_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_missingKey_elim___boxed(lean_object* v_motive_120_, lean_object* v_t_121_, lean_object* v_h_122_, lean_object* v_missingKey_123_){
_start:
{
uint8_t v_t_boxed_124_; lean_object* v_res_125_; 
v_t_boxed_124_ = lean_unbox(v_t_121_);
v_res_125_ = l_LeanExport_Scan_ErrTag_missingKey_elim(v_motive_120_, v_t_boxed_124_, v_h_122_, v_missingKey_123_);
lean_dec(v_missingKey_123_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim___redArg(lean_object* v_mixedKeys_126_){
_start:
{
lean_inc(v_mixedKeys_126_);
return v_mixedKeys_126_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim___redArg___boxed(lean_object* v_mixedKeys_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_LeanExport_Scan_ErrTag_mixedKeys_elim___redArg(v_mixedKeys_127_);
lean_dec(v_mixedKeys_127_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim(lean_object* v_motive_129_, uint8_t v_t_130_, lean_object* v_h_131_, lean_object* v_mixedKeys_132_){
_start:
{
lean_inc(v_mixedKeys_132_);
return v_mixedKeys_132_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_mixedKeys_elim___boxed(lean_object* v_motive_133_, lean_object* v_t_134_, lean_object* v_h_135_, lean_object* v_mixedKeys_136_){
_start:
{
uint8_t v_t_boxed_137_; lean_object* v_res_138_; 
v_t_boxed_137_ = lean_unbox(v_t_134_);
v_res_138_ = l_LeanExport_Scan_ErrTag_mixedKeys_elim(v_motive_133_, v_t_boxed_137_, v_h_135_, v_mixedKeys_136_);
lean_dec(v_mixedKeys_136_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim___redArg(lean_object* v_expectedNat_139_){
_start:
{
lean_inc(v_expectedNat_139_);
return v_expectedNat_139_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim___redArg___boxed(lean_object* v_expectedNat_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_LeanExport_Scan_ErrTag_expectedNat_elim___redArg(v_expectedNat_140_);
lean_dec(v_expectedNat_140_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim(lean_object* v_motive_142_, uint8_t v_t_143_, lean_object* v_h_144_, lean_object* v_expectedNat_145_){
_start:
{
lean_inc(v_expectedNat_145_);
return v_expectedNat_145_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedNat_elim___boxed(lean_object* v_motive_146_, lean_object* v_t_147_, lean_object* v_h_148_, lean_object* v_expectedNat_149_){
_start:
{
uint8_t v_t_boxed_150_; lean_object* v_res_151_; 
v_t_boxed_150_ = lean_unbox(v_t_147_);
v_res_151_ = l_LeanExport_Scan_ErrTag_expectedNat_elim(v_motive_146_, v_t_boxed_150_, v_h_148_, v_expectedNat_149_);
lean_dec(v_expectedNat_149_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim___redArg(lean_object* v_expectedString_152_){
_start:
{
lean_inc(v_expectedString_152_);
return v_expectedString_152_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim___redArg___boxed(lean_object* v_expectedString_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_LeanExport_Scan_ErrTag_expectedString_elim___redArg(v_expectedString_153_);
lean_dec(v_expectedString_153_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim(lean_object* v_motive_155_, uint8_t v_t_156_, lean_object* v_h_157_, lean_object* v_expectedString_158_){
_start:
{
lean_inc(v_expectedString_158_);
return v_expectedString_158_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedString_elim___boxed(lean_object* v_motive_159_, lean_object* v_t_160_, lean_object* v_h_161_, lean_object* v_expectedString_162_){
_start:
{
uint8_t v_t_boxed_163_; lean_object* v_res_164_; 
v_t_boxed_163_ = lean_unbox(v_t_160_);
v_res_164_ = l_LeanExport_Scan_ErrTag_expectedString_elim(v_motive_159_, v_t_boxed_163_, v_h_161_, v_expectedString_162_);
lean_dec(v_expectedString_162_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim___redArg(lean_object* v_expectedBool_165_){
_start:
{
lean_inc(v_expectedBool_165_);
return v_expectedBool_165_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim___redArg___boxed(lean_object* v_expectedBool_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l_LeanExport_Scan_ErrTag_expectedBool_elim___redArg(v_expectedBool_166_);
lean_dec(v_expectedBool_166_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim(lean_object* v_motive_168_, uint8_t v_t_169_, lean_object* v_h_170_, lean_object* v_expectedBool_171_){
_start:
{
lean_inc(v_expectedBool_171_);
return v_expectedBool_171_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_expectedBool_elim___boxed(lean_object* v_motive_172_, lean_object* v_t_173_, lean_object* v_h_174_, lean_object* v_expectedBool_175_){
_start:
{
uint8_t v_t_boxed_176_; lean_object* v_res_177_; 
v_t_boxed_176_ = lean_unbox(v_t_173_);
v_res_177_ = l_LeanExport_Scan_ErrTag_expectedBool_elim(v_motive_172_, v_t_boxed_176_, v_h_174_, v_expectedBool_175_);
lean_dec(v_expectedBool_175_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim___redArg(lean_object* v_badEscape_178_){
_start:
{
lean_inc(v_badEscape_178_);
return v_badEscape_178_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim___redArg___boxed(lean_object* v_badEscape_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_LeanExport_Scan_ErrTag_badEscape_elim___redArg(v_badEscape_179_);
lean_dec(v_badEscape_179_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim(lean_object* v_motive_181_, uint8_t v_t_182_, lean_object* v_h_183_, lean_object* v_badEscape_184_){
_start:
{
lean_inc(v_badEscape_184_);
return v_badEscape_184_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badEscape_elim___boxed(lean_object* v_motive_185_, lean_object* v_t_186_, lean_object* v_h_187_, lean_object* v_badEscape_188_){
_start:
{
uint8_t v_t_boxed_189_; lean_object* v_res_190_; 
v_t_boxed_189_ = lean_unbox(v_t_186_);
v_res_190_ = l_LeanExport_Scan_ErrTag_badEscape_elim(v_motive_185_, v_t_boxed_189_, v_h_187_, v_badEscape_188_);
lean_dec(v_badEscape_188_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim___redArg(lean_object* v_badUtf8_191_){
_start:
{
lean_inc(v_badUtf8_191_);
return v_badUtf8_191_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim___redArg___boxed(lean_object* v_badUtf8_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_LeanExport_Scan_ErrTag_badUtf8_elim___redArg(v_badUtf8_192_);
lean_dec(v_badUtf8_192_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim(lean_object* v_motive_194_, uint8_t v_t_195_, lean_object* v_h_196_, lean_object* v_badUtf8_197_){
_start:
{
lean_inc(v_badUtf8_197_);
return v_badUtf8_197_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badUtf8_elim___boxed(lean_object* v_motive_198_, lean_object* v_t_199_, lean_object* v_h_200_, lean_object* v_badUtf8_201_){
_start:
{
uint8_t v_t_boxed_202_; lean_object* v_res_203_; 
v_t_boxed_202_ = lean_unbox(v_t_199_);
v_res_203_ = l_LeanExport_Scan_ErrTag_badUtf8_elim(v_motive_198_, v_t_boxed_202_, v_h_200_, v_badUtf8_201_);
lean_dec(v_badUtf8_201_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim___redArg(lean_object* v_badSurrogate_204_){
_start:
{
lean_inc(v_badSurrogate_204_);
return v_badSurrogate_204_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim___redArg___boxed(lean_object* v_badSurrogate_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l_LeanExport_Scan_ErrTag_badSurrogate_elim___redArg(v_badSurrogate_205_);
lean_dec(v_badSurrogate_205_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim(lean_object* v_motive_207_, uint8_t v_t_208_, lean_object* v_h_209_, lean_object* v_badSurrogate_210_){
_start:
{
lean_inc(v_badSurrogate_210_);
return v_badSurrogate_210_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badSurrogate_elim___boxed(lean_object* v_motive_211_, lean_object* v_t_212_, lean_object* v_h_213_, lean_object* v_badSurrogate_214_){
_start:
{
uint8_t v_t_boxed_215_; lean_object* v_res_216_; 
v_t_boxed_215_ = lean_unbox(v_t_212_);
v_res_216_ = l_LeanExport_Scan_ErrTag_badSurrogate_elim(v_motive_211_, v_t_boxed_215_, v_h_213_, v_badSurrogate_214_);
lean_dec(v_badSurrogate_214_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim___redArg(lean_object* v_badBinderInfo_217_){
_start:
{
lean_inc(v_badBinderInfo_217_);
return v_badBinderInfo_217_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim___redArg___boxed(lean_object* v_badBinderInfo_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_LeanExport_Scan_ErrTag_badBinderInfo_elim___redArg(v_badBinderInfo_218_);
lean_dec(v_badBinderInfo_218_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim(lean_object* v_motive_220_, uint8_t v_t_221_, lean_object* v_h_222_, lean_object* v_badBinderInfo_223_){
_start:
{
lean_inc(v_badBinderInfo_223_);
return v_badBinderInfo_223_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badBinderInfo_elim___boxed(lean_object* v_motive_224_, lean_object* v_t_225_, lean_object* v_h_226_, lean_object* v_badBinderInfo_227_){
_start:
{
uint8_t v_t_boxed_228_; lean_object* v_res_229_; 
v_t_boxed_228_ = lean_unbox(v_t_225_);
v_res_229_ = l_LeanExport_Scan_ErrTag_badBinderInfo_elim(v_motive_224_, v_t_boxed_228_, v_h_226_, v_badBinderInfo_227_);
lean_dec(v_badBinderInfo_227_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim___redArg(lean_object* v_badHints_230_){
_start:
{
lean_inc(v_badHints_230_);
return v_badHints_230_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim___redArg___boxed(lean_object* v_badHints_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_LeanExport_Scan_ErrTag_badHints_elim___redArg(v_badHints_231_);
lean_dec(v_badHints_231_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim(lean_object* v_motive_233_, uint8_t v_t_234_, lean_object* v_h_235_, lean_object* v_badHints_236_){
_start:
{
lean_inc(v_badHints_236_);
return v_badHints_236_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badHints_elim___boxed(lean_object* v_motive_237_, lean_object* v_t_238_, lean_object* v_h_239_, lean_object* v_badHints_240_){
_start:
{
uint8_t v_t_boxed_241_; lean_object* v_res_242_; 
v_t_boxed_241_ = lean_unbox(v_t_238_);
v_res_242_ = l_LeanExport_Scan_ErrTag_badHints_elim(v_motive_237_, v_t_boxed_241_, v_h_239_, v_badHints_240_);
lean_dec(v_badHints_240_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim___redArg(lean_object* v_badNatVal_243_){
_start:
{
lean_inc(v_badNatVal_243_);
return v_badNatVal_243_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim___redArg___boxed(lean_object* v_badNatVal_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_LeanExport_Scan_ErrTag_badNatVal_elim___redArg(v_badNatVal_244_);
lean_dec(v_badNatVal_244_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim(lean_object* v_motive_246_, uint8_t v_t_247_, lean_object* v_h_248_, lean_object* v_badNatVal_249_){
_start:
{
lean_inc(v_badNatVal_249_);
return v_badNatVal_249_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badNatVal_elim___boxed(lean_object* v_motive_250_, lean_object* v_t_251_, lean_object* v_h_252_, lean_object* v_badNatVal_253_){
_start:
{
uint8_t v_t_boxed_254_; lean_object* v_res_255_; 
v_t_boxed_254_ = lean_unbox(v_t_251_);
v_res_255_ = l_LeanExport_Scan_ErrTag_badNatVal_elim(v_motive_250_, v_t_boxed_254_, v_h_252_, v_badNatVal_253_);
lean_dec(v_badNatVal_253_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___redArg(lean_object* v_badByteArrayVal_256_){
_start:
{
lean_inc(v_badByteArrayVal_256_);
return v_badByteArrayVal_256_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___redArg___boxed(lean_object* v_badByteArrayVal_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___redArg(v_badByteArrayVal_257_);
lean_dec(v_badByteArrayVal_257_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim(lean_object* v_motive_259_, uint8_t v_t_260_, lean_object* v_h_261_, lean_object* v_badByteArrayVal_262_){
_start:
{
lean_inc(v_badByteArrayVal_262_);
return v_badByteArrayVal_262_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_badByteArrayVal_elim___boxed(lean_object* v_motive_263_, lean_object* v_t_264_, lean_object* v_h_265_, lean_object* v_badByteArrayVal_266_){
_start:
{
uint8_t v_t_boxed_267_; lean_object* v_res_268_; 
v_t_boxed_267_ = lean_unbox(v_t_264_);
v_res_268_ = l_LeanExport_Scan_ErrTag_badByteArrayVal_elim(v_motive_263_, v_t_boxed_267_, v_h_265_, v_badByteArrayVal_266_);
lean_dec(v_badByteArrayVal_266_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___redArg(lean_object* v_trailing_269_){
_start:
{
lean_inc(v_trailing_269_);
return v_trailing_269_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___redArg___boxed(lean_object* v_trailing_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_LeanExport_Scan_ErrTag_trailing_elim___redArg(v_trailing_270_);
lean_dec(v_trailing_270_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim(lean_object* v_motive_272_, uint8_t v_t_273_, lean_object* v_h_274_, lean_object* v_trailing_275_){
_start:
{
lean_inc(v_trailing_275_);
return v_trailing_275_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___boxed(lean_object* v_motive_276_, lean_object* v_t_277_, lean_object* v_h_278_, lean_object* v_trailing_279_){
_start:
{
uint8_t v_t_boxed_280_; lean_object* v_res_281_; 
v_t_boxed_280_ = lean_unbox(v_t_277_);
v_res_281_ = l_LeanExport_Scan_ErrTag_trailing_elim(v_motive_276_, v_t_boxed_280_, v_h_278_, v_trailing_279_);
lean_dec(v_trailing_279_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___redArg(lean_object* v_noProgress_282_){
_start:
{
lean_inc(v_noProgress_282_);
return v_noProgress_282_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___redArg___boxed(lean_object* v_noProgress_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_LeanExport_Scan_ErrTag_noProgress_elim___redArg(v_noProgress_283_);
lean_dec(v_noProgress_283_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim(lean_object* v_motive_285_, uint8_t v_t_286_, lean_object* v_h_287_, lean_object* v_noProgress_288_){
_start:
{
lean_inc(v_noProgress_288_);
return v_noProgress_288_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___boxed(lean_object* v_motive_289_, lean_object* v_t_290_, lean_object* v_h_291_, lean_object* v_noProgress_292_){
_start:
{
uint8_t v_t_boxed_293_; lean_object* v_res_294_; 
v_t_boxed_293_ = lean_unbox(v_t_290_);
v_res_294_ = l_LeanExport_Scan_ErrTag_noProgress_elim(v_motive_289_, v_t_boxed_293_, v_h_291_, v_noProgress_292_);
lean_dec(v_noProgress_292_);
return v_res_294_;
}
}
LEAN_EXPORT uint8_t l_LeanExport_Scan_ErrTag_ofNat(lean_object* v_n_295_){
_start:
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = lean_unsigned_to_nat(9u);
v___x_297_ = lean_nat_dec_le(v_n_295_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_298_ = lean_unsigned_to_nat(14u);
v___x_299_ = lean_nat_dec_le(v_n_295_, v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = lean_unsigned_to_nat(17u);
v___x_301_ = lean_nat_dec_le(v_n_295_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = lean_unsigned_to_nat(18u);
v___x_303_ = lean_nat_dec_le(v_n_295_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_304_ = lean_unsigned_to_nat(19u);
v___x_305_ = lean_nat_dec_le(v_n_295_, v___x_304_);
if (v___x_305_ == 0)
{
uint8_t v___x_306_; 
v___x_306_ = 20;
return v___x_306_;
}
else
{
uint8_t v___x_307_; 
v___x_307_ = 19;
return v___x_307_;
}
}
else
{
uint8_t v___x_308_; 
v___x_308_ = 18;
return v___x_308_;
}
}
else
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = lean_unsigned_to_nat(15u);
v___x_310_ = lean_nat_dec_le(v_n_295_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = lean_unsigned_to_nat(16u);
v___x_312_ = lean_nat_dec_le(v_n_295_, v___x_311_);
if (v___x_312_ == 0)
{
uint8_t v___x_313_; 
v___x_313_ = 17;
return v___x_313_;
}
else
{
uint8_t v___x_314_; 
v___x_314_ = 16;
return v___x_314_;
}
}
else
{
uint8_t v___x_315_; 
v___x_315_ = 15;
return v___x_315_;
}
}
}
else
{
lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_316_ = lean_unsigned_to_nat(11u);
v___x_317_ = lean_nat_dec_le(v_n_295_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_318_ = lean_unsigned_to_nat(12u);
v___x_319_ = lean_nat_dec_le(v_n_295_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(13u);
v___x_321_ = lean_nat_dec_le(v_n_295_, v___x_320_);
if (v___x_321_ == 0)
{
uint8_t v___x_322_; 
v___x_322_ = 14;
return v___x_322_;
}
else
{
uint8_t v___x_323_; 
v___x_323_ = 13;
return v___x_323_;
}
}
else
{
uint8_t v___x_324_; 
v___x_324_ = 12;
return v___x_324_;
}
}
else
{
lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = lean_unsigned_to_nat(10u);
v___x_326_ = lean_nat_dec_le(v_n_295_, v___x_325_);
if (v___x_326_ == 0)
{
uint8_t v___x_327_; 
v___x_327_ = 11;
return v___x_327_;
}
else
{
uint8_t v___x_328_; 
v___x_328_ = 10;
return v___x_328_;
}
}
}
}
else
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = lean_unsigned_to_nat(4u);
v___x_330_ = lean_nat_dec_le(v_n_295_, v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; uint8_t v___x_332_; 
v___x_331_ = lean_unsigned_to_nat(6u);
v___x_332_ = lean_nat_dec_le(v_n_295_, v___x_331_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_333_ = lean_unsigned_to_nat(7u);
v___x_334_ = lean_nat_dec_le(v_n_295_, v___x_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = lean_unsigned_to_nat(8u);
v___x_336_ = lean_nat_dec_le(v_n_295_, v___x_335_);
if (v___x_336_ == 0)
{
uint8_t v___x_337_; 
v___x_337_ = 9;
return v___x_337_;
}
else
{
uint8_t v___x_338_; 
v___x_338_ = 8;
return v___x_338_;
}
}
else
{
uint8_t v___x_339_; 
v___x_339_ = 7;
return v___x_339_;
}
}
else
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = lean_unsigned_to_nat(5u);
v___x_341_ = lean_nat_dec_le(v_n_295_, v___x_340_);
if (v___x_341_ == 0)
{
uint8_t v___x_342_; 
v___x_342_ = 6;
return v___x_342_;
}
else
{
uint8_t v___x_343_; 
v___x_343_ = 5;
return v___x_343_;
}
}
}
else
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_unsigned_to_nat(1u);
v___x_345_ = lean_nat_dec_le(v_n_295_, v___x_344_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_346_ = lean_unsigned_to_nat(2u);
v___x_347_ = lean_nat_dec_le(v_n_295_, v___x_346_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_348_ = lean_unsigned_to_nat(3u);
v___x_349_ = lean_nat_dec_le(v_n_295_, v___x_348_);
if (v___x_349_ == 0)
{
uint8_t v___x_350_; 
v___x_350_ = 4;
return v___x_350_;
}
else
{
uint8_t v___x_351_; 
v___x_351_ = 3;
return v___x_351_;
}
}
else
{
uint8_t v___x_352_; 
v___x_352_ = 2;
return v___x_352_;
}
}
else
{
lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_353_ = lean_unsigned_to_nat(0u);
v___x_354_ = lean_nat_dec_le(v_n_295_, v___x_353_);
if (v___x_354_ == 0)
{
uint8_t v___x_355_; 
v___x_355_ = 1;
return v___x_355_;
}
else
{
uint8_t v___x_356_; 
v___x_356_ = 0;
return v___x_356_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ofNat___boxed(lean_object* v_n_357_){
_start:
{
uint8_t v_res_358_; lean_object* v_r_359_; 
v_res_358_ = l_LeanExport_Scan_ErrTag_ofNat(v_n_357_);
lean_dec(v_n_357_);
v_r_359_ = lean_box(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT uint8_t l_LeanExport_Scan_instDecidableEqErrTag(uint8_t v_x_360_, uint8_t v_y_361_){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_362_ = lean_box(v_x_360_);
v___x_363_ = lean_obj_tag_nat(v___x_362_);
lean_dec(v___x_362_);
v___x_364_ = lean_box(v_y_361_);
v___x_365_ = lean_obj_tag_nat(v___x_364_);
lean_dec(v___x_364_);
v___x_366_ = lean_nat_dec_eq(v___x_363_, v___x_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_instDecidableEqErrTag___boxed(lean_object* v_x_367_, lean_object* v_y_368_){
_start:
{
uint8_t v_x_23__boxed_369_; uint8_t v_y_24__boxed_370_; uint8_t v_res_371_; lean_object* v_r_372_; 
v_x_23__boxed_369_ = lean_unbox(v_x_367_);
v_y_24__boxed_370_ = lean_unbox(v_y_368_);
v_res_371_ = l_LeanExport_Scan_instDecidableEqErrTag(v_x_23__boxed_369_, v_y_24__boxed_370_);
v_r_372_ = lean_box(v_res_371_);
return v_r_372_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_describe(uint8_t v_x_394_){
_start:
{
switch(v_x_394_)
{
case 0:
{
lean_object* v___x_395_; 
v___x_395_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__0));
return v___x_395_;
}
case 1:
{
lean_object* v___x_396_; 
v___x_396_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__1));
return v___x_396_;
}
case 2:
{
lean_object* v___x_397_; 
v___x_397_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__2));
return v___x_397_;
}
case 3:
{
lean_object* v___x_398_; 
v___x_398_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__3));
return v___x_398_;
}
case 4:
{
lean_object* v___x_399_; 
v___x_399_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__4));
return v___x_399_;
}
case 5:
{
lean_object* v___x_400_; 
v___x_400_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__5));
return v___x_400_;
}
case 6:
{
lean_object* v___x_401_; 
v___x_401_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__6));
return v___x_401_;
}
case 7:
{
lean_object* v___x_402_; 
v___x_402_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__7));
return v___x_402_;
}
case 8:
{
lean_object* v___x_403_; 
v___x_403_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__8));
return v___x_403_;
}
case 9:
{
lean_object* v___x_404_; 
v___x_404_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__9));
return v___x_404_;
}
case 10:
{
lean_object* v___x_405_; 
v___x_405_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__10));
return v___x_405_;
}
case 11:
{
lean_object* v___x_406_; 
v___x_406_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__11));
return v___x_406_;
}
case 12:
{
lean_object* v___x_407_; 
v___x_407_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__12));
return v___x_407_;
}
case 13:
{
lean_object* v___x_408_; 
v___x_408_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__13));
return v___x_408_;
}
case 14:
{
lean_object* v___x_409_; 
v___x_409_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__14));
return v___x_409_;
}
case 15:
{
lean_object* v___x_410_; 
v___x_410_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__15));
return v___x_410_;
}
case 16:
{
lean_object* v___x_411_; 
v___x_411_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__16));
return v___x_411_;
}
case 17:
{
lean_object* v___x_412_; 
v___x_412_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__17));
return v___x_412_;
}
case 18:
{
lean_object* v___x_413_; 
v___x_413_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__18));
return v___x_413_;
}
case 19:
{
lean_object* v___x_414_; 
v___x_414_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__19));
return v___x_414_;
}
case 20:
{
lean_object* v___x_415_; 
v___x_415_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__20));
return v___x_415_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_describe___boxed(lean_object* v_x_416_){
_start:
{
uint8_t v_x_193__boxed_417_; lean_object* v_res_418_; 
v_x_193__boxed_417_ = lean_unbox(v_x_416_);
v_res_418_ = l_LeanExport_Scan_ErrTag_describe(v_x_193__boxed_417_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg(lean_object* v_x_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = lean_obj_tag_nat(v_x_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg___boxed(lean_object* v_x_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg(v_x_421_);
lean_dec_ref(v_x_421_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl(lean_object* v_00_u03b1_423_, lean_object* v_x_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = lean_obj_tag_nat(v_x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___boxed(lean_object* v_00_u03b1_426_, lean_object* v_x_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_LeanExport_Scan_ScanRes_ctorIdx___impl(v_00_u03b1_426_, v_x_427_);
lean_dec_ref(v_x_427_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim___redArg(lean_object* v_t_429_, lean_object* v_k_430_){
_start:
{
if (lean_ptr_tag(v_t_429_) == 0)
{
lean_object* v_val_431_; size_t v_pos_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v_val_431_ = lean_ctor_get(v_t_429_, 0);
lean_inc(v_val_431_);
v_pos_432_ = lean_ctor_get_usize(v_t_429_, 1);
lean_dec_ref_known(v_t_429_, 1);
v___x_433_ = lean_box_usize(v_pos_432_);
v___x_434_ = lean_apply_2(v_k_430_, v_val_431_, v___x_433_);
return v___x_434_;
}
else
{
lean_object* v_e_435_; lean_object* v___x_436_; 
v_e_435_ = lean_ctor_get(v_t_429_, 0);
lean_inc_ref(v_e_435_);
lean_dec_ref_known(v_t_429_, 1);
v___x_436_ = lean_apply_1(v_k_430_, v_e_435_);
return v___x_436_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim(lean_object* v_00_u03b1_437_, lean_object* v_motive_438_, lean_object* v_ctorIdx_439_, lean_object* v_t_440_, lean_object* v_h_441_, lean_object* v_k_442_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_440_, v_k_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim___boxed(lean_object* v_00_u03b1_444_, lean_object* v_motive_445_, lean_object* v_ctorIdx_446_, lean_object* v_t_447_, lean_object* v_h_448_, lean_object* v_k_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_LeanExport_Scan_ScanRes_ctorElim(v_00_u03b1_444_, v_motive_445_, v_ctorIdx_446_, v_t_447_, v_h_448_, v_k_449_);
lean_dec(v_ctorIdx_446_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ok_elim___redArg(lean_object* v_t_451_, lean_object* v_ok_452_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_451_, v_ok_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ok_elim(lean_object* v_00_u03b1_454_, lean_object* v_motive_455_, lean_object* v_t_456_, lean_object* v_h_457_, lean_object* v_ok_458_){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_456_, v_ok_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_err_elim___redArg(lean_object* v_t_460_, lean_object* v_err_461_){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_460_, v_err_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_err_elim(lean_object* v_00_u03b1_463_, lean_object* v_motive_464_, lean_object* v_t_465_, lean_object* v_h_466_, lean_object* v_err_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_465_, v_err_467_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanErr_render(lean_object* v_e_471_){
_start:
{
lean_object* v_offset_472_; uint8_t v_what_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v_offset_472_ = lean_ctor_get(v_e_471_, 0);
v_what_473_ = lean_ctor_get_uint8(v_e_471_, sizeof(void*)*1);
v___x_474_ = l_LeanExport_Scan_ErrTag_describe(v_what_473_);
v___x_475_ = ((lean_object*)(l_LeanExport_Scan_ScanErr_render___closed__0));
v___x_476_ = lean_string_append(v___x_474_, v___x_475_);
v___x_477_ = l_Nat_reprFast(v_offset_472_);
v___x_478_ = lean_string_append(v___x_476_, v___x_477_);
lean_dec_ref(v___x_477_);
v___x_479_ = ((lean_object*)(l_LeanExport_Scan_ScanErr_render___closed__1));
v___x_480_ = lean_string_append(v___x_478_, v___x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanErr_render___boxed(lean_object* v_e_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_LeanExport_Scan_ScanErr_render(v_e_481_);
lean_dec_ref(v_e_481_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorIdx___impl(lean_object* v_x_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = lean_obj_tag_nat(v_x_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorIdx___impl___boxed(lean_object* v_x_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_LeanExport_Scan_NameRec_ctorIdx___impl(v_x_485_);
lean_dec_ref(v_x_485_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim___redArg(lean_object* v_t_487_, lean_object* v_k_488_){
_start:
{
if (lean_ptr_tag(v_t_487_) == 0)
{
lean_object* v_pre_489_; lean_object* v_s_490_; lean_object* v___x_491_; 
v_pre_489_ = lean_ctor_get(v_t_487_, 0);
lean_inc(v_pre_489_);
v_s_490_ = lean_ctor_get(v_t_487_, 1);
lean_inc_ref(v_s_490_);
lean_dec_ref_known(v_t_487_, 2);
v___x_491_ = lean_apply_2(v_k_488_, v_pre_489_, v_s_490_);
return v___x_491_;
}
else
{
lean_object* v_pre_492_; lean_object* v_n_493_; lean_object* v___x_494_; 
v_pre_492_ = lean_ctor_get(v_t_487_, 0);
lean_inc(v_pre_492_);
v_n_493_ = lean_ctor_get(v_t_487_, 1);
lean_inc(v_n_493_);
lean_dec_ref_known(v_t_487_, 2);
v___x_494_ = lean_apply_2(v_k_488_, v_pre_492_, v_n_493_);
return v___x_494_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim(lean_object* v_motive_495_, lean_object* v_ctorIdx_496_, lean_object* v_t_497_, lean_object* v_h_498_, lean_object* v_k_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_497_, v_k_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim___boxed(lean_object* v_motive_501_, lean_object* v_ctorIdx_502_, lean_object* v_t_503_, lean_object* v_h_504_, lean_object* v_k_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l_LeanExport_Scan_NameRec_ctorElim(v_motive_501_, v_ctorIdx_502_, v_t_503_, v_h_504_, v_k_505_);
lean_dec(v_ctorIdx_502_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_str_elim___redArg(lean_object* v_t_507_, lean_object* v_str_508_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_507_, v_str_508_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_str_elim(lean_object* v_motive_510_, lean_object* v_t_511_, lean_object* v_h_512_, lean_object* v_str_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_511_, v_str_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_num_elim___redArg(lean_object* v_t_515_, lean_object* v_num_516_){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_515_, v_num_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_num_elim(lean_object* v_motive_518_, lean_object* v_t_519_, lean_object* v_h_520_, lean_object* v_num_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_519_, v_num_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorIdx___impl(lean_object* v_x_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = lean_obj_tag_nat(v_x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorIdx___impl___boxed(lean_object* v_x_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l_LeanExport_Scan_LevelRec_ctorIdx___impl(v_x_525_);
lean_dec_ref(v_x_525_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim___redArg(lean_object* v_t_527_, lean_object* v_k_528_){
_start:
{
switch(lean_ptr_tag(v_t_527_))
{
case 1:
{
lean_object* v_u_529_; lean_object* v_v_530_; lean_object* v___x_531_; 
v_u_529_ = lean_ctor_get(v_t_527_, 0);
lean_inc(v_u_529_);
v_v_530_ = lean_ctor_get(v_t_527_, 1);
lean_inc(v_v_530_);
lean_dec_ref_known(v_t_527_, 2);
v___x_531_ = lean_apply_2(v_k_528_, v_u_529_, v_v_530_);
return v___x_531_;
}
case 2:
{
lean_object* v_u_532_; lean_object* v_v_533_; lean_object* v___x_534_; 
v_u_532_ = lean_ctor_get(v_t_527_, 0);
lean_inc(v_u_532_);
v_v_533_ = lean_ctor_get(v_t_527_, 1);
lean_inc(v_v_533_);
lean_dec_ref_known(v_t_527_, 2);
v___x_534_ = lean_apply_2(v_k_528_, v_u_532_, v_v_533_);
return v___x_534_;
}
default: 
{
lean_object* v_u_535_; lean_object* v___x_536_; 
v_u_535_ = lean_ctor_get(v_t_527_, 0);
lean_inc(v_u_535_);
lean_dec_ref(v_t_527_);
v___x_536_ = lean_apply_1(v_k_528_, v_u_535_);
return v___x_536_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim(lean_object* v_motive_537_, lean_object* v_ctorIdx_538_, lean_object* v_t_539_, lean_object* v_h_540_, lean_object* v_k_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_539_, v_k_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim___boxed(lean_object* v_motive_543_, lean_object* v_ctorIdx_544_, lean_object* v_t_545_, lean_object* v_h_546_, lean_object* v_k_547_){
_start:
{
lean_object* v_res_548_; 
v_res_548_ = l_LeanExport_Scan_LevelRec_ctorElim(v_motive_543_, v_ctorIdx_544_, v_t_545_, v_h_546_, v_k_547_);
lean_dec(v_ctorIdx_544_);
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_succ_elim___redArg(lean_object* v_t_549_, lean_object* v_succ_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_549_, v_succ_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_succ_elim(lean_object* v_motive_552_, lean_object* v_t_553_, lean_object* v_h_554_, lean_object* v_succ_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_553_, v_succ_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_max_elim___redArg(lean_object* v_t_557_, lean_object* v_max_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_557_, v_max_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_max_elim(lean_object* v_motive_560_, lean_object* v_t_561_, lean_object* v_h_562_, lean_object* v_max_563_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_561_, v_max_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_imax_elim___redArg(lean_object* v_t_565_, lean_object* v_imax_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_565_, v_imax_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_imax_elim(lean_object* v_motive_568_, lean_object* v_t_569_, lean_object* v_h_570_, lean_object* v_imax_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_569_, v_imax_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_param_elim___redArg(lean_object* v_t_573_, lean_object* v_param_574_){
_start:
{
lean_object* v___x_575_; 
v___x_575_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_573_, v_param_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_param_elim(lean_object* v_motive_576_, lean_object* v_t_577_, lean_object* v_h_578_, lean_object* v_param_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_577_, v_param_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl(uint8_t v_x_581_){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = lean_box(v_x_581_);
v___x_583_ = lean_obj_tag_nat(v___x_582_);
lean_dec(v___x_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl___boxed(lean_object* v_x_584_){
_start:
{
uint8_t v_x_4__boxed_585_; lean_object* v_res_586_; 
v_x_4__boxed_585_ = lean_unbox(v_x_584_);
v_res_586_ = l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl(v_x_4__boxed_585_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg(lean_object* v_k_587_){
_start:
{
lean_inc(v_k_587_);
return v_k_587_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg___boxed(lean_object* v_k_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg(v_k_588_);
lean_dec(v_k_588_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim(lean_object* v_motive_590_, lean_object* v_ctorIdx_591_, uint8_t v_t_592_, lean_object* v_h_593_, lean_object* v_k_594_){
_start:
{
lean_inc(v_k_594_);
return v_k_594_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___boxed(lean_object* v_motive_595_, lean_object* v_ctorIdx_596_, lean_object* v_t_597_, lean_object* v_h_598_, lean_object* v_k_599_){
_start:
{
uint8_t v_t_boxed_600_; lean_object* v_res_601_; 
v_t_boxed_600_ = lean_unbox(v_t_597_);
v_res_601_ = l_LeanExport_Scan_BinderInfoRec_ctorElim(v_motive_595_, v_ctorIdx_596_, v_t_boxed_600_, v_h_598_, v_k_599_);
lean_dec(v_k_599_);
lean_dec(v_ctorIdx_596_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___redArg(lean_object* v_default_602_){
_start:
{
lean_inc(v_default_602_);
return v_default_602_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___redArg___boxed(lean_object* v_default_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_LeanExport_Scan_BinderInfoRec_default_elim___redArg(v_default_603_);
lean_dec(v_default_603_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim(lean_object* v_motive_605_, uint8_t v_t_606_, lean_object* v_h_607_, lean_object* v_default_608_){
_start:
{
lean_inc(v_default_608_);
return v_default_608_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___boxed(lean_object* v_motive_609_, lean_object* v_t_610_, lean_object* v_h_611_, lean_object* v_default_612_){
_start:
{
uint8_t v_t_boxed_613_; lean_object* v_res_614_; 
v_t_boxed_613_ = lean_unbox(v_t_610_);
v_res_614_ = l_LeanExport_Scan_BinderInfoRec_default_elim(v_motive_609_, v_t_boxed_613_, v_h_611_, v_default_612_);
lean_dec(v_default_612_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg(lean_object* v_implicit_615_){
_start:
{
lean_inc(v_implicit_615_);
return v_implicit_615_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg___boxed(lean_object* v_implicit_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg(v_implicit_616_);
lean_dec(v_implicit_616_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim(lean_object* v_motive_618_, uint8_t v_t_619_, lean_object* v_h_620_, lean_object* v_implicit_621_){
_start:
{
lean_inc(v_implicit_621_);
return v_implicit_621_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___boxed(lean_object* v_motive_622_, lean_object* v_t_623_, lean_object* v_h_624_, lean_object* v_implicit_625_){
_start:
{
uint8_t v_t_boxed_626_; lean_object* v_res_627_; 
v_t_boxed_626_ = lean_unbox(v_t_623_);
v_res_627_ = l_LeanExport_Scan_BinderInfoRec_implicit_elim(v_motive_622_, v_t_boxed_626_, v_h_624_, v_implicit_625_);
lean_dec(v_implicit_625_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg(lean_object* v_strictImplicit_628_){
_start:
{
lean_inc(v_strictImplicit_628_);
return v_strictImplicit_628_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg___boxed(lean_object* v_strictImplicit_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg(v_strictImplicit_629_);
lean_dec(v_strictImplicit_629_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim(lean_object* v_motive_631_, uint8_t v_t_632_, lean_object* v_h_633_, lean_object* v_strictImplicit_634_){
_start:
{
lean_inc(v_strictImplicit_634_);
return v_strictImplicit_634_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___boxed(lean_object* v_motive_635_, lean_object* v_t_636_, lean_object* v_h_637_, lean_object* v_strictImplicit_638_){
_start:
{
uint8_t v_t_boxed_639_; lean_object* v_res_640_; 
v_t_boxed_639_ = lean_unbox(v_t_636_);
v_res_640_ = l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim(v_motive_635_, v_t_boxed_639_, v_h_637_, v_strictImplicit_638_);
lean_dec(v_strictImplicit_638_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg(lean_object* v_instImplicit_641_){
_start:
{
lean_inc(v_instImplicit_641_);
return v_instImplicit_641_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg___boxed(lean_object* v_instImplicit_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg(v_instImplicit_642_);
lean_dec(v_instImplicit_642_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim(lean_object* v_motive_644_, uint8_t v_t_645_, lean_object* v_h_646_, lean_object* v_instImplicit_647_){
_start:
{
lean_inc(v_instImplicit_647_);
return v_instImplicit_647_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___boxed(lean_object* v_motive_648_, lean_object* v_t_649_, lean_object* v_h_650_, lean_object* v_instImplicit_651_){
_start:
{
uint8_t v_t_boxed_652_; lean_object* v_res_653_; 
v_t_boxed_652_ = lean_unbox(v_t_649_);
v_res_653_ = l_LeanExport_Scan_BinderInfoRec_instImplicit_elim(v_motive_648_, v_t_boxed_652_, v_h_650_, v_instImplicit_651_);
lean_dec(v_instImplicit_651_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorIdx___impl(lean_object* v_x_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = lean_obj_tag_nat(v_x_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorIdx___impl___boxed(lean_object* v_x_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_LeanExport_Scan_ExprRec_ctorIdx___impl(v_x_656_);
lean_dec_ref(v_x_656_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim___redArg(lean_object* v_t_658_, lean_object* v_k_659_){
_start:
{
switch(lean_ptr_tag(v_t_658_))
{
case 2:
{
lean_object* v_name_660_; lean_object* v_us_661_; lean_object* v___x_662_; 
v_name_660_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_name_660_);
v_us_661_ = lean_ctor_get(v_t_658_, 1);
lean_inc(v_us_661_);
lean_dec_ref_known(v_t_658_, 2);
v___x_662_ = lean_apply_2(v_k_659_, v_name_660_, v_us_661_);
return v___x_662_;
}
case 3:
{
lean_object* v_fn_663_; lean_object* v_arg_664_; lean_object* v___x_665_; 
v_fn_663_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_fn_663_);
v_arg_664_ = lean_ctor_get(v_t_658_, 1);
lean_inc(v_arg_664_);
lean_dec_ref_known(v_t_658_, 2);
v___x_665_ = lean_apply_2(v_k_659_, v_fn_663_, v_arg_664_);
return v___x_665_;
}
case 4:
{
lean_object* v_name_666_; uint8_t v_binderInfo_667_; lean_object* v_type_668_; lean_object* v_body_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v_name_666_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_name_666_);
v_binderInfo_667_ = lean_ctor_get_uint8(v_t_658_, sizeof(void*)*3);
v_type_668_ = lean_ctor_get(v_t_658_, 1);
lean_inc(v_type_668_);
v_body_669_ = lean_ctor_get(v_t_658_, 2);
lean_inc(v_body_669_);
lean_dec_ref_known(v_t_658_, 3);
v___x_670_ = lean_box(v_binderInfo_667_);
v___x_671_ = lean_apply_4(v_k_659_, v_name_666_, v___x_670_, v_type_668_, v_body_669_);
return v___x_671_;
}
case 5:
{
lean_object* v_name_672_; uint8_t v_binderInfo_673_; lean_object* v_type_674_; lean_object* v_body_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v_name_672_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_name_672_);
v_binderInfo_673_ = lean_ctor_get_uint8(v_t_658_, sizeof(void*)*3);
v_type_674_ = lean_ctor_get(v_t_658_, 1);
lean_inc(v_type_674_);
v_body_675_ = lean_ctor_get(v_t_658_, 2);
lean_inc(v_body_675_);
lean_dec_ref_known(v_t_658_, 3);
v___x_676_ = lean_box(v_binderInfo_673_);
v___x_677_ = lean_apply_4(v_k_659_, v_name_672_, v___x_676_, v_type_674_, v_body_675_);
return v___x_677_;
}
case 6:
{
lean_object* v_name_678_; lean_object* v_type_679_; lean_object* v_value_680_; lean_object* v_body_681_; uint8_t v_nondep_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_name_678_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_name_678_);
v_type_679_ = lean_ctor_get(v_t_658_, 1);
lean_inc(v_type_679_);
v_value_680_ = lean_ctor_get(v_t_658_, 2);
lean_inc(v_value_680_);
v_body_681_ = lean_ctor_get(v_t_658_, 3);
lean_inc(v_body_681_);
v_nondep_682_ = lean_ctor_get_uint8(v_t_658_, sizeof(void*)*4);
lean_dec_ref_known(v_t_658_, 4);
v___x_683_ = lean_box(v_nondep_682_);
v___x_684_ = lean_apply_5(v_k_659_, v_name_678_, v_type_679_, v_value_680_, v_body_681_, v___x_683_);
return v___x_684_;
}
case 7:
{
lean_object* v_typeName_685_; lean_object* v_idx_686_; lean_object* v_struct_687_; lean_object* v___x_688_; 
v_typeName_685_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_typeName_685_);
v_idx_686_ = lean_ctor_get(v_t_658_, 1);
lean_inc(v_idx_686_);
v_struct_687_ = lean_ctor_get(v_t_658_, 2);
lean_inc(v_struct_687_);
lean_dec_ref_known(v_t_658_, 3);
v___x_688_ = lean_apply_3(v_k_659_, v_typeName_685_, v_idx_686_, v_struct_687_);
return v___x_688_;
}
case 9:
{
lean_object* v_s_689_; lean_object* v___x_690_; 
v_s_689_ = lean_ctor_get(v_t_658_, 0);
lean_inc_ref(v_s_689_);
lean_dec_ref_known(v_t_658_, 1);
v___x_690_ = lean_apply_1(v_k_659_, v_s_689_);
return v___x_690_;
}
case 10:
{
lean_object* v_b_691_; lean_object* v___x_692_; 
v_b_691_ = lean_ctor_get(v_t_658_, 0);
lean_inc_ref(v_b_691_);
lean_dec_ref_known(v_t_658_, 1);
v___x_692_ = lean_apply_1(v_k_659_, v_b_691_);
return v___x_692_;
}
default: 
{
lean_object* v_k_693_; lean_object* v___x_694_; 
v_k_693_ = lean_ctor_get(v_t_658_, 0);
lean_inc(v_k_693_);
lean_dec_ref(v_t_658_);
v___x_694_ = lean_apply_1(v_k_659_, v_k_693_);
return v___x_694_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim(lean_object* v_motive_695_, lean_object* v_ctorIdx_696_, lean_object* v_t_697_, lean_object* v_h_698_, lean_object* v_k_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_697_, v_k_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim___boxed(lean_object* v_motive_701_, lean_object* v_ctorIdx_702_, lean_object* v_t_703_, lean_object* v_h_704_, lean_object* v_k_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_LeanExport_Scan_ExprRec_ctorElim(v_motive_701_, v_ctorIdx_702_, v_t_703_, v_h_704_, v_k_705_);
lean_dec(v_ctorIdx_702_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_bvar_elim___redArg(lean_object* v_t_707_, lean_object* v_bvar_708_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_707_, v_bvar_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_bvar_elim(lean_object* v_motive_710_, lean_object* v_t_711_, lean_object* v_h_712_, lean_object* v_bvar_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_711_, v_bvar_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_sort_elim___redArg(lean_object* v_t_715_, lean_object* v_sort_716_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_715_, v_sort_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_sort_elim(lean_object* v_motive_718_, lean_object* v_t_719_, lean_object* v_h_720_, lean_object* v_sort_721_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_719_, v_sort_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_const_elim___redArg(lean_object* v_t_723_, lean_object* v_const_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_723_, v_const_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_const_elim(lean_object* v_motive_726_, lean_object* v_t_727_, lean_object* v_h_728_, lean_object* v_const_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_727_, v_const_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_app_elim___redArg(lean_object* v_t_731_, lean_object* v_app_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_731_, v_app_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_app_elim(lean_object* v_motive_734_, lean_object* v_t_735_, lean_object* v_h_736_, lean_object* v_app_737_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_735_, v_app_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_lam_elim___redArg(lean_object* v_t_739_, lean_object* v_lam_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_739_, v_lam_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_lam_elim(lean_object* v_motive_742_, lean_object* v_t_743_, lean_object* v_h_744_, lean_object* v_lam_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_743_, v_lam_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_forallE_elim___redArg(lean_object* v_t_747_, lean_object* v_forallE_748_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_747_, v_forallE_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_forallE_elim(lean_object* v_motive_750_, lean_object* v_t_751_, lean_object* v_h_752_, lean_object* v_forallE_753_){
_start:
{
lean_object* v___x_754_; 
v___x_754_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_751_, v_forallE_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_letE_elim___redArg(lean_object* v_t_755_, lean_object* v_letE_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_755_, v_letE_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_letE_elim(lean_object* v_motive_758_, lean_object* v_t_759_, lean_object* v_h_760_, lean_object* v_letE_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_759_, v_letE_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_proj_elim___redArg(lean_object* v_t_763_, lean_object* v_proj_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_763_, v_proj_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_proj_elim(lean_object* v_motive_766_, lean_object* v_t_767_, lean_object* v_h_768_, lean_object* v_proj_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_767_, v_proj_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_natVal_elim___redArg(lean_object* v_t_771_, lean_object* v_natVal_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_771_, v_natVal_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_natVal_elim(lean_object* v_motive_774_, lean_object* v_t_775_, lean_object* v_h_776_, lean_object* v_natVal_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_775_, v_natVal_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_strVal_elim___redArg(lean_object* v_t_779_, lean_object* v_strVal_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_779_, v_strVal_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_strVal_elim(lean_object* v_motive_782_, lean_object* v_t_783_, lean_object* v_h_784_, lean_object* v_strVal_785_){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_783_, v_strVal_785_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_byteArrayVal_elim___redArg(lean_object* v_t_787_, lean_object* v_byteArrayVal_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_787_, v_byteArrayVal_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_byteArrayVal_elim(lean_object* v_motive_790_, lean_object* v_t_791_, lean_object* v_h_792_, lean_object* v_byteArrayVal_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_791_, v_byteArrayVal_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_mdata_elim___redArg(lean_object* v_t_795_, lean_object* v_mdata_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_795_, v_mdata_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_mdata_elim(lean_object* v_motive_798_, lean_object* v_t_799_, lean_object* v_h_800_, lean_object* v_mdata_801_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_799_, v_mdata_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorIdx___impl(lean_object* v_x_803_){
_start:
{
lean_object* v___x_804_; 
v___x_804_ = lean_obj_tag_nat(v_x_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorIdx___impl___boxed(lean_object* v_x_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_LeanExport_Scan_HintsRec_ctorIdx___impl(v_x_805_);
lean_dec(v_x_805_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim___redArg(lean_object* v_t_807_, lean_object* v_k_808_){
_start:
{
if (lean_obj_tag(v_t_807_) == 2)
{
lean_object* v_n_809_; lean_object* v___x_810_; 
v_n_809_ = lean_ctor_get(v_t_807_, 0);
lean_inc(v_n_809_);
lean_dec_ref_known(v_t_807_, 1);
v___x_810_ = lean_apply_1(v_k_808_, v_n_809_);
return v___x_810_;
}
else
{
lean_dec(v_t_807_);
return v_k_808_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim(lean_object* v_motive_811_, lean_object* v_ctorIdx_812_, lean_object* v_t_813_, lean_object* v_h_814_, lean_object* v_k_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_813_, v_k_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim___boxed(lean_object* v_motive_817_, lean_object* v_ctorIdx_818_, lean_object* v_t_819_, lean_object* v_h_820_, lean_object* v_k_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l_LeanExport_Scan_HintsRec_ctorElim(v_motive_817_, v_ctorIdx_818_, v_t_819_, v_h_820_, v_k_821_);
lean_dec(v_ctorIdx_818_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_abbrev_elim___redArg(lean_object* v_t_823_, lean_object* v_abbrev_824_){
_start:
{
lean_object* v___x_825_; 
v___x_825_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_823_, v_abbrev_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_abbrev_elim(lean_object* v_motive_826_, lean_object* v_t_827_, lean_object* v_h_828_, lean_object* v_abbrev_829_){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_827_, v_abbrev_829_);
return v___x_830_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_opaque_elim___redArg(lean_object* v_t_831_, lean_object* v_opaque_832_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_831_, v_opaque_832_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_opaque_elim(lean_object* v_motive_834_, lean_object* v_t_835_, lean_object* v_h_836_, lean_object* v_opaque_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_835_, v_opaque_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_regular_elim___redArg(lean_object* v_t_839_, lean_object* v_regular_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_839_, v_regular_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_regular_elim(lean_object* v_motive_842_, lean_object* v_t_843_, lean_object* v_h_844_, lean_object* v_regular_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_843_, v_regular_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorIdx___impl(lean_object* v_x_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = lean_obj_tag_nat(v_x_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorIdx___impl___boxed(lean_object* v_x_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l_LeanExport_Scan_DeclRec_ctorIdx___impl(v_x_849_);
lean_dec_ref(v_x_849_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim___redArg(lean_object* v_t_851_, lean_object* v_k_852_){
_start:
{
switch(lean_ptr_tag(v_t_851_))
{
case 0:
{
lean_object* v_cv_853_; uint8_t v_isUnsafe_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v_cv_853_ = lean_ctor_get(v_t_851_, 0);
lean_inc_ref(v_cv_853_);
v_isUnsafe_854_ = lean_ctor_get_uint8(v_t_851_, sizeof(void*)*1);
lean_dec_ref_known(v_t_851_, 1);
v___x_855_ = lean_box(v_isUnsafe_854_);
v___x_856_ = lean_apply_2(v_k_852_, v_cv_853_, v___x_855_);
return v___x_856_;
}
case 1:
{
lean_object* v_cv_857_; lean_object* v_value_858_; lean_object* v_hints_859_; lean_object* v_safety_860_; lean_object* v_all_861_; lean_object* v___x_862_; 
v_cv_857_ = lean_ctor_get(v_t_851_, 0);
lean_inc_ref(v_cv_857_);
v_value_858_ = lean_ctor_get(v_t_851_, 1);
lean_inc(v_value_858_);
v_hints_859_ = lean_ctor_get(v_t_851_, 2);
lean_inc(v_hints_859_);
v_safety_860_ = lean_ctor_get(v_t_851_, 3);
lean_inc_ref(v_safety_860_);
v_all_861_ = lean_ctor_get(v_t_851_, 4);
lean_inc(v_all_861_);
lean_dec_ref_known(v_t_851_, 5);
v___x_862_ = lean_apply_5(v_k_852_, v_cv_857_, v_value_858_, v_hints_859_, v_safety_860_, v_all_861_);
return v___x_862_;
}
case 2:
{
lean_object* v_cv_863_; lean_object* v_value_864_; lean_object* v_all_865_; lean_object* v___x_866_; 
v_cv_863_ = lean_ctor_get(v_t_851_, 0);
lean_inc_ref(v_cv_863_);
v_value_864_ = lean_ctor_get(v_t_851_, 1);
lean_inc(v_value_864_);
v_all_865_ = lean_ctor_get(v_t_851_, 2);
lean_inc(v_all_865_);
lean_dec_ref_known(v_t_851_, 3);
v___x_866_ = lean_apply_3(v_k_852_, v_cv_863_, v_value_864_, v_all_865_);
return v___x_866_;
}
case 3:
{
lean_object* v_cv_867_; lean_object* v_value_868_; uint8_t v_isUnsafe_869_; lean_object* v_all_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v_cv_867_ = lean_ctor_get(v_t_851_, 0);
lean_inc_ref(v_cv_867_);
v_value_868_ = lean_ctor_get(v_t_851_, 1);
lean_inc(v_value_868_);
v_isUnsafe_869_ = lean_ctor_get_uint8(v_t_851_, sizeof(void*)*3);
v_all_870_ = lean_ctor_get(v_t_851_, 2);
lean_inc(v_all_870_);
lean_dec_ref_known(v_t_851_, 3);
v___x_871_ = lean_box(v_isUnsafe_869_);
v___x_872_ = lean_apply_4(v_k_852_, v_cv_867_, v_value_868_, v___x_871_, v_all_870_);
return v___x_872_;
}
case 4:
{
lean_object* v_cv_873_; lean_object* v_kind_874_; lean_object* v___x_875_; 
v_cv_873_ = lean_ctor_get(v_t_851_, 0);
lean_inc_ref(v_cv_873_);
v_kind_874_ = lean_ctor_get(v_t_851_, 1);
lean_inc_ref(v_kind_874_);
lean_dec_ref_known(v_t_851_, 2);
v___x_875_ = lean_apply_2(v_k_852_, v_cv_873_, v_kind_874_);
return v___x_875_;
}
case 5:
{
lean_object* v_types_876_; lean_object* v_ctors_877_; lean_object* v_recs_878_; lean_object* v___x_879_; 
v_types_876_ = lean_ctor_get(v_t_851_, 0);
lean_inc(v_types_876_);
v_ctors_877_ = lean_ctor_get(v_t_851_, 1);
lean_inc(v_ctors_877_);
v_recs_878_ = lean_ctor_get(v_t_851_, 2);
lean_inc(v_recs_878_);
lean_dec_ref_known(v_t_851_, 3);
v___x_879_ = lean_apply_3(v_k_852_, v_types_876_, v_ctors_877_, v_recs_878_);
return v___x_879_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim(lean_object* v_motive_880_, lean_object* v_ctorIdx_881_, lean_object* v_t_882_, lean_object* v_h_883_, lean_object* v_k_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_882_, v_k_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim___boxed(lean_object* v_motive_886_, lean_object* v_ctorIdx_887_, lean_object* v_t_888_, lean_object* v_h_889_, lean_object* v_k_890_){
_start:
{
lean_object* v_res_891_; 
v_res_891_ = l_LeanExport_Scan_DeclRec_ctorElim(v_motive_886_, v_ctorIdx_887_, v_t_888_, v_h_889_, v_k_890_);
lean_dec(v_ctorIdx_887_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ax_elim___redArg(lean_object* v_t_892_, lean_object* v_ax_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_892_, v_ax_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ax_elim(lean_object* v_motive_895_, lean_object* v_t_896_, lean_object* v_h_897_, lean_object* v_ax_898_){
_start:
{
lean_object* v___x_899_; 
v___x_899_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_896_, v_ax_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_defn_elim___redArg(lean_object* v_t_900_, lean_object* v_defn_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_900_, v_defn_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_defn_elim(lean_object* v_motive_903_, lean_object* v_t_904_, lean_object* v_h_905_, lean_object* v_defn_906_){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_904_, v_defn_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_thm_elim___redArg(lean_object* v_t_908_, lean_object* v_thm_909_){
_start:
{
lean_object* v___x_910_; 
v___x_910_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_908_, v_thm_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_thm_elim(lean_object* v_motive_911_, lean_object* v_t_912_, lean_object* v_h_913_, lean_object* v_thm_914_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_912_, v_thm_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_opaq_elim___redArg(lean_object* v_t_916_, lean_object* v_opaq_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_916_, v_opaq_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_opaq_elim(lean_object* v_motive_919_, lean_object* v_t_920_, lean_object* v_h_921_, lean_object* v_opaq_922_){
_start:
{
lean_object* v___x_923_; 
v___x_923_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_920_, v_opaq_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_quot_elim___redArg(lean_object* v_t_924_, lean_object* v_quot_925_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_924_, v_quot_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_quot_elim(lean_object* v_motive_927_, lean_object* v_t_928_, lean_object* v_h_929_, lean_object* v_quot_930_){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_928_, v_quot_930_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ind_elim___redArg(lean_object* v_t_932_, lean_object* v_ind_933_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_932_, v_ind_933_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ind_elim(lean_object* v_motive_935_, lean_object* v_t_936_, lean_object* v_h_937_, lean_object* v_ind_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_936_, v_ind_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorIdx___impl(lean_object* v_x_940_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = lean_obj_tag_nat(v_x_940_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorIdx___impl___boxed(lean_object* v_x_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_LeanExport_Scan_LineRec_ctorIdx___impl(v_x_942_);
lean_dec(v_x_942_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim___redArg(lean_object* v_t_944_, lean_object* v_k_945_){
_start:
{
switch(lean_obj_tag(v_t_944_))
{
case 3:
{
lean_object* v_d_946_; lean_object* v___x_947_; 
v_d_946_ = lean_ctor_get(v_t_944_, 0);
lean_inc_ref(v_d_946_);
lean_dec_ref_known(v_t_944_, 1);
v___x_947_ = lean_apply_1(v_k_945_, v_d_946_);
return v___x_947_;
}
case 4:
{
return v_k_945_;
}
default: 
{
lean_object* v_i_948_; lean_object* v_r_949_; lean_object* v___x_950_; 
v_i_948_ = lean_ctor_get(v_t_944_, 0);
lean_inc(v_i_948_);
v_r_949_ = lean_ctor_get(v_t_944_, 1);
lean_inc_ref(v_r_949_);
lean_dec(v_t_944_);
v___x_950_ = lean_apply_2(v_k_945_, v_i_948_, v_r_949_);
return v___x_950_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim(lean_object* v_motive_951_, lean_object* v_ctorIdx_952_, lean_object* v_t_953_, lean_object* v_h_954_, lean_object* v_k_955_){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_953_, v_k_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim___boxed(lean_object* v_motive_957_, lean_object* v_ctorIdx_958_, lean_object* v_t_959_, lean_object* v_h_960_, lean_object* v_k_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l_LeanExport_Scan_LineRec_ctorElim(v_motive_957_, v_ctorIdx_958_, v_t_959_, v_h_960_, v_k_961_);
lean_dec(v_ctorIdx_958_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_name_elim___redArg(lean_object* v_t_963_, lean_object* v_name_964_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_963_, v_name_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_name_elim(lean_object* v_motive_966_, lean_object* v_t_967_, lean_object* v_h_968_, lean_object* v_name_969_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_967_, v_name_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_level_elim___redArg(lean_object* v_t_971_, lean_object* v_level_972_){
_start:
{
lean_object* v___x_973_; 
v___x_973_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_971_, v_level_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_level_elim(lean_object* v_motive_974_, lean_object* v_t_975_, lean_object* v_h_976_, lean_object* v_level_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_975_, v_level_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_expr_elim___redArg(lean_object* v_t_979_, lean_object* v_expr_980_){
_start:
{
lean_object* v___x_981_; 
v___x_981_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_979_, v_expr_980_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_expr_elim(lean_object* v_motive_982_, lean_object* v_t_983_, lean_object* v_h_984_, lean_object* v_expr_985_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_983_, v_expr_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_decl_elim___redArg(lean_object* v_t_987_, lean_object* v_decl_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_987_, v_decl_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_decl_elim(lean_object* v_motive_990_, lean_object* v_t_991_, lean_object* v_h_992_, lean_object* v_decl_993_){
_start:
{
lean_object* v___x_994_; 
v___x_994_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_991_, v_decl_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_header_elim___redArg(lean_object* v_t_995_, lean_object* v_header_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_995_, v_header_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_header_elim(lean_object* v_motive_998_, lean_object* v_t_999_, lean_object* v_h_1000_, lean_object* v_header_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_999_, v_header_1001_);
return v___x_1002_;
}
}
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_LeanExport_Scan_Records(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_LeanExport_Scan_Records(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanExport_Scan_Records(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanExport_Scan_Records(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_LeanExport_Scan_Records(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_LeanExport_Scan_Records(builtin);
}
#ifdef __cplusplus
}
#endif
