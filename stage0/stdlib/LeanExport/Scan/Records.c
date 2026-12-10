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
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "trailing bytes after the record"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__18 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__18_value;
static const lean_string_object l_LeanExport_Scan_ErrTag_describe___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "a scanner made no progress"};
static const lean_object* l_LeanExport_Scan_ErrTag_describe___closed__19 = (const lean_object*)&l_LeanExport_Scan_ErrTag_describe___closed__19_value;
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
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___redArg(lean_object* v_trailing_256_){
_start:
{
lean_inc(v_trailing_256_);
return v_trailing_256_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___redArg___boxed(lean_object* v_trailing_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_LeanExport_Scan_ErrTag_trailing_elim___redArg(v_trailing_257_);
lean_dec(v_trailing_257_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim(lean_object* v_motive_259_, uint8_t v_t_260_, lean_object* v_h_261_, lean_object* v_trailing_262_){
_start:
{
lean_inc(v_trailing_262_);
return v_trailing_262_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_trailing_elim___boxed(lean_object* v_motive_263_, lean_object* v_t_264_, lean_object* v_h_265_, lean_object* v_trailing_266_){
_start:
{
uint8_t v_t_boxed_267_; lean_object* v_res_268_; 
v_t_boxed_267_ = lean_unbox(v_t_264_);
v_res_268_ = l_LeanExport_Scan_ErrTag_trailing_elim(v_motive_263_, v_t_boxed_267_, v_h_265_, v_trailing_266_);
lean_dec(v_trailing_266_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___redArg(lean_object* v_noProgress_269_){
_start:
{
lean_inc(v_noProgress_269_);
return v_noProgress_269_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___redArg___boxed(lean_object* v_noProgress_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_LeanExport_Scan_ErrTag_noProgress_elim___redArg(v_noProgress_270_);
lean_dec(v_noProgress_270_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim(lean_object* v_motive_272_, uint8_t v_t_273_, lean_object* v_h_274_, lean_object* v_noProgress_275_){
_start:
{
lean_inc(v_noProgress_275_);
return v_noProgress_275_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_noProgress_elim___boxed(lean_object* v_motive_276_, lean_object* v_t_277_, lean_object* v_h_278_, lean_object* v_noProgress_279_){
_start:
{
uint8_t v_t_boxed_280_; lean_object* v_res_281_; 
v_t_boxed_280_ = lean_unbox(v_t_277_);
v_res_281_ = l_LeanExport_Scan_ErrTag_noProgress_elim(v_motive_276_, v_t_boxed_280_, v_h_278_, v_noProgress_279_);
lean_dec(v_noProgress_279_);
return v_res_281_;
}
}
LEAN_EXPORT uint8_t l_LeanExport_Scan_ErrTag_ofNat(lean_object* v_n_282_){
_start:
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = lean_unsigned_to_nat(9u);
v___x_284_ = lean_nat_dec_le(v_n_282_, v___x_283_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = lean_unsigned_to_nat(14u);
v___x_286_ = lean_nat_dec_le(v_n_282_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_287_ = lean_unsigned_to_nat(16u);
v___x_288_ = lean_nat_dec_le(v_n_282_, v___x_287_);
if (v___x_288_ == 0)
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(17u);
v___x_290_ = lean_nat_dec_le(v_n_282_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_unsigned_to_nat(18u);
v___x_292_ = lean_nat_dec_le(v_n_282_, v___x_291_);
if (v___x_292_ == 0)
{
uint8_t v___x_293_; 
v___x_293_ = 19;
return v___x_293_;
}
else
{
uint8_t v___x_294_; 
v___x_294_ = 18;
return v___x_294_;
}
}
else
{
uint8_t v___x_295_; 
v___x_295_ = 17;
return v___x_295_;
}
}
else
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = lean_unsigned_to_nat(15u);
v___x_297_ = lean_nat_dec_le(v_n_282_, v___x_296_);
if (v___x_297_ == 0)
{
uint8_t v___x_298_; 
v___x_298_ = 16;
return v___x_298_;
}
else
{
uint8_t v___x_299_; 
v___x_299_ = 15;
return v___x_299_;
}
}
}
else
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = lean_unsigned_to_nat(11u);
v___x_301_ = lean_nat_dec_le(v_n_282_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = lean_unsigned_to_nat(12u);
v___x_303_ = lean_nat_dec_le(v_n_282_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_304_ = lean_unsigned_to_nat(13u);
v___x_305_ = lean_nat_dec_le(v_n_282_, v___x_304_);
if (v___x_305_ == 0)
{
uint8_t v___x_306_; 
v___x_306_ = 14;
return v___x_306_;
}
else
{
uint8_t v___x_307_; 
v___x_307_ = 13;
return v___x_307_;
}
}
else
{
uint8_t v___x_308_; 
v___x_308_ = 12;
return v___x_308_;
}
}
else
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = lean_unsigned_to_nat(10u);
v___x_310_ = lean_nat_dec_le(v_n_282_, v___x_309_);
if (v___x_310_ == 0)
{
uint8_t v___x_311_; 
v___x_311_ = 11;
return v___x_311_;
}
else
{
uint8_t v___x_312_; 
v___x_312_ = 10;
return v___x_312_;
}
}
}
}
else
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = lean_unsigned_to_nat(4u);
v___x_314_ = lean_nat_dec_le(v_n_282_, v___x_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_315_ = lean_unsigned_to_nat(6u);
v___x_316_ = lean_nat_dec_le(v_n_282_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = lean_unsigned_to_nat(7u);
v___x_318_ = lean_nat_dec_le(v_n_282_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = lean_unsigned_to_nat(8u);
v___x_320_ = lean_nat_dec_le(v_n_282_, v___x_319_);
if (v___x_320_ == 0)
{
uint8_t v___x_321_; 
v___x_321_ = 9;
return v___x_321_;
}
else
{
uint8_t v___x_322_; 
v___x_322_ = 8;
return v___x_322_;
}
}
else
{
uint8_t v___x_323_; 
v___x_323_ = 7;
return v___x_323_;
}
}
else
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_unsigned_to_nat(5u);
v___x_325_ = lean_nat_dec_le(v_n_282_, v___x_324_);
if (v___x_325_ == 0)
{
uint8_t v___x_326_; 
v___x_326_ = 6;
return v___x_326_;
}
else
{
uint8_t v___x_327_; 
v___x_327_ = 5;
return v___x_327_;
}
}
}
else
{
lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_328_ = lean_unsigned_to_nat(1u);
v___x_329_ = lean_nat_dec_le(v_n_282_, v___x_328_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = lean_unsigned_to_nat(2u);
v___x_331_ = lean_nat_dec_le(v_n_282_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_332_ = lean_unsigned_to_nat(3u);
v___x_333_ = lean_nat_dec_le(v_n_282_, v___x_332_);
if (v___x_333_ == 0)
{
uint8_t v___x_334_; 
v___x_334_ = 4;
return v___x_334_;
}
else
{
uint8_t v___x_335_; 
v___x_335_ = 3;
return v___x_335_;
}
}
else
{
uint8_t v___x_336_; 
v___x_336_ = 2;
return v___x_336_;
}
}
else
{
lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_337_ = lean_unsigned_to_nat(0u);
v___x_338_ = lean_nat_dec_le(v_n_282_, v___x_337_);
if (v___x_338_ == 0)
{
uint8_t v___x_339_; 
v___x_339_ = 1;
return v___x_339_;
}
else
{
uint8_t v___x_340_; 
v___x_340_ = 0;
return v___x_340_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_ofNat___boxed(lean_object* v_n_341_){
_start:
{
uint8_t v_res_342_; lean_object* v_r_343_; 
v_res_342_ = l_LeanExport_Scan_ErrTag_ofNat(v_n_341_);
lean_dec(v_n_341_);
v_r_343_ = lean_box(v_res_342_);
return v_r_343_;
}
}
LEAN_EXPORT uint8_t l_LeanExport_Scan_instDecidableEqErrTag(uint8_t v_x_344_, uint8_t v_y_345_){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_346_ = lean_box(v_x_344_);
v___x_347_ = lean_obj_tag_nat(v___x_346_);
lean_dec(v___x_346_);
v___x_348_ = lean_box(v_y_345_);
v___x_349_ = lean_obj_tag_nat(v___x_348_);
lean_dec(v___x_348_);
v___x_350_ = lean_nat_dec_eq(v___x_347_, v___x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_instDecidableEqErrTag___boxed(lean_object* v_x_351_, lean_object* v_y_352_){
_start:
{
uint8_t v_x_23__boxed_353_; uint8_t v_y_24__boxed_354_; uint8_t v_res_355_; lean_object* v_r_356_; 
v_x_23__boxed_353_ = lean_unbox(v_x_351_);
v_y_24__boxed_354_ = lean_unbox(v_y_352_);
v_res_355_ = l_LeanExport_Scan_instDecidableEqErrTag(v_x_23__boxed_353_, v_y_24__boxed_354_);
v_r_356_ = lean_box(v_res_355_);
return v_r_356_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_describe(uint8_t v_x_377_){
_start:
{
switch(v_x_377_)
{
case 0:
{
lean_object* v___x_378_; 
v___x_378_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__0));
return v___x_378_;
}
case 1:
{
lean_object* v___x_379_; 
v___x_379_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__1));
return v___x_379_;
}
case 2:
{
lean_object* v___x_380_; 
v___x_380_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__2));
return v___x_380_;
}
case 3:
{
lean_object* v___x_381_; 
v___x_381_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__3));
return v___x_381_;
}
case 4:
{
lean_object* v___x_382_; 
v___x_382_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__4));
return v___x_382_;
}
case 5:
{
lean_object* v___x_383_; 
v___x_383_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__5));
return v___x_383_;
}
case 6:
{
lean_object* v___x_384_; 
v___x_384_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__6));
return v___x_384_;
}
case 7:
{
lean_object* v___x_385_; 
v___x_385_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__7));
return v___x_385_;
}
case 8:
{
lean_object* v___x_386_; 
v___x_386_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__8));
return v___x_386_;
}
case 9:
{
lean_object* v___x_387_; 
v___x_387_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__9));
return v___x_387_;
}
case 10:
{
lean_object* v___x_388_; 
v___x_388_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__10));
return v___x_388_;
}
case 11:
{
lean_object* v___x_389_; 
v___x_389_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__11));
return v___x_389_;
}
case 12:
{
lean_object* v___x_390_; 
v___x_390_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__12));
return v___x_390_;
}
case 13:
{
lean_object* v___x_391_; 
v___x_391_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__13));
return v___x_391_;
}
case 14:
{
lean_object* v___x_392_; 
v___x_392_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__14));
return v___x_392_;
}
case 15:
{
lean_object* v___x_393_; 
v___x_393_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__15));
return v___x_393_;
}
case 16:
{
lean_object* v___x_394_; 
v___x_394_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__16));
return v___x_394_;
}
case 17:
{
lean_object* v___x_395_; 
v___x_395_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__17));
return v___x_395_;
}
case 18:
{
lean_object* v___x_396_; 
v___x_396_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__18));
return v___x_396_;
}
default: 
{
lean_object* v___x_397_; 
v___x_397_ = ((lean_object*)(l_LeanExport_Scan_ErrTag_describe___closed__19));
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ErrTag_describe___boxed(lean_object* v_x_398_){
_start:
{
uint8_t v_x_184__boxed_399_; lean_object* v_res_400_; 
v_x_184__boxed_399_ = lean_unbox(v_x_398_);
v_res_400_ = l_LeanExport_Scan_ErrTag_describe(v_x_184__boxed_399_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg(lean_object* v_x_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = lean_obj_tag_nat(v_x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg___boxed(lean_object* v_x_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_LeanExport_Scan_ScanRes_ctorIdx___impl___redArg(v_x_403_);
lean_dec_ref(v_x_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl(lean_object* v_00_u03b1_405_, lean_object* v_x_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = lean_obj_tag_nat(v_x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorIdx___impl___boxed(lean_object* v_00_u03b1_408_, lean_object* v_x_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_LeanExport_Scan_ScanRes_ctorIdx___impl(v_00_u03b1_408_, v_x_409_);
lean_dec_ref(v_x_409_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim___redArg(lean_object* v_t_411_, lean_object* v_k_412_){
_start:
{
if (lean_obj_tag(v_t_411_) == 0)
{
lean_object* v_val_413_; size_t v_pos_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v_val_413_ = lean_ctor_get(v_t_411_, 0);
lean_inc(v_val_413_);
v_pos_414_ = lean_ctor_get_usize(v_t_411_, 1);
lean_dec_ref_known(v_t_411_, 1);
v___x_415_ = lean_box_usize(v_pos_414_);
v___x_416_ = lean_apply_2(v_k_412_, v_val_413_, v___x_415_);
return v___x_416_;
}
else
{
lean_object* v_e_417_; lean_object* v___x_418_; 
v_e_417_ = lean_ctor_get(v_t_411_, 0);
lean_inc_ref(v_e_417_);
lean_dec_ref_known(v_t_411_, 1);
v___x_418_ = lean_apply_1(v_k_412_, v_e_417_);
return v___x_418_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim(lean_object* v_00_u03b1_419_, lean_object* v_motive_420_, lean_object* v_ctorIdx_421_, lean_object* v_t_422_, lean_object* v_h_423_, lean_object* v_k_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_422_, v_k_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ctorElim___boxed(lean_object* v_00_u03b1_426_, lean_object* v_motive_427_, lean_object* v_ctorIdx_428_, lean_object* v_t_429_, lean_object* v_h_430_, lean_object* v_k_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_LeanExport_Scan_ScanRes_ctorElim(v_00_u03b1_426_, v_motive_427_, v_ctorIdx_428_, v_t_429_, v_h_430_, v_k_431_);
lean_dec(v_ctorIdx_428_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ok_elim___redArg(lean_object* v_t_433_, lean_object* v_ok_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_433_, v_ok_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_ok_elim(lean_object* v_00_u03b1_436_, lean_object* v_motive_437_, lean_object* v_t_438_, lean_object* v_h_439_, lean_object* v_ok_440_){
_start:
{
lean_object* v___x_441_; 
v___x_441_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_438_, v_ok_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_err_elim___redArg(lean_object* v_t_442_, lean_object* v_err_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_442_, v_err_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanRes_err_elim(lean_object* v_00_u03b1_445_, lean_object* v_motive_446_, lean_object* v_t_447_, lean_object* v_h_448_, lean_object* v_err_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_LeanExport_Scan_ScanRes_ctorElim___redArg(v_t_447_, v_err_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanErr_render(lean_object* v_e_453_){
_start:
{
lean_object* v_offset_454_; uint8_t v_what_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v_offset_454_ = lean_ctor_get(v_e_453_, 0);
v_what_455_ = lean_ctor_get_uint8(v_e_453_, sizeof(void*)*1);
v___x_456_ = l_LeanExport_Scan_ErrTag_describe(v_what_455_);
v___x_457_ = ((lean_object*)(l_LeanExport_Scan_ScanErr_render___closed__0));
v___x_458_ = lean_string_append(v___x_456_, v___x_457_);
v___x_459_ = l_Nat_reprFast(v_offset_454_);
v___x_460_ = lean_string_append(v___x_458_, v___x_459_);
lean_dec_ref(v___x_459_);
v___x_461_ = ((lean_object*)(l_LeanExport_Scan_ScanErr_render___closed__1));
v___x_462_ = lean_string_append(v___x_460_, v___x_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ScanErr_render___boxed(lean_object* v_e_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_LeanExport_Scan_ScanErr_render(v_e_463_);
lean_dec_ref(v_e_463_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorIdx___impl(lean_object* v_x_465_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = lean_obj_tag_nat(v_x_465_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorIdx___impl___boxed(lean_object* v_x_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_LeanExport_Scan_NameRec_ctorIdx___impl(v_x_467_);
lean_dec_ref(v_x_467_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim___redArg(lean_object* v_t_469_, lean_object* v_k_470_){
_start:
{
if (lean_obj_tag(v_t_469_) == 0)
{
lean_object* v_pre_471_; lean_object* v_s_472_; lean_object* v___x_473_; 
v_pre_471_ = lean_ctor_get(v_t_469_, 0);
lean_inc(v_pre_471_);
v_s_472_ = lean_ctor_get(v_t_469_, 1);
lean_inc_ref(v_s_472_);
lean_dec_ref_known(v_t_469_, 2);
v___x_473_ = lean_apply_2(v_k_470_, v_pre_471_, v_s_472_);
return v___x_473_;
}
else
{
lean_object* v_pre_474_; lean_object* v_n_475_; lean_object* v___x_476_; 
v_pre_474_ = lean_ctor_get(v_t_469_, 0);
lean_inc(v_pre_474_);
v_n_475_ = lean_ctor_get(v_t_469_, 1);
lean_inc(v_n_475_);
lean_dec_ref_known(v_t_469_, 2);
v___x_476_ = lean_apply_2(v_k_470_, v_pre_474_, v_n_475_);
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim(lean_object* v_motive_477_, lean_object* v_ctorIdx_478_, lean_object* v_t_479_, lean_object* v_h_480_, lean_object* v_k_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_479_, v_k_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_ctorElim___boxed(lean_object* v_motive_483_, lean_object* v_ctorIdx_484_, lean_object* v_t_485_, lean_object* v_h_486_, lean_object* v_k_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_LeanExport_Scan_NameRec_ctorElim(v_motive_483_, v_ctorIdx_484_, v_t_485_, v_h_486_, v_k_487_);
lean_dec(v_ctorIdx_484_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_str_elim___redArg(lean_object* v_t_489_, lean_object* v_str_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_489_, v_str_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_str_elim(lean_object* v_motive_492_, lean_object* v_t_493_, lean_object* v_h_494_, lean_object* v_str_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_493_, v_str_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_num_elim___redArg(lean_object* v_t_497_, lean_object* v_num_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_497_, v_num_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_NameRec_num_elim(lean_object* v_motive_500_, lean_object* v_t_501_, lean_object* v_h_502_, lean_object* v_num_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_LeanExport_Scan_NameRec_ctorElim___redArg(v_t_501_, v_num_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorIdx___impl(lean_object* v_x_505_){
_start:
{
lean_object* v___x_506_; 
v___x_506_ = lean_obj_tag_nat(v_x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorIdx___impl___boxed(lean_object* v_x_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_LeanExport_Scan_LevelRec_ctorIdx___impl(v_x_507_);
lean_dec_ref(v_x_507_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim___redArg(lean_object* v_t_509_, lean_object* v_k_510_){
_start:
{
switch(lean_obj_tag(v_t_509_))
{
case 1:
{
lean_object* v_u_511_; lean_object* v_v_512_; lean_object* v___x_513_; 
v_u_511_ = lean_ctor_get(v_t_509_, 0);
lean_inc(v_u_511_);
v_v_512_ = lean_ctor_get(v_t_509_, 1);
lean_inc(v_v_512_);
lean_dec_ref_known(v_t_509_, 2);
v___x_513_ = lean_apply_2(v_k_510_, v_u_511_, v_v_512_);
return v___x_513_;
}
case 2:
{
lean_object* v_u_514_; lean_object* v_v_515_; lean_object* v___x_516_; 
v_u_514_ = lean_ctor_get(v_t_509_, 0);
lean_inc(v_u_514_);
v_v_515_ = lean_ctor_get(v_t_509_, 1);
lean_inc(v_v_515_);
lean_dec_ref_known(v_t_509_, 2);
v___x_516_ = lean_apply_2(v_k_510_, v_u_514_, v_v_515_);
return v___x_516_;
}
default: 
{
lean_object* v_u_517_; lean_object* v___x_518_; 
v_u_517_ = lean_ctor_get(v_t_509_, 0);
lean_inc(v_u_517_);
lean_dec_ref(v_t_509_);
v___x_518_ = lean_apply_1(v_k_510_, v_u_517_);
return v___x_518_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim(lean_object* v_motive_519_, lean_object* v_ctorIdx_520_, lean_object* v_t_521_, lean_object* v_h_522_, lean_object* v_k_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_521_, v_k_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_ctorElim___boxed(lean_object* v_motive_525_, lean_object* v_ctorIdx_526_, lean_object* v_t_527_, lean_object* v_h_528_, lean_object* v_k_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_LeanExport_Scan_LevelRec_ctorElim(v_motive_525_, v_ctorIdx_526_, v_t_527_, v_h_528_, v_k_529_);
lean_dec(v_ctorIdx_526_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_succ_elim___redArg(lean_object* v_t_531_, lean_object* v_succ_532_){
_start:
{
lean_object* v___x_533_; 
v___x_533_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_531_, v_succ_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_succ_elim(lean_object* v_motive_534_, lean_object* v_t_535_, lean_object* v_h_536_, lean_object* v_succ_537_){
_start:
{
lean_object* v___x_538_; 
v___x_538_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_535_, v_succ_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_max_elim___redArg(lean_object* v_t_539_, lean_object* v_max_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_539_, v_max_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_max_elim(lean_object* v_motive_542_, lean_object* v_t_543_, lean_object* v_h_544_, lean_object* v_max_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_543_, v_max_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_imax_elim___redArg(lean_object* v_t_547_, lean_object* v_imax_548_){
_start:
{
lean_object* v___x_549_; 
v___x_549_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_547_, v_imax_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_imax_elim(lean_object* v_motive_550_, lean_object* v_t_551_, lean_object* v_h_552_, lean_object* v_imax_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_551_, v_imax_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_param_elim___redArg(lean_object* v_t_555_, lean_object* v_param_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_555_, v_param_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LevelRec_param_elim(lean_object* v_motive_558_, lean_object* v_t_559_, lean_object* v_h_560_, lean_object* v_param_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l_LeanExport_Scan_LevelRec_ctorElim___redArg(v_t_559_, v_param_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl(uint8_t v_x_563_){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = lean_box(v_x_563_);
v___x_565_ = lean_obj_tag_nat(v___x_564_);
lean_dec(v___x_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl___boxed(lean_object* v_x_566_){
_start:
{
uint8_t v_x_4__boxed_567_; lean_object* v_res_568_; 
v_x_4__boxed_567_ = lean_unbox(v_x_566_);
v_res_568_ = l_LeanExport_Scan_BinderInfoRec_ctorIdx___impl(v_x_4__boxed_567_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg(lean_object* v_k_569_){
_start:
{
lean_inc(v_k_569_);
return v_k_569_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg___boxed(lean_object* v_k_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l_LeanExport_Scan_BinderInfoRec_ctorElim___redArg(v_k_570_);
lean_dec(v_k_570_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim(lean_object* v_motive_572_, lean_object* v_ctorIdx_573_, uint8_t v_t_574_, lean_object* v_h_575_, lean_object* v_k_576_){
_start:
{
lean_inc(v_k_576_);
return v_k_576_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_ctorElim___boxed(lean_object* v_motive_577_, lean_object* v_ctorIdx_578_, lean_object* v_t_579_, lean_object* v_h_580_, lean_object* v_k_581_){
_start:
{
uint8_t v_t_boxed_582_; lean_object* v_res_583_; 
v_t_boxed_582_ = lean_unbox(v_t_579_);
v_res_583_ = l_LeanExport_Scan_BinderInfoRec_ctorElim(v_motive_577_, v_ctorIdx_578_, v_t_boxed_582_, v_h_580_, v_k_581_);
lean_dec(v_k_581_);
lean_dec(v_ctorIdx_578_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___redArg(lean_object* v_default_584_){
_start:
{
lean_inc(v_default_584_);
return v_default_584_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___redArg___boxed(lean_object* v_default_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_LeanExport_Scan_BinderInfoRec_default_elim___redArg(v_default_585_);
lean_dec(v_default_585_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim(lean_object* v_motive_587_, uint8_t v_t_588_, lean_object* v_h_589_, lean_object* v_default_590_){
_start:
{
lean_inc(v_default_590_);
return v_default_590_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_default_elim___boxed(lean_object* v_motive_591_, lean_object* v_t_592_, lean_object* v_h_593_, lean_object* v_default_594_){
_start:
{
uint8_t v_t_boxed_595_; lean_object* v_res_596_; 
v_t_boxed_595_ = lean_unbox(v_t_592_);
v_res_596_ = l_LeanExport_Scan_BinderInfoRec_default_elim(v_motive_591_, v_t_boxed_595_, v_h_593_, v_default_594_);
lean_dec(v_default_594_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg(lean_object* v_implicit_597_){
_start:
{
lean_inc(v_implicit_597_);
return v_implicit_597_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg___boxed(lean_object* v_implicit_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_LeanExport_Scan_BinderInfoRec_implicit_elim___redArg(v_implicit_598_);
lean_dec(v_implicit_598_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim(lean_object* v_motive_600_, uint8_t v_t_601_, lean_object* v_h_602_, lean_object* v_implicit_603_){
_start:
{
lean_inc(v_implicit_603_);
return v_implicit_603_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_implicit_elim___boxed(lean_object* v_motive_604_, lean_object* v_t_605_, lean_object* v_h_606_, lean_object* v_implicit_607_){
_start:
{
uint8_t v_t_boxed_608_; lean_object* v_res_609_; 
v_t_boxed_608_ = lean_unbox(v_t_605_);
v_res_609_ = l_LeanExport_Scan_BinderInfoRec_implicit_elim(v_motive_604_, v_t_boxed_608_, v_h_606_, v_implicit_607_);
lean_dec(v_implicit_607_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg(lean_object* v_strictImplicit_610_){
_start:
{
lean_inc(v_strictImplicit_610_);
return v_strictImplicit_610_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg___boxed(lean_object* v_strictImplicit_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___redArg(v_strictImplicit_611_);
lean_dec(v_strictImplicit_611_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim(lean_object* v_motive_613_, uint8_t v_t_614_, lean_object* v_h_615_, lean_object* v_strictImplicit_616_){
_start:
{
lean_inc(v_strictImplicit_616_);
return v_strictImplicit_616_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim___boxed(lean_object* v_motive_617_, lean_object* v_t_618_, lean_object* v_h_619_, lean_object* v_strictImplicit_620_){
_start:
{
uint8_t v_t_boxed_621_; lean_object* v_res_622_; 
v_t_boxed_621_ = lean_unbox(v_t_618_);
v_res_622_ = l_LeanExport_Scan_BinderInfoRec_strictImplicit_elim(v_motive_617_, v_t_boxed_621_, v_h_619_, v_strictImplicit_620_);
lean_dec(v_strictImplicit_620_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg(lean_object* v_instImplicit_623_){
_start:
{
lean_inc(v_instImplicit_623_);
return v_instImplicit_623_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg___boxed(lean_object* v_instImplicit_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___redArg(v_instImplicit_624_);
lean_dec(v_instImplicit_624_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim(lean_object* v_motive_626_, uint8_t v_t_627_, lean_object* v_h_628_, lean_object* v_instImplicit_629_){
_start:
{
lean_inc(v_instImplicit_629_);
return v_instImplicit_629_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_BinderInfoRec_instImplicit_elim___boxed(lean_object* v_motive_630_, lean_object* v_t_631_, lean_object* v_h_632_, lean_object* v_instImplicit_633_){
_start:
{
uint8_t v_t_boxed_634_; lean_object* v_res_635_; 
v_t_boxed_634_ = lean_unbox(v_t_631_);
v_res_635_ = l_LeanExport_Scan_BinderInfoRec_instImplicit_elim(v_motive_630_, v_t_boxed_634_, v_h_632_, v_instImplicit_633_);
lean_dec(v_instImplicit_633_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorIdx___impl(lean_object* v_x_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = lean_obj_tag_nat(v_x_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorIdx___impl___boxed(lean_object* v_x_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_LeanExport_Scan_ExprRec_ctorIdx___impl(v_x_638_);
lean_dec_ref(v_x_638_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim___redArg(lean_object* v_t_640_, lean_object* v_k_641_){
_start:
{
switch(lean_obj_tag(v_t_640_))
{
case 2:
{
lean_object* v_name_642_; lean_object* v_us_643_; lean_object* v___x_644_; 
v_name_642_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_name_642_);
v_us_643_ = lean_ctor_get(v_t_640_, 1);
lean_inc(v_us_643_);
lean_dec_ref_known(v_t_640_, 2);
v___x_644_ = lean_apply_2(v_k_641_, v_name_642_, v_us_643_);
return v___x_644_;
}
case 3:
{
lean_object* v_fn_645_; lean_object* v_arg_646_; lean_object* v___x_647_; 
v_fn_645_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_fn_645_);
v_arg_646_ = lean_ctor_get(v_t_640_, 1);
lean_inc(v_arg_646_);
lean_dec_ref_known(v_t_640_, 2);
v___x_647_ = lean_apply_2(v_k_641_, v_fn_645_, v_arg_646_);
return v___x_647_;
}
case 4:
{
lean_object* v_name_648_; uint8_t v_binderInfo_649_; lean_object* v_type_650_; lean_object* v_body_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v_name_648_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_name_648_);
v_binderInfo_649_ = lean_ctor_get_uint8(v_t_640_, sizeof(void*)*3);
v_type_650_ = lean_ctor_get(v_t_640_, 1);
lean_inc(v_type_650_);
v_body_651_ = lean_ctor_get(v_t_640_, 2);
lean_inc(v_body_651_);
lean_dec_ref_known(v_t_640_, 3);
v___x_652_ = lean_box(v_binderInfo_649_);
v___x_653_ = lean_apply_4(v_k_641_, v_name_648_, v___x_652_, v_type_650_, v_body_651_);
return v___x_653_;
}
case 5:
{
lean_object* v_name_654_; uint8_t v_binderInfo_655_; lean_object* v_type_656_; lean_object* v_body_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
v_name_654_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_name_654_);
v_binderInfo_655_ = lean_ctor_get_uint8(v_t_640_, sizeof(void*)*3);
v_type_656_ = lean_ctor_get(v_t_640_, 1);
lean_inc(v_type_656_);
v_body_657_ = lean_ctor_get(v_t_640_, 2);
lean_inc(v_body_657_);
lean_dec_ref_known(v_t_640_, 3);
v___x_658_ = lean_box(v_binderInfo_655_);
v___x_659_ = lean_apply_4(v_k_641_, v_name_654_, v___x_658_, v_type_656_, v_body_657_);
return v___x_659_;
}
case 6:
{
lean_object* v_name_660_; lean_object* v_type_661_; lean_object* v_value_662_; lean_object* v_body_663_; uint8_t v_nondep_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v_name_660_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_name_660_);
v_type_661_ = lean_ctor_get(v_t_640_, 1);
lean_inc(v_type_661_);
v_value_662_ = lean_ctor_get(v_t_640_, 2);
lean_inc(v_value_662_);
v_body_663_ = lean_ctor_get(v_t_640_, 3);
lean_inc(v_body_663_);
v_nondep_664_ = lean_ctor_get_uint8(v_t_640_, sizeof(void*)*4);
lean_dec_ref_known(v_t_640_, 4);
v___x_665_ = lean_box(v_nondep_664_);
v___x_666_ = lean_apply_5(v_k_641_, v_name_660_, v_type_661_, v_value_662_, v_body_663_, v___x_665_);
return v___x_666_;
}
case 7:
{
lean_object* v_typeName_667_; lean_object* v_idx_668_; lean_object* v_struct_669_; lean_object* v___x_670_; 
v_typeName_667_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_typeName_667_);
v_idx_668_ = lean_ctor_get(v_t_640_, 1);
lean_inc(v_idx_668_);
v_struct_669_ = lean_ctor_get(v_t_640_, 2);
lean_inc(v_struct_669_);
lean_dec_ref_known(v_t_640_, 3);
v___x_670_ = lean_apply_3(v_k_641_, v_typeName_667_, v_idx_668_, v_struct_669_);
return v___x_670_;
}
case 9:
{
lean_object* v_s_671_; lean_object* v___x_672_; 
v_s_671_ = lean_ctor_get(v_t_640_, 0);
lean_inc_ref(v_s_671_);
lean_dec_ref_known(v_t_640_, 1);
v___x_672_ = lean_apply_1(v_k_641_, v_s_671_);
return v___x_672_;
}
default: 
{
lean_object* v_k_673_; lean_object* v___x_674_; 
v_k_673_ = lean_ctor_get(v_t_640_, 0);
lean_inc(v_k_673_);
lean_dec_ref(v_t_640_);
v___x_674_ = lean_apply_1(v_k_641_, v_k_673_);
return v___x_674_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim(lean_object* v_motive_675_, lean_object* v_ctorIdx_676_, lean_object* v_t_677_, lean_object* v_h_678_, lean_object* v_k_679_){
_start:
{
lean_object* v___x_680_; 
v___x_680_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_677_, v_k_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_ctorElim___boxed(lean_object* v_motive_681_, lean_object* v_ctorIdx_682_, lean_object* v_t_683_, lean_object* v_h_684_, lean_object* v_k_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_LeanExport_Scan_ExprRec_ctorElim(v_motive_681_, v_ctorIdx_682_, v_t_683_, v_h_684_, v_k_685_);
lean_dec(v_ctorIdx_682_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_bvar_elim___redArg(lean_object* v_t_687_, lean_object* v_bvar_688_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_687_, v_bvar_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_bvar_elim(lean_object* v_motive_690_, lean_object* v_t_691_, lean_object* v_h_692_, lean_object* v_bvar_693_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_691_, v_bvar_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_sort_elim___redArg(lean_object* v_t_695_, lean_object* v_sort_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_695_, v_sort_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_sort_elim(lean_object* v_motive_698_, lean_object* v_t_699_, lean_object* v_h_700_, lean_object* v_sort_701_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_699_, v_sort_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_const_elim___redArg(lean_object* v_t_703_, lean_object* v_const_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_703_, v_const_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_const_elim(lean_object* v_motive_706_, lean_object* v_t_707_, lean_object* v_h_708_, lean_object* v_const_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_707_, v_const_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_app_elim___redArg(lean_object* v_t_711_, lean_object* v_app_712_){
_start:
{
lean_object* v___x_713_; 
v___x_713_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_711_, v_app_712_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_app_elim(lean_object* v_motive_714_, lean_object* v_t_715_, lean_object* v_h_716_, lean_object* v_app_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_715_, v_app_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_lam_elim___redArg(lean_object* v_t_719_, lean_object* v_lam_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_719_, v_lam_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_lam_elim(lean_object* v_motive_722_, lean_object* v_t_723_, lean_object* v_h_724_, lean_object* v_lam_725_){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_723_, v_lam_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_forallE_elim___redArg(lean_object* v_t_727_, lean_object* v_forallE_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_727_, v_forallE_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_forallE_elim(lean_object* v_motive_730_, lean_object* v_t_731_, lean_object* v_h_732_, lean_object* v_forallE_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_731_, v_forallE_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_letE_elim___redArg(lean_object* v_t_735_, lean_object* v_letE_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_735_, v_letE_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_letE_elim(lean_object* v_motive_738_, lean_object* v_t_739_, lean_object* v_h_740_, lean_object* v_letE_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_739_, v_letE_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_proj_elim___redArg(lean_object* v_t_743_, lean_object* v_proj_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_743_, v_proj_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_proj_elim(lean_object* v_motive_746_, lean_object* v_t_747_, lean_object* v_h_748_, lean_object* v_proj_749_){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_747_, v_proj_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_natVal_elim___redArg(lean_object* v_t_751_, lean_object* v_natVal_752_){
_start:
{
lean_object* v___x_753_; 
v___x_753_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_751_, v_natVal_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_natVal_elim(lean_object* v_motive_754_, lean_object* v_t_755_, lean_object* v_h_756_, lean_object* v_natVal_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_755_, v_natVal_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_strVal_elim___redArg(lean_object* v_t_759_, lean_object* v_strVal_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_759_, v_strVal_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_strVal_elim(lean_object* v_motive_762_, lean_object* v_t_763_, lean_object* v_h_764_, lean_object* v_strVal_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_763_, v_strVal_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_mdata_elim___redArg(lean_object* v_t_767_, lean_object* v_mdata_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_767_, v_mdata_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_ExprRec_mdata_elim(lean_object* v_motive_770_, lean_object* v_t_771_, lean_object* v_h_772_, lean_object* v_mdata_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_LeanExport_Scan_ExprRec_ctorElim___redArg(v_t_771_, v_mdata_773_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorIdx___impl(lean_object* v_x_775_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = lean_obj_tag_nat(v_x_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorIdx___impl___boxed(lean_object* v_x_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_LeanExport_Scan_HintsRec_ctorIdx___impl(v_x_777_);
lean_dec(v_x_777_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim___redArg(lean_object* v_t_779_, lean_object* v_k_780_){
_start:
{
if (lean_obj_tag(v_t_779_) == 2)
{
lean_object* v_n_781_; lean_object* v___x_782_; 
v_n_781_ = lean_ctor_get(v_t_779_, 0);
lean_inc(v_n_781_);
lean_dec_ref_known(v_t_779_, 1);
v___x_782_ = lean_apply_1(v_k_780_, v_n_781_);
return v___x_782_;
}
else
{
lean_dec(v_t_779_);
return v_k_780_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim(lean_object* v_motive_783_, lean_object* v_ctorIdx_784_, lean_object* v_t_785_, lean_object* v_h_786_, lean_object* v_k_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_785_, v_k_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_ctorElim___boxed(lean_object* v_motive_789_, lean_object* v_ctorIdx_790_, lean_object* v_t_791_, lean_object* v_h_792_, lean_object* v_k_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_LeanExport_Scan_HintsRec_ctorElim(v_motive_789_, v_ctorIdx_790_, v_t_791_, v_h_792_, v_k_793_);
lean_dec(v_ctorIdx_790_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_abbrev_elim___redArg(lean_object* v_t_795_, lean_object* v_abbrev_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_795_, v_abbrev_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_abbrev_elim(lean_object* v_motive_798_, lean_object* v_t_799_, lean_object* v_h_800_, lean_object* v_abbrev_801_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_799_, v_abbrev_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_opaque_elim___redArg(lean_object* v_t_803_, lean_object* v_opaque_804_){
_start:
{
lean_object* v___x_805_; 
v___x_805_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_803_, v_opaque_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_opaque_elim(lean_object* v_motive_806_, lean_object* v_t_807_, lean_object* v_h_808_, lean_object* v_opaque_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_807_, v_opaque_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_regular_elim___redArg(lean_object* v_t_811_, lean_object* v_regular_812_){
_start:
{
lean_object* v___x_813_; 
v___x_813_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_811_, v_regular_812_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_HintsRec_regular_elim(lean_object* v_motive_814_, lean_object* v_t_815_, lean_object* v_h_816_, lean_object* v_regular_817_){
_start:
{
lean_object* v___x_818_; 
v___x_818_ = l_LeanExport_Scan_HintsRec_ctorElim___redArg(v_t_815_, v_regular_817_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorIdx___impl(lean_object* v_x_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = lean_obj_tag_nat(v_x_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorIdx___impl___boxed(lean_object* v_x_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l_LeanExport_Scan_DeclRec_ctorIdx___impl(v_x_821_);
lean_dec_ref(v_x_821_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim___redArg(lean_object* v_t_823_, lean_object* v_k_824_){
_start:
{
switch(lean_obj_tag(v_t_823_))
{
case 0:
{
lean_object* v_cv_825_; uint8_t v_isUnsafe_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v_cv_825_ = lean_ctor_get(v_t_823_, 0);
lean_inc_ref(v_cv_825_);
v_isUnsafe_826_ = lean_ctor_get_uint8(v_t_823_, sizeof(void*)*1);
lean_dec_ref_known(v_t_823_, 1);
v___x_827_ = lean_box(v_isUnsafe_826_);
v___x_828_ = lean_apply_2(v_k_824_, v_cv_825_, v___x_827_);
return v___x_828_;
}
case 1:
{
lean_object* v_cv_829_; lean_object* v_value_830_; lean_object* v_hints_831_; lean_object* v_safety_832_; lean_object* v_all_833_; lean_object* v___x_834_; 
v_cv_829_ = lean_ctor_get(v_t_823_, 0);
lean_inc_ref(v_cv_829_);
v_value_830_ = lean_ctor_get(v_t_823_, 1);
lean_inc(v_value_830_);
v_hints_831_ = lean_ctor_get(v_t_823_, 2);
lean_inc(v_hints_831_);
v_safety_832_ = lean_ctor_get(v_t_823_, 3);
lean_inc_ref(v_safety_832_);
v_all_833_ = lean_ctor_get(v_t_823_, 4);
lean_inc(v_all_833_);
lean_dec_ref_known(v_t_823_, 5);
v___x_834_ = lean_apply_5(v_k_824_, v_cv_829_, v_value_830_, v_hints_831_, v_safety_832_, v_all_833_);
return v___x_834_;
}
case 2:
{
lean_object* v_cv_835_; lean_object* v_value_836_; lean_object* v_all_837_; lean_object* v___x_838_; 
v_cv_835_ = lean_ctor_get(v_t_823_, 0);
lean_inc_ref(v_cv_835_);
v_value_836_ = lean_ctor_get(v_t_823_, 1);
lean_inc(v_value_836_);
v_all_837_ = lean_ctor_get(v_t_823_, 2);
lean_inc(v_all_837_);
lean_dec_ref_known(v_t_823_, 3);
v___x_838_ = lean_apply_3(v_k_824_, v_cv_835_, v_value_836_, v_all_837_);
return v___x_838_;
}
case 3:
{
lean_object* v_cv_839_; lean_object* v_value_840_; uint8_t v_isUnsafe_841_; lean_object* v_all_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v_cv_839_ = lean_ctor_get(v_t_823_, 0);
lean_inc_ref(v_cv_839_);
v_value_840_ = lean_ctor_get(v_t_823_, 1);
lean_inc(v_value_840_);
v_isUnsafe_841_ = lean_ctor_get_uint8(v_t_823_, sizeof(void*)*3);
v_all_842_ = lean_ctor_get(v_t_823_, 2);
lean_inc(v_all_842_);
lean_dec_ref_known(v_t_823_, 3);
v___x_843_ = lean_box(v_isUnsafe_841_);
v___x_844_ = lean_apply_4(v_k_824_, v_cv_839_, v_value_840_, v___x_843_, v_all_842_);
return v___x_844_;
}
case 4:
{
lean_object* v_cv_845_; lean_object* v_kind_846_; lean_object* v___x_847_; 
v_cv_845_ = lean_ctor_get(v_t_823_, 0);
lean_inc_ref(v_cv_845_);
v_kind_846_ = lean_ctor_get(v_t_823_, 1);
lean_inc_ref(v_kind_846_);
lean_dec_ref_known(v_t_823_, 2);
v___x_847_ = lean_apply_2(v_k_824_, v_cv_845_, v_kind_846_);
return v___x_847_;
}
default: 
{
lean_object* v_types_848_; lean_object* v_ctors_849_; lean_object* v_recs_850_; lean_object* v___x_851_; 
v_types_848_ = lean_ctor_get(v_t_823_, 0);
lean_inc(v_types_848_);
v_ctors_849_ = lean_ctor_get(v_t_823_, 1);
lean_inc(v_ctors_849_);
v_recs_850_ = lean_ctor_get(v_t_823_, 2);
lean_inc(v_recs_850_);
lean_dec_ref_known(v_t_823_, 3);
v___x_851_ = lean_apply_3(v_k_824_, v_types_848_, v_ctors_849_, v_recs_850_);
return v___x_851_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim(lean_object* v_motive_852_, lean_object* v_ctorIdx_853_, lean_object* v_t_854_, lean_object* v_h_855_, lean_object* v_k_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_854_, v_k_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ctorElim___boxed(lean_object* v_motive_858_, lean_object* v_ctorIdx_859_, lean_object* v_t_860_, lean_object* v_h_861_, lean_object* v_k_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l_LeanExport_Scan_DeclRec_ctorElim(v_motive_858_, v_ctorIdx_859_, v_t_860_, v_h_861_, v_k_862_);
lean_dec(v_ctorIdx_859_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ax_elim___redArg(lean_object* v_t_864_, lean_object* v_ax_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_864_, v_ax_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ax_elim(lean_object* v_motive_867_, lean_object* v_t_868_, lean_object* v_h_869_, lean_object* v_ax_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_868_, v_ax_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_defn_elim___redArg(lean_object* v_t_872_, lean_object* v_defn_873_){
_start:
{
lean_object* v___x_874_; 
v___x_874_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_872_, v_defn_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_defn_elim(lean_object* v_motive_875_, lean_object* v_t_876_, lean_object* v_h_877_, lean_object* v_defn_878_){
_start:
{
lean_object* v___x_879_; 
v___x_879_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_876_, v_defn_878_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_thm_elim___redArg(lean_object* v_t_880_, lean_object* v_thm_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_880_, v_thm_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_thm_elim(lean_object* v_motive_883_, lean_object* v_t_884_, lean_object* v_h_885_, lean_object* v_thm_886_){
_start:
{
lean_object* v___x_887_; 
v___x_887_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_884_, v_thm_886_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_opaq_elim___redArg(lean_object* v_t_888_, lean_object* v_opaq_889_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_888_, v_opaq_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_opaq_elim(lean_object* v_motive_891_, lean_object* v_t_892_, lean_object* v_h_893_, lean_object* v_opaq_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_892_, v_opaq_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_quot_elim___redArg(lean_object* v_t_896_, lean_object* v_quot_897_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_896_, v_quot_897_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_quot_elim(lean_object* v_motive_899_, lean_object* v_t_900_, lean_object* v_h_901_, lean_object* v_quot_902_){
_start:
{
lean_object* v___x_903_; 
v___x_903_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_900_, v_quot_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ind_elim___redArg(lean_object* v_t_904_, lean_object* v_ind_905_){
_start:
{
lean_object* v___x_906_; 
v___x_906_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_904_, v_ind_905_);
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_DeclRec_ind_elim(lean_object* v_motive_907_, lean_object* v_t_908_, lean_object* v_h_909_, lean_object* v_ind_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_LeanExport_Scan_DeclRec_ctorElim___redArg(v_t_908_, v_ind_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorIdx___impl(lean_object* v_x_912_){
_start:
{
lean_object* v___x_913_; 
v___x_913_ = lean_obj_tag_nat(v_x_912_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorIdx___impl___boxed(lean_object* v_x_914_){
_start:
{
lean_object* v_res_915_; 
v_res_915_ = l_LeanExport_Scan_LineRec_ctorIdx___impl(v_x_914_);
lean_dec(v_x_914_);
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim___redArg(lean_object* v_t_916_, lean_object* v_k_917_){
_start:
{
switch(lean_obj_tag(v_t_916_))
{
case 3:
{
lean_object* v_d_918_; lean_object* v___x_919_; 
v_d_918_ = lean_ctor_get(v_t_916_, 0);
lean_inc_ref(v_d_918_);
lean_dec_ref_known(v_t_916_, 1);
v___x_919_ = lean_apply_1(v_k_917_, v_d_918_);
return v___x_919_;
}
case 4:
{
return v_k_917_;
}
default: 
{
lean_object* v_i_920_; lean_object* v_r_921_; lean_object* v___x_922_; 
v_i_920_ = lean_ctor_get(v_t_916_, 0);
lean_inc(v_i_920_);
v_r_921_ = lean_ctor_get(v_t_916_, 1);
lean_inc_ref(v_r_921_);
lean_dec(v_t_916_);
v___x_922_ = lean_apply_2(v_k_917_, v_i_920_, v_r_921_);
return v___x_922_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim(lean_object* v_motive_923_, lean_object* v_ctorIdx_924_, lean_object* v_t_925_, lean_object* v_h_926_, lean_object* v_k_927_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_925_, v_k_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_ctorElim___boxed(lean_object* v_motive_929_, lean_object* v_ctorIdx_930_, lean_object* v_t_931_, lean_object* v_h_932_, lean_object* v_k_933_){
_start:
{
lean_object* v_res_934_; 
v_res_934_ = l_LeanExport_Scan_LineRec_ctorElim(v_motive_929_, v_ctorIdx_930_, v_t_931_, v_h_932_, v_k_933_);
lean_dec(v_ctorIdx_930_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_name_elim___redArg(lean_object* v_t_935_, lean_object* v_name_936_){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_935_, v_name_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_name_elim(lean_object* v_motive_938_, lean_object* v_t_939_, lean_object* v_h_940_, lean_object* v_name_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_939_, v_name_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_level_elim___redArg(lean_object* v_t_943_, lean_object* v_level_944_){
_start:
{
lean_object* v___x_945_; 
v___x_945_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_943_, v_level_944_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_level_elim(lean_object* v_motive_946_, lean_object* v_t_947_, lean_object* v_h_948_, lean_object* v_level_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_947_, v_level_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_expr_elim___redArg(lean_object* v_t_951_, lean_object* v_expr_952_){
_start:
{
lean_object* v___x_953_; 
v___x_953_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_951_, v_expr_952_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_expr_elim(lean_object* v_motive_954_, lean_object* v_t_955_, lean_object* v_h_956_, lean_object* v_expr_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_955_, v_expr_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_decl_elim___redArg(lean_object* v_t_959_, lean_object* v_decl_960_){
_start:
{
lean_object* v___x_961_; 
v___x_961_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_959_, v_decl_960_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_decl_elim(lean_object* v_motive_962_, lean_object* v_t_963_, lean_object* v_h_964_, lean_object* v_decl_965_){
_start:
{
lean_object* v___x_966_; 
v___x_966_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_963_, v_decl_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_header_elim___redArg(lean_object* v_t_967_, lean_object* v_header_968_){
_start:
{
lean_object* v___x_969_; 
v___x_969_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_967_, v_header_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_Scan_LineRec_header_elim(lean_object* v_motive_970_, lean_object* v_t_971_, lean_object* v_h_972_, lean_object* v_header_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_LeanExport_Scan_LineRec_ctorElim___redArg(v_t_971_, v_header_973_);
return v___x_974_;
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
