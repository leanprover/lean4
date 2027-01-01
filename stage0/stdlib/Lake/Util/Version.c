// Lean compiler output
// Module: Lake.Util.Version
// Imports: public import Lean.Data.Json public import Lake.Util.Date public import Init.Control.Do import Init.Data.String.TakeDrop import Lean.Data.Trie import Init.Data.String.Search import Init.Omega import Init.Data.String.Length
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
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_Lean_Data_Trie_empty___redArg();
lean_object* l_Lean_Data_Trie_insert___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Data_Trie_matchPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_String_Slice_beq(lean_object*, lean_object*);
lean_object* l_Lake_Date_toString(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Date_ofString_x3f(lean_object*);
lean_object* lean_string_slice_to_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lake_instReprDate_repr___redArg(lean_object*);
uint8_t l_Lake_instDecidableEqDate_decEq(lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t l_String_decLE(lean_object*, lean_object*);
uint8_t l_Lake_instOrdDate_ord(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_Util_Version_0__Lake_isWildVer(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_isWildVer___boxed(lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "invalid "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = " version: expected numeral, got '"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_none_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_wild_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_wild_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_nat_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_nat_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = " version: expected numeral or wildcard, got '"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f_nextUntilWhitespace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f_nextUntilWhitespace___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "invalid version: '-' suffix cannot be empty"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "unexpected characters at end of version: "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Version_0__Lake_runVerParse___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Version_0__Lake_runVerParse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_instInhabitedSemVerCore_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_instInhabitedSemVerCore_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedSemVerCore_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedSemVerCore_default = (const lean_object*)&l_Lake_instInhabitedSemVerCore_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedSemVerCore = (const lean_object*)&l_Lake_instInhabitedSemVerCore_default___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lake_instReprSemVerCore_repr_spec__0(lean_object*);
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__0_value;
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "major"};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__2_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__3_value;
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__4 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__4_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__3_value),((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lake_instReprSemVerCore_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__7;
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__8 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__8_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__9 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__9_value;
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "minor"};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__10 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__10_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__11 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__11_value;
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "patch"};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__12 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__12_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__13 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__13_value;
static const lean_string_object l_Lake_instReprSemVerCore_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__14 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lake_instReprSemVerCore_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__15;
static lean_once_cell_t l_Lake_instReprSemVerCore_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__16;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__17 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__17_value;
static const lean_ctor_object l_Lake_instReprSemVerCore_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__14_value)}};
static const lean_object* l_Lake_instReprSemVerCore_repr___redArg___closed__18 = (const lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__18_value;
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprSemVerCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprSemVerCore_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprSemVerCore___closed__0 = (const lean_object*)&l_Lake_instReprSemVerCore___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprSemVerCore = (const lean_object*)&l_Lake_instReprSemVerCore___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instDecidableEqSemVerCore_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqSemVerCore_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqSemVerCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqSemVerCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instOrdSemVerCore_ord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instOrdSemVerCore_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instOrdSemVerCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instOrdSemVerCore_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instOrdSemVerCore___closed__0 = (const lean_object*)&l_Lake_instOrdSemVerCore___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instOrdSemVerCore = (const lean_object*)&l_Lake_instOrdSemVerCore___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instLT;
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instLE;
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMin___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMin___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_SemVerCore_instMin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_instMin___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_SemVerCore_instMin___closed__0 = (const lean_object*)&l_Lake_SemVerCore_instMin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_SemVerCore_instMin = (const lean_object*)&l_Lake_SemVerCore_instMin___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMax___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMax___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_SemVerCore_instMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_instMax___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_SemVerCore_instMax___closed__0 = (const lean_object*)&l_Lake_SemVerCore_instMax___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_SemVerCore_instMax = (const lean_object*)&l_Lake_SemVerCore_instMax___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid version core: "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "incorrect number of components: got "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__1_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ", expected 3"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__2 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__2_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid patch version: expected numeral, got '"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid minor version: expected numeral, got '"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid major version: expected numeral, got '"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_SemVerCore_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_SemVerCore_parse___boxed(lean_object*);
static const lean_string_object l_Lake_SemVerCore_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_SemVerCore_toString___closed__0 = (const lean_object*)&l_Lake_SemVerCore_toString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_SemVerCore_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_SemVerCore_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_SemVerCore_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_SemVerCore_instToString___closed__0 = (const lean_object*)&l_Lake_SemVerCore_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_SemVerCore_instToString = (const lean_object*)&l_Lake_SemVerCore_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instToJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instToJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_SemVerCore_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_instToJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_SemVerCore_instToJson___closed__0 = (const lean_object*)&l_Lake_SemVerCore_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_SemVerCore_instToJson = (const lean_object*)&l_Lake_SemVerCore_instToJson___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_SemVerCore_instFromJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instFromJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_SemVerCore_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_instFromJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_SemVerCore_instFromJson___closed__0 = (const lean_object*)&l_Lake_SemVerCore_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_SemVerCore_instFromJson = (const lean_object*)&l_Lake_SemVerCore_instFromJson___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedStdVer_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instInhabitedSemVerCore_default___closed__0_value),((lean_object*)&l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1_value)}};
static const lean_object* l_Lake_instInhabitedStdVer_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedStdVer_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedStdVer_default = (const lean_object*)&l_Lake_instInhabitedStdVer_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedStdVer = (const lean_object*)&l_Lake_instInhabitedStdVer_default___closed__0_value;
static const lean_string_object l_Lake_instReprStdVer_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "toSemVerCore"};
static const lean_object* l_Lake_instReprStdVer_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lake_instReprStdVer_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprStdVer_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprStdVer_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprStdVer_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprStdVer_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__2_value),((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprStdVer_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lake_instReprStdVer_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprStdVer_repr___redArg___closed__4;
static const lean_string_object l_Lake_instReprStdVer_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "specialDescr"};
static const lean_object* l_Lake_instReprStdVer_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprStdVer_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprStdVer_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprStdVer_repr___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprStdVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprStdVer_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprStdVer___closed__0 = (const lean_object*)&l_Lake_instReprStdVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprStdVer = (const lean_object*)&l_Lake_instReprStdVer___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instDecidableEqStdVer_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqStdVer_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqStdVer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqStdVer___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_instCoeSemVerCore___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_instCoeSemVerCore___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_StdVer_instCoeSemVerCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_instCoeSemVerCore___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instCoeSemVerCore___closed__0 = (const lean_object*)&l_Lake_StdVer_instCoeSemVerCore___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instCoeSemVerCore = (const lean_object*)&l_Lake_StdVer_instCoeSemVerCore___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_StdVer_ofSemVerCore(lean_object*);
static const lean_closure_object l_Lake_StdVer_instCoeSemVerCore__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_ofSemVerCore, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instCoeSemVerCore__1___closed__0 = (const lean_object*)&l_Lake_StdVer_instCoeSemVerCore__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instCoeSemVerCore__1 = (const lean_object*)&l_Lake_StdVer_instCoeSemVerCore__1___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_StdVer_compare(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_compare___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_StdVer_instOrd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_compare___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instOrd___closed__0 = (const lean_object*)&l_Lake_StdVer_instOrd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instOrd = (const lean_object*)&l_Lake_StdVer_instOrd___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_StdVer_instLT;
LEAN_EXPORT lean_object* l_Lake_StdVer_instLE;
LEAN_EXPORT lean_object* l_Lake_StdVer_instMin___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_instMin___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_StdVer_instMin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_instMin___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instMin___closed__0 = (const lean_object*)&l_Lake_StdVer_instMin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instMin = (const lean_object*)&l_Lake_StdVer_instMin___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_StdVer_instMax___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_instMax___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_StdVer_instMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_instMax___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instMax___closed__0 = (const lean_object*)&l_Lake_StdVer_instMax___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instMax = (const lean_object*)&l_Lake_StdVer_instMax___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_StdVer_parseM(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_StdVer_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_parse___boxed(lean_object*);
static const lean_string_object l_Lake_StdVer_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lake_StdVer_toString___closed__0 = (const lean_object*)&l_Lake_StdVer_toString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_StdVer_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_StdVer_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instToString___closed__0 = (const lean_object*)&l_Lake_StdVer_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instToString = (const lean_object*)&l_Lake_StdVer_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_StdVer_instToJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_instToJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_StdVer_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_instToJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instToJson___closed__0 = (const lean_object*)&l_Lake_StdVer_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instToJson = (const lean_object*)&l_Lake_StdVer_instToJson___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_StdVer_instFromJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_StdVer_instFromJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_StdVer_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_instFromJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_StdVer_instFromJson___closed__0 = (const lean_object*)&l_Lake_StdVer_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_StdVer_instFromJson = (const lean_object*)&l_Lake_StdVer_instFromJson___closed__0_value;
static const lean_string_object l_Lake_toolchainFileName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "lean-toolchain"};
static const lean_object* l_Lake_toolchainFileName___closed__0 = (const lean_object*)&l_Lake_toolchainFileName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_toolchainFileName = (const lean_object*)&l_Lake_toolchainFileName___closed__0_value;
static const lean_string_object l_Lake_ToolchainVer_defaultOrigin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "leanprover/lean4"};
static const lean_object* l_Lake_ToolchainVer_defaultOrigin___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_defaultOrigin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_defaultOrigin = (const lean_object*)&l_Lake_ToolchainVer_defaultOrigin___closed__0_value;
static const lean_string_object l_Lake_ToolchainVer_prOrigin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "leanprover/lean4-pr-releases"};
static const lean_object* l_Lake_ToolchainVer_prOrigin___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_prOrigin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_prOrigin = (const lean_object*)&l_Lake_ToolchainVer_prOrigin___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_ToolchainVer_release___override___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "leanprover/lean4:v"};
static const lean_object* l_Lake_ToolchainVer_release___override___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_release___override___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release___override(lean_object*);
static const lean_string_object l_Lake_ToolchainVer_nightly___override___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "leanprover/lean4:nightly-"};
static const lean_object* l_Lake_ToolchainVer_nightly___override___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_nightly___override___closed__0_value;
static const lean_string_object l_Lake_ToolchainVer_nightly___override___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "-rev"};
static const lean_object* l_Lake_ToolchainVer_nightly___override___closed__1 = (const lean_object*)&l_Lake_ToolchainVer_nightly___override___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly___override(lean_object*, lean_object*);
static const lean_string_object l_Lake_ToolchainVer_pr___override___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "leanprover/lean4-pr-releases:pr-release-"};
static const lean_object* l_Lake_ToolchainVer_pr___override___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_pr___override___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr___override(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other___override(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_toString___override(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_toString___override___boxed(lean_object*);
static const lean_string_object l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprToolchainVer_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lake.ToolchainVer.release"};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__0 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__1 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__1_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__2 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__2_value;
static lean_once_cell_t l_Lake_instReprToolchainVer_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprToolchainVer_repr___closed__3;
static lean_once_cell_t l_Lake_instReprToolchainVer_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprToolchainVer_repr___closed__4;
static const lean_string_object l_Lake_instReprToolchainVer_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lake.ToolchainVer.nightly"};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__5 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__5_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__5_value)}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__6 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__6_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__7 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__7_value;
static const lean_string_object l_Lake_instReprToolchainVer_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ToolchainVer.pr"};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__8 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__8_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__8_value)}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__9 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__9_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__10 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__10_value;
static const lean_string_object l_Lake_instReprToolchainVer_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lake.ToolchainVer.other"};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__11 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__11_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__11_value)}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__12 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__12_value;
static const lean_ctor_object l_Lake_instReprToolchainVer_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprToolchainVer_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprToolchainVer_repr___closed__13 = (const lean_object*)&l_Lake_instReprToolchainVer_repr___closed__13_value;
LEAN_EXPORT lean_object* l_Lake_instReprToolchainVer_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprToolchainVer_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprToolchainVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprToolchainVer_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprToolchainVer___closed__0 = (const lean_object*)&l_Lake_instReprToolchainVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprToolchainVer = (const lean_object*)&l_Lake_instReprToolchainVer___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instDecidableEqToolchainVer_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqToolchainVer_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqToolchainVer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqToolchainVer___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instCoeLeanVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_release___override, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ToolchainVer_instCoeLeanVer___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_instCoeLeanVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_instCoeLeanVer = (const lean_object*)&l_Lake_ToolchainVer_instCoeLeanVer___closed__0_value;
static const lean_string_object l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "nightly-"};
static const lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg___closed__0 = (const lean_object*)&l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "pr-release-"};
static const lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg___closed__0 = (const lean_object*)&l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_ToolchainVer_ofString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "-nightly"};
static const lean_object* l_Lake_ToolchainVer_ofString___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_ofString___closed__0_value;
static const lean_string_object l_Lake_ToolchainVer_ofString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "v"};
static const lean_object* l_Lake_ToolchainVer_ofString___closed__1 = (const lean_object*)&l_Lake_ToolchainVer_ofString___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofString(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_ToolchainVer_ofFile_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofFile_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_ToolchainVer_ofDir_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofDir_x3f___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_toString___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ToolchainVer_instToString___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_instToString = (const lean_object*)&l_Lake_ToolchainVer_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_instToJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ToolchainVer_instToJson___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_instToJson = (const lean_object*)&l_Lake_ToolchainVer_instToJson___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ToolchainVer_instFromJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instFromJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_instFromJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ToolchainVer_instFromJson___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_instFromJson = (const lean_object*)&l_Lake_ToolchainVer_instFromJson___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_blt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_blt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instLT;
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_decLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_decLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_ble(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ble___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instLE;
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_decLe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_decLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_normalizeToolchain(lean_object*);
static const lean_closure_object l_Lake_instDecodeVersionSemVerCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instDecodeVersionSemVerCore___closed__0 = (const lean_object*)&l_Lake_instDecodeVersionSemVerCore___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instDecodeVersionSemVerCore = (const lean_object*)&l_Lake_instDecodeVersionSemVerCore___closed__0_value;
static const lean_closure_object l_Lake_instDecodeVersionStdVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instDecodeVersionStdVer___closed__0 = (const lean_object*)&l_Lake_instDecodeVersionStdVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instDecodeVersionStdVer = (const lean_object*)&l_Lake_instDecodeVersionStdVer___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instDecodeVersionToolchainVer___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecodeVersionToolchainVer___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_instDecodeVersionToolchainVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instDecodeVersionToolchainVer___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instDecodeVersionToolchainVer___closed__0 = (const lean_object*)&l_Lake_instDecodeVersionToolchainVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instDecodeVersionToolchainVer = (const lean_object*)&l_Lake_instDecodeVersionToolchainVer___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprComparatorOp_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ComparatorOp.lt"};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__0 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprComparatorOp_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprComparatorOp_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__1 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__1_value;
static const lean_string_object l_Lake_instReprComparatorOp_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ComparatorOp.le"};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__2 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__2_value;
static const lean_ctor_object l_Lake_instReprComparatorOp_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprComparatorOp_repr___closed__2_value)}};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__3 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__3_value;
static const lean_string_object l_Lake_instReprComparatorOp_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ComparatorOp.gt"};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__4 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprComparatorOp_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprComparatorOp_repr___closed__4_value)}};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__5 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__5_value;
static const lean_string_object l_Lake_instReprComparatorOp_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ComparatorOp.ge"};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__6 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__6_value;
static const lean_ctor_object l_Lake_instReprComparatorOp_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprComparatorOp_repr___closed__6_value)}};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__7 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__7_value;
static const lean_string_object l_Lake_instReprComparatorOp_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ComparatorOp.eq"};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__8 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__8_value;
static const lean_ctor_object l_Lake_instReprComparatorOp_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprComparatorOp_repr___closed__8_value)}};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__9 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__9_value;
static const lean_string_object l_Lake_instReprComparatorOp_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.ComparatorOp.ne"};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__10 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__10_value;
static const lean_ctor_object l_Lake_instReprComparatorOp_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprComparatorOp_repr___closed__10_value)}};
static const lean_object* l_Lake_instReprComparatorOp_repr___closed__11 = (const lean_object*)&l_Lake_instReprComparatorOp_repr___closed__11_value;
LEAN_EXPORT lean_object* l_Lake_instReprComparatorOp_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprComparatorOp_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprComparatorOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprComparatorOp_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprComparatorOp___closed__0 = (const lean_object*)&l_Lake_instReprComparatorOp___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprComparatorOp = (const lean_object*)&l_Lake_instReprComparatorOp___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instInhabitedComparatorOp_default;
LEAN_EXPORT uint8_t l_Lake_instInhabitedComparatorOp;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "≠"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "!="};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__1_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "≥"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ">="};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__4 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__4_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ">"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "≤"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "<="};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__7 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__7_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8_value;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17;
static lean_once_cell_t l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "(internal) comparison operator parse produced invalid position"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "expected comparison operator"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ofString_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_toString(uint8_t);
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_ComparatorOp_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ComparatorOp_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ComparatorOp_instToString___closed__0 = (const lean_object*)&l_Lake_ComparatorOp_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ComparatorOp_instToString = (const lean_object*)&l_Lake_ComparatorOp_instToString___closed__0_value;
static const lean_string_object l_Lake_instReprVerComparator_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ver"};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lake_instReprVerComparator_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprVerComparator_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprVerComparator_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__2_value),((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lake_instReprVerComparator_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__4;
static const lean_string_object l_Lake_instReprVerComparator_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "op"};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprVerComparator_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lake_instReprVerComparator_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__7;
static const lean_string_object l_Lake_instReprVerComparator_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "includeSuffixes"};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__8 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lake_instReprVerComparator_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__8_value)}};
static const lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__9 = (const lean_object*)&l_Lake_instReprVerComparator_repr___redArg___closed__9_value;
static lean_once_cell_t l_Lake_instReprVerComparator_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerComparator_repr___redArg___closed__10;
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprVerComparator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprVerComparator_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprVerComparator___closed__0 = (const lean_object*)&l_Lake_instReprVerComparator___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprVerComparator = (const lean_object*)&l_Lake_instReprVerComparator___closed__0_value;
static const lean_ctor_object l_Lake_VerComparator_wild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instInhabitedSemVerCore_default___closed__0_value),((lean_object*)&l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1_value)}};
static const lean_object* l_Lake_VerComparator_wild___closed__0 = (const lean_object*)&l_Lake_VerComparator_wild___closed__0_value;
static const lean_ctor_object l_Lake_VerComparator_wild___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_VerComparator_wild___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_VerComparator_wild___closed__1 = (const lean_object*)&l_Lake_VerComparator_wild___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_VerComparator_wild = (const lean_object*)&l_Lake_VerComparator_wild___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_VerComparator_instInhabited = (const lean_object*)&l_Lake_VerComparator_wild___closed__1_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "invalid comparison: expected version after `"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_VerComparator_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerComparator_parse___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_VerComparator_test(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerComparator_test___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerComparator_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerComparator_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_VerComparator_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_VerComparator_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_VerComparator_instToString___closed__0 = (const lean_object*)&l_Lake_VerComparator_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_VerComparator_instToString = (const lean_object*)&l_Lake_VerComparator_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__2 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__2_value;
static lean_once_cell_t l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5_value;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__2_value)}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6_value;
static const lean_string_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__7_value)}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lake_instReprVerRange_repr_spec__0(lean_object*);
static const lean_string_object l_Lake_instReprVerRange_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toString"};
static const lean_object* l_Lake_instReprVerRange_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lake_instReprVerRange_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprVerRange_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprVerRange_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprVerRange_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprVerRange_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__2_value),((lean_object*)&l_Lake_instReprSemVerCore_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprVerRange_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lake_instReprVerRange_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerRange_repr___redArg___closed__4;
static const lean_string_object l_Lake_instReprVerRange_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "clauses"};
static const lean_object* l_Lake_instReprVerRange_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprVerRange_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprVerRange_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprVerRange_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lake_instReprVerRange_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerRange_repr___redArg___closed__7;
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprVerRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprVerRange_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprVerRange___closed__0 = (const lean_object*)&l_Lake_instReprVerRange___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprVerRange = (const lean_object*)&l_Lake_instReprVerRange___closed__0_value;
static const lean_array_object l_Lake_instInhabitedVerRange_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_instInhabitedVerRange_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedVerRange_default___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedVerRange_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1_value),((lean_object*)&l_Lake_instInhabitedVerRange_default___closed__0_value)}};
static const lean_object* l_Lake_instInhabitedVerRange_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedVerRange_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedVerRange_default = (const lean_object*)&l_Lake_instInhabitedVerRange_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedVerRange = (const lean_object*)&l_Lake_instInhabitedVerRange_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_VerRange_instToString___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerRange_instToString___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_VerRange_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_VerRange_instToString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_VerRange_instToString___closed__0 = (const lean_object*)&l_Lake_VerRange_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_VerRange_instToString = (const lean_object*)&l_Lake_VerRange_instToString___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<empty>"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___boxed(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " || "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerRange_ofClauses(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_appendRange(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "invalid tilde range: incorrect number of components: got "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ", expected 1-3"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "invalid caret range: incorrect number of components: got "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "invalid caret range: `^0.0.0` is degenerate; use `=0.0.0` instead"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 183, .m_capacity = 183, .m_length = 180, .m_data = "invalid version range: bare versions are not supported; if you want to pin a specific version, use '=' before the full version; otherwise, use '≥' to support it and future versions"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "invalid patch version: components after a wildcard must be wildcards"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__1_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "invalid minor version: components after a wildcard must be wildcards"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__2 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__2_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "invalid wildcard range: incorrect number of components: got "};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__3 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__3_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "invalid wildcard range: wildcard versions do not support suffixes"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__4 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expected version range"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "expected '|' after first '|'"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1_value;
static const lean_array_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__2 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__2_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "invalid tilde range: expected version after `~`"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__3 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__3_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "invalid caret range: expected version after `^`"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__4 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_VerRange_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerRange_parse___boxed(lean_object*);
static const lean_closure_object l_Lake_VerRange_instDecodeVersion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_VerRange_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_VerRange_instDecodeVersion___closed__0 = (const lean_object*)&l_Lake_VerRange_instDecodeVersion___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_VerRange_instDecodeVersion = (const lean_object*)&l_Lake_VerRange_instDecodeVersion___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_VerRange_test(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_VerRange_test___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(lean_object* v_s_1_, lean_object* v_cs_2_, lean_object* v_iniPos_3_, lean_object* v_p_4_){
_start:
{
lean_object* v___x_8_; uint8_t v_decide_9_; 
v___x_8_ = lean_string_utf8_byte_size(v_s_1_);
v_decide_9_ = lean_nat_dec_eq(v_p_4_, v___x_8_);
if (v_decide_9_ == 0)
{
uint32_t v_c_10_; uint32_t v___x_27_; uint8_t v___x_28_; 
v_c_10_ = lean_string_utf8_get_fast(v_s_1_, v_p_4_);
v___x_27_ = 46;
v___x_28_ = lean_uint32_dec_eq(v_c_10_, v___x_27_);
if (v___x_28_ == 0)
{
uint32_t v___x_29_; uint8_t v___x_30_; 
v___x_29_ = 65;
v___x_30_ = lean_uint32_dec_le(v___x_29_, v_c_10_);
if (v___x_30_ == 0)
{
goto v___jp_22_;
}
else
{
uint32_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 90;
v___x_32_ = lean_uint32_dec_le(v_c_10_, v___x_31_);
if (v___x_32_ == 0)
{
goto v___jp_22_;
}
else
{
goto v___jp_5_;
}
}
}
else
{
lean_object* v_c_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
lean_inc(v_p_4_);
lean_inc_ref(v_s_1_);
v_c_33_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_c_33_, 0, v_s_1_);
lean_ctor_set(v_c_33_, 1, v_iniPos_3_);
lean_ctor_set(v_c_33_, 2, v_p_4_);
v___x_34_ = lean_array_push(v_cs_2_, v_c_33_);
v___x_35_ = lean_string_utf8_next_fast(v_s_1_, v_p_4_);
lean_dec(v_p_4_);
v_cs_2_ = v___x_34_;
v_iniPos_3_ = v___x_35_;
v_p_4_ = v___x_35_;
goto _start;
}
v___jp_11_:
{
uint32_t v___x_12_; uint8_t v___x_13_; 
v___x_12_ = 42;
v___x_13_ = lean_uint32_dec_eq(v_c_10_, v___x_12_);
if (v___x_13_ == 0)
{
lean_object* v_c_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
lean_inc(v_p_4_);
v_c_14_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_c_14_, 0, v_s_1_);
lean_ctor_set(v_c_14_, 1, v_iniPos_3_);
lean_ctor_set(v_c_14_, 2, v_p_4_);
v___x_15_ = lean_array_push(v_cs_2_, v_c_14_);
v___x_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v_p_4_);
return v___x_16_;
}
else
{
goto v___jp_5_;
}
}
v___jp_17_:
{
uint32_t v___x_18_; uint8_t v___x_19_; 
v___x_18_ = 48;
v___x_19_ = lean_uint32_dec_le(v___x_18_, v_c_10_);
if (v___x_19_ == 0)
{
goto v___jp_11_;
}
else
{
uint32_t v___x_20_; uint8_t v___x_21_; 
v___x_20_ = 57;
v___x_21_ = lean_uint32_dec_le(v_c_10_, v___x_20_);
if (v___x_21_ == 0)
{
goto v___jp_11_;
}
else
{
goto v___jp_5_;
}
}
}
v___jp_22_:
{
uint32_t v___x_23_; uint8_t v___x_24_; 
v___x_23_ = 97;
v___x_24_ = lean_uint32_dec_le(v___x_23_, v_c_10_);
if (v___x_24_ == 0)
{
goto v___jp_17_;
}
else
{
uint32_t v___x_25_; uint8_t v___x_26_; 
v___x_25_ = 122;
v___x_26_ = lean_uint32_dec_le(v_c_10_, v___x_25_);
if (v___x_26_ == 0)
{
goto v___jp_17_;
}
else
{
goto v___jp_5_;
}
}
}
}
else
{
lean_object* v_c_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
lean_inc(v_p_4_);
v_c_37_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_c_37_, 0, v_s_1_);
lean_ctor_set(v_c_37_, 1, v_iniPos_3_);
lean_ctor_set(v_c_37_, 2, v_p_4_);
v___x_38_ = lean_array_push(v_cs_2_, v_c_37_);
v___x_39_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_ctor_set(v___x_39_, 1, v_p_4_);
return v___x_39_;
}
v___jp_5_:
{
lean_object* v___x_6_; 
v___x_6_ = lean_string_utf8_next_fast(v_s_1_, v_p_4_);
lean_dec(v_p_4_);
v_p_4_ = v___x_6_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents_go(lean_object* v_s_40_, lean_object* v_cs_41_, lean_object* v_iniPos_42_, lean_object* v_p_43_, lean_object* v_iniPos__le_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_40_, v_cs_41_, v_iniPos_42_, v_p_43_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponents(lean_object* v_s_48_, lean_object* v_p_49_){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_p_49_);
v___x_51_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_48_, v___x_50_, v_p_49_, v_p_49_);
return v___x_51_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Util_Version_0__Lake_isWildVer(lean_object* v_s_52_){
_start:
{
lean_object* v_str_53_; lean_object* v_startInclusive_54_; lean_object* v_endExclusive_55_; lean_object* v_p_56_; lean_object* v___x_57_; uint8_t v_decide_58_; 
v_str_53_ = lean_ctor_get(v_s_52_, 0);
v_startInclusive_54_ = lean_ctor_get(v_s_52_, 1);
v_endExclusive_55_ = lean_ctor_get(v_s_52_, 2);
v_p_56_ = lean_unsigned_to_nat(0u);
v___x_57_ = lean_nat_sub(v_endExclusive_55_, v_startInclusive_54_);
v_decide_58_ = lean_nat_dec_eq(v_p_56_, v___x_57_);
if (v_decide_58_ == 0)
{
lean_object* v___x_59_; lean_object* v___x_60_; uint8_t v_decide_61_; 
v___x_59_ = lean_string_utf8_next_fast(v_str_53_, v_startInclusive_54_);
v___x_60_ = lean_nat_sub(v___x_59_, v_startInclusive_54_);
v_decide_61_ = lean_nat_dec_eq(v___x_60_, v___x_57_);
lean_dec(v___x_57_);
lean_dec(v___x_60_);
if (v_decide_61_ == 0)
{
return v_decide_61_;
}
else
{
uint32_t v_c_62_; uint32_t v___x_63_; uint8_t v___x_64_; 
v_c_62_ = lean_string_utf8_get_fast(v_str_53_, v_startInclusive_54_);
v___x_63_ = 120;
v___x_64_ = lean_uint32_dec_eq(v_c_62_, v___x_63_);
if (v___x_64_ == 0)
{
uint32_t v___x_65_; uint8_t v___x_66_; 
v___x_65_ = 88;
v___x_66_ = lean_uint32_dec_eq(v_c_62_, v___x_65_);
if (v___x_66_ == 0)
{
uint32_t v___x_67_; uint8_t v___x_68_; 
v___x_67_ = 42;
v___x_68_ = lean_uint32_dec_eq(v_c_62_, v___x_67_);
return v___x_68_;
}
else
{
return v_decide_61_;
}
}
else
{
return v_decide_61_;
}
}
}
else
{
uint8_t v___x_69_; 
lean_dec(v___x_57_);
v___x_69_ = 0;
return v___x_69_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_isWildVer___boxed(lean_object* v_s_70_){
_start:
{
uint8_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l___private_Lake_Util_Version_0__Lake_isWildVer(v_s_70_);
lean_dec_ref(v_s_70_);
v_r_72_ = lean_box(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg(lean_object* v_what_76_, lean_object* v_s_77_, lean_object* v_a_78_){
_start:
{
lean_object* v___x_79_; 
lean_inc_ref(v_s_77_);
v___x_79_ = lean_string_slice_to_nat(v_s_77_);
if (lean_obj_tag(v___x_79_) == 1)
{
lean_object* v_val_80_; lean_object* v___x_81_; 
lean_dec_ref(v_s_77_);
v_val_80_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_val_80_);
lean_dec_ref_known(v___x_79_, 1);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v_val_80_);
lean_ctor_set(v___x_81_, 1, v_a_78_);
return v___x_81_;
}
else
{
lean_object* v_str_82_; lean_object* v_startInclusive_83_; lean_object* v_endExclusive_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
lean_dec(v___x_79_);
v_str_82_ = lean_ctor_get(v_s_77_, 0);
lean_inc_ref(v_str_82_);
v_startInclusive_83_ = lean_ctor_get(v_s_77_, 1);
lean_inc(v_startInclusive_83_);
v_endExclusive_84_ = lean_ctor_get(v_s_77_, 2);
lean_inc(v_endExclusive_84_);
lean_dec_ref(v_s_77_);
v___x_85_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__0));
v___x_86_ = lean_string_append(v___x_85_, v_what_76_);
v___x_87_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__1));
v___x_88_ = lean_string_append(v___x_86_, v___x_87_);
v___x_89_ = lean_string_utf8_extract_fast(v_str_82_, v_startInclusive_83_, v_endExclusive_84_);
lean_dec(v_endExclusive_84_);
lean_dec(v_startInclusive_83_);
lean_dec_ref(v_str_82_);
v___x_90_ = lean_string_append(v___x_88_, v___x_89_);
lean_dec_ref(v___x_89_);
v___x_91_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_92_ = lean_string_append(v___x_90_, v___x_91_);
v___x_93_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v_a_78_);
return v___x_93_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___boxed(lean_object* v_what_94_, lean_object* v_s_95_, lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg(v_what_94_, v_s_95_, v_a_96_);
lean_dec_ref(v_what_94_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat(lean_object* v_00_u03c3_98_, lean_object* v_what_99_, lean_object* v_s_100_, lean_object* v_a_101_){
_start:
{
lean_object* v___x_102_; 
lean_inc_ref(v_s_100_);
v___x_102_ = lean_string_slice_to_nat(v_s_100_);
if (lean_obj_tag(v___x_102_) == 1)
{
lean_object* v_val_103_; lean_object* v___x_104_; 
lean_dec_ref(v_s_100_);
v_val_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_val_103_);
lean_dec_ref_known(v___x_102_, 1);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v_val_103_);
lean_ctor_set(v___x_104_, 1, v_a_101_);
return v___x_104_;
}
else
{
lean_object* v_str_105_; lean_object* v_startInclusive_106_; lean_object* v_endExclusive_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
lean_dec(v___x_102_);
v_str_105_ = lean_ctor_get(v_s_100_, 0);
lean_inc_ref(v_str_105_);
v_startInclusive_106_ = lean_ctor_get(v_s_100_, 1);
lean_inc(v_startInclusive_106_);
v_endExclusive_107_ = lean_ctor_get(v_s_100_, 2);
lean_inc(v_endExclusive_107_);
lean_dec_ref(v_s_100_);
v___x_108_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__0));
v___x_109_ = lean_string_append(v___x_108_, v_what_99_);
v___x_110_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__1));
v___x_111_ = lean_string_append(v___x_109_, v___x_110_);
v___x_112_ = lean_string_utf8_extract_fast(v_str_105_, v_startInclusive_106_, v_endExclusive_107_);
lean_dec(v_endExclusive_107_);
lean_dec(v_startInclusive_106_);
lean_dec_ref(v_str_105_);
v___x_113_ = lean_string_append(v___x_111_, v___x_112_);
lean_dec_ref(v___x_112_);
v___x_114_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_115_ = lean_string_append(v___x_113_, v___x_114_);
v___x_116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
lean_ctor_set(v___x_116_, 1, v_a_101_);
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerNat___boxed(lean_object* v_00_u03c3_117_, lean_object* v_what_118_, lean_object* v_s_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l___private_Lake_Util_Version_0__Lake_parseVerNat(v_00_u03c3_117_, v_what_118_, v_s_119_, v_a_120_);
lean_dec_ref(v_what_118_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorIdx___impl(lean_object* v_x_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = lean_obj_tag_nat(v_x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorIdx___impl___boxed(lean_object* v_x_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorIdx___impl(v_x_124_);
lean_dec(v_x_124_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(lean_object* v_t_126_, lean_object* v_k_127_){
_start:
{
if (lean_obj_tag(v_t_126_) == 2)
{
lean_object* v_n_128_; lean_object* v___x_129_; 
v_n_128_ = lean_ctor_get(v_t_126_, 0);
lean_inc(v_n_128_);
lean_dec_ref_known(v_t_126_, 1);
v___x_129_ = lean_apply_1(v_k_127_, v_n_128_);
return v___x_129_;
}
else
{
lean_dec(v_t_126_);
return v_k_127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim(lean_object* v_motive_130_, lean_object* v_ctorIdx_131_, lean_object* v_t_132_, lean_object* v_h_133_, lean_object* v_k_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_132_, v_k_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___boxed(lean_object* v_motive_136_, lean_object* v_ctorIdx_137_, lean_object* v_t_138_, lean_object* v_h_139_, lean_object* v_k_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim(v_motive_136_, v_ctorIdx_137_, v_t_138_, v_h_139_, v_k_140_);
lean_dec(v_ctorIdx_137_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_none_elim___redArg(lean_object* v_t_142_, lean_object* v_none_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_142_, v_none_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_none_elim(lean_object* v_motive_145_, lean_object* v_t_146_, lean_object* v_h_147_, lean_object* v_none_148_){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_146_, v_none_148_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_wild_elim___redArg(lean_object* v_t_150_, lean_object* v_wild_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_150_, v_wild_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_wild_elim(lean_object* v_motive_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_wild_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_154_, v_wild_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_nat_elim___redArg(lean_object* v_t_158_, lean_object* v_nat_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_158_, v_nat_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComponent_nat_elim(lean_object* v_motive_161_, lean_object* v_t_162_, lean_object* v_h_163_, lean_object* v_nat_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l___private_Lake_Util_Version_0__Lake_VerComponent_ctorElim___redArg(v_t_162_, v_nat_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(lean_object* v_what_167_, lean_object* v_s_x3f_168_, lean_object* v_a_169_){
_start:
{
if (lean_obj_tag(v_s_x3f_168_) == 1)
{
lean_object* v_val_170_; uint8_t v___x_171_; 
v_val_170_ = lean_ctor_get(v_s_x3f_168_, 0);
lean_inc(v_val_170_);
lean_dec_ref_known(v_s_x3f_168_, 1);
v___x_171_ = l___private_Lake_Util_Version_0__Lake_isWildVer(v_val_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; 
lean_inc(v_val_170_);
v___x_172_ = lean_string_slice_to_nat(v_val_170_);
if (lean_obj_tag(v___x_172_) == 1)
{
lean_object* v_val_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_181_; 
lean_dec(v_val_170_);
v_val_173_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_181_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_181_ == 0)
{
v___x_175_ = v___x_172_;
v_isShared_176_ = v_isSharedCheck_181_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_val_173_);
lean_dec(v___x_172_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_181_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_178_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set_tag(v___x_175_, 2);
v___x_178_ = v___x_175_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v_val_173_);
v___x_178_ = v_reuseFailAlloc_180_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_179_; 
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v_a_169_);
return v___x_179_;
}
}
}
else
{
lean_object* v_str_182_; lean_object* v_startInclusive_183_; lean_object* v_endExclusive_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
lean_dec(v___x_172_);
v_str_182_ = lean_ctor_get(v_val_170_, 0);
lean_inc_ref(v_str_182_);
v_startInclusive_183_ = lean_ctor_get(v_val_170_, 1);
lean_inc(v_startInclusive_183_);
v_endExclusive_184_ = lean_ctor_get(v_val_170_, 2);
lean_inc(v_endExclusive_184_);
lean_dec(v_val_170_);
v___x_185_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__0));
v___x_186_ = lean_string_append(v___x_185_, v_what_167_);
v___x_187_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg___closed__0));
v___x_188_ = lean_string_append(v___x_186_, v___x_187_);
v___x_189_ = lean_string_utf8_extract_fast(v_str_182_, v_startInclusive_183_, v_endExclusive_184_);
lean_dec(v_endExclusive_184_);
lean_dec(v_startInclusive_183_);
lean_dec_ref(v_str_182_);
v___x_190_ = lean_string_append(v___x_188_, v___x_189_);
lean_dec_ref(v___x_189_);
v___x_191_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_192_ = lean_string_append(v___x_190_, v___x_191_);
v___x_193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
lean_ctor_set(v___x_193_, 1, v_a_169_);
return v___x_193_;
}
}
else
{
lean_object* v___x_194_; lean_object* v___x_195_; 
lean_dec(v_val_170_);
v___x_194_ = lean_box(1);
v___x_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
lean_ctor_set(v___x_195_, 1, v_a_169_);
return v___x_195_;
}
}
else
{
lean_object* v___x_196_; lean_object* v___x_197_; 
lean_dec(v_s_x3f_168_);
v___x_196_ = lean_box(0);
v___x_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
lean_ctor_set(v___x_197_, 1, v_a_169_);
return v___x_197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg___boxed(lean_object* v_what_198_, lean_object* v_s_x3f_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v_what_198_, v_s_x3f_199_, v_a_200_);
lean_dec_ref(v_what_198_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent(lean_object* v_00_u03c3_202_, lean_object* v_what_203_, lean_object* v_s_x3f_204_, lean_object* v_a_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v_what_203_, v_s_x3f_204_, v_a_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseVerComponent___boxed(lean_object* v_00_u03c3_207_, lean_object* v_what_208_, lean_object* v_s_x3f_209_, lean_object* v_a_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent(v_00_u03c3_207_, v_what_208_, v_s_x3f_209_, v_a_210_);
lean_dec_ref(v_what_208_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f_nextUntilWhitespace(lean_object* v_s_212_, lean_object* v_p_213_){
_start:
{
lean_object* v___x_214_; uint8_t v_decide_215_; 
v___x_214_ = lean_string_utf8_byte_size(v_s_212_);
v_decide_215_ = lean_nat_dec_eq(v_p_213_, v___x_214_);
if (v_decide_215_ == 0)
{
uint32_t v___x_216_; uint32_t v___x_217_; uint8_t v___x_218_; 
v___x_216_ = lean_string_utf8_get_fast(v_s_212_, v_p_213_);
v___x_217_ = 32;
v___x_218_ = lean_uint32_dec_eq(v___x_216_, v___x_217_);
if (v___x_218_ == 0)
{
uint32_t v___x_219_; uint8_t v___x_220_; 
v___x_219_ = 9;
v___x_220_ = lean_uint32_dec_eq(v___x_216_, v___x_219_);
if (v___x_220_ == 0)
{
uint32_t v___x_221_; uint8_t v___x_222_; 
v___x_221_ = 13;
v___x_222_ = lean_uint32_dec_eq(v___x_216_, v___x_221_);
if (v___x_222_ == 0)
{
uint32_t v___x_223_; uint8_t v___x_224_; 
v___x_223_ = 10;
v___x_224_ = lean_uint32_dec_eq(v___x_216_, v___x_223_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; 
v___x_225_ = lean_string_utf8_next_fast(v_s_212_, v_p_213_);
lean_dec(v_p_213_);
v_p_213_ = v___x_225_;
goto _start;
}
else
{
return v_p_213_;
}
}
else
{
return v_p_213_;
}
}
else
{
return v_p_213_;
}
}
else
{
return v_p_213_;
}
}
else
{
return v_p_213_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f_nextUntilWhitespace___boxed(lean_object* v_s_227_, lean_object* v_p_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f_nextUntilWhitespace(v_s_227_, v_p_228_);
lean_dec_ref(v_s_227_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f(lean_object* v_s_230_, lean_object* v_a_231_){
_start:
{
lean_object* v___x_232_; uint8_t v_decide_233_; 
v___x_232_ = lean_string_utf8_byte_size(v_s_230_);
v_decide_233_ = lean_nat_dec_eq(v_a_231_, v___x_232_);
if (v_decide_233_ == 0)
{
uint32_t v___x_234_; uint32_t v___x_235_; uint8_t v___x_236_; 
v___x_234_ = lean_string_utf8_get_fast(v_s_230_, v_a_231_);
v___x_235_ = 45;
v___x_236_ = lean_uint32_dec_eq(v___x_234_, v___x_235_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = lean_box(0);
v___x_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v_a_231_);
return v___x_238_;
}
else
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_239_ = lean_string_utf8_next_fast(v_s_230_, v_a_231_);
lean_dec(v_a_231_);
v___x_240_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f_nextUntilWhitespace(v_s_230_, v___x_239_);
v___x_241_ = lean_string_utf8_extract_fast(v_s_230_, v___x_239_, v___x_240_);
v___x_242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
v___x_243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
lean_ctor_set(v___x_243_, 1, v___x_240_);
return v___x_243_;
}
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = lean_box(0);
v___x_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v_a_231_);
return v___x_245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f___boxed(lean_object* v_s_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f(v_s_246_, v_a_247_);
lean_dec_ref(v_s_246_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(lean_object* v_s_251_, lean_object* v_a_252_){
_start:
{
lean_object* v___x_253_; lean_object* v_a_254_; 
v___x_253_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f(v_s_251_, v_a_252_);
v_a_254_ = lean_ctor_get(v___x_253_, 0);
if (lean_obj_tag(v_a_254_) == 1)
{
lean_object* v_a_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_270_; 
lean_inc_ref(v_a_254_);
v_a_255_ = lean_ctor_get(v___x_253_, 1);
v_isSharedCheck_270_ = !lean_is_exclusive(v___x_253_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; 
v_unused_271_ = lean_ctor_get(v___x_253_, 0);
lean_dec(v_unused_271_);
v___x_257_ = v___x_253_;
v_isShared_258_ = v_isSharedCheck_270_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_a_255_);
lean_dec(v___x_253_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_270_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v_val_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v_val_259_ = lean_ctor_get(v_a_254_, 0);
lean_inc(v_val_259_);
lean_dec_ref_known(v_a_254_, 1);
v___x_260_ = lean_string_utf8_byte_size(v_val_259_);
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = lean_nat_dec_eq(v___x_260_, v___x_261_);
if (v___x_262_ == 0)
{
lean_object* v___x_264_; 
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 0, v_val_259_);
v___x_264_ = v___x_257_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_val_259_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_a_255_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
else
{
lean_object* v___x_266_; lean_object* v___x_268_; 
lean_dec(v_val_259_);
v___x_266_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__0));
if (v_isShared_258_ == 0)
{
lean_ctor_set_tag(v___x_257_, 1);
lean_ctor_set(v___x_257_, 0, v___x_266_);
v___x_268_ = v___x_257_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_a_255_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
return v___x_268_;
}
}
}
}
else
{
lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_280_; 
v_a_272_ = lean_ctor_get(v___x_253_, 1);
v_isSharedCheck_280_ = !lean_is_exclusive(v___x_253_);
if (v_isSharedCheck_280_ == 0)
{
lean_object* v_unused_281_; 
v_unused_281_ = lean_ctor_get(v___x_253_, 0);
lean_dec(v_unused_281_);
v___x_274_ = v___x_253_;
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_253_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_278_; 
v___x_276_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 0, v___x_276_);
v___x_278_ = v___x_274_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_a_272_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___boxed(lean_object* v_s_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_282_, v_a_283_);
lean_dec_ref(v_s_282_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Version_0__Lake_runVerParse___redArg(lean_object* v_s_286_, lean_object* v_x_287_, lean_object* v_startPos_288_, lean_object* v_endPos_289_){
_start:
{
lean_object* v___x_290_; 
lean_inc_ref(v_s_286_);
v___x_290_ = lean_apply_2(v_x_287_, v_s_286_, v_startPos_288_);
if (lean_ptr_tag(v___x_290_) == 0)
{
lean_object* v_a_291_; lean_object* v_a_292_; uint8_t v_decide_293_; 
v_a_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_a_291_);
v_a_292_ = lean_ctor_get(v___x_290_, 1);
lean_inc(v_a_292_);
lean_dec_ref_known(v___x_290_, 2);
v_decide_293_ = lean_nat_dec_eq(v_a_292_, v_endPos_289_);
if (v_decide_293_ == 0)
{
lean_object* v_tail_294_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v_tag_297_; 
lean_dec(v_a_291_);
v_tail_294_ = lean_string_utf8_extract(v_s_286_, v_a_292_, v_endPos_289_);
lean_dec(v_a_292_);
lean_dec_ref(v_s_286_);
v___x_295_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_296_ = lean_string_append(v___x_295_, v_tail_294_);
lean_dec_ref(v_tail_294_);
v_tag_297_ = 0;
struct lean_results_1 _res = {v___x_296_, v_tag_297_};
return _res;
}
else
{
uint8_t v_tag_298_; 
lean_dec(v_a_292_);
lean_dec_ref(v_s_286_);
v_tag_298_ = 1;
struct lean_results_1 _res = {v_a_291_, v_tag_298_};
return _res;
}
}
else
{
lean_object* v_a_299_; uint8_t v_tag_300_; 
lean_dec_ref(v_s_286_);
v_a_299_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_a_299_);
lean_dec_ref_known(v___x_290_, 2);
v_tag_300_ = 0;
struct lean_results_1 _res = {v_a_299_, v_tag_300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___boxed(lean_object* v_s_301_, lean_object* v_x_302_, lean_object* v_startPos_303_, lean_object* v_endPos_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l___private_Lake_Util_Version_0__Lake_runVerParse___redArg(v_s_301_, v_x_302_, v_startPos_303_, v_endPos_304_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v_endPos_304_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Version_0__Lake_runVerParse(lean_object* v_00_u03b1_306_, lean_object* v_s_307_, lean_object* v_x_308_, lean_object* v_startPos_309_, lean_object* v_endPos_310_){
_start:
{
lean_object* v___x_311_; 
lean_inc_ref(v_s_307_);
v___x_311_ = lean_apply_2(v_x_308_, v_s_307_, v_startPos_309_);
if (lean_ptr_tag(v___x_311_) == 0)
{
lean_object* v_a_312_; lean_object* v_a_313_; uint8_t v_decide_314_; 
v_a_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_312_);
v_a_313_ = lean_ctor_get(v___x_311_, 1);
lean_inc(v_a_313_);
lean_dec_ref_known(v___x_311_, 2);
v_decide_314_ = lean_nat_dec_eq(v_a_313_, v_endPos_310_);
if (v_decide_314_ == 0)
{
lean_object* v_tail_315_; lean_object* v___x_316_; lean_object* v___x_317_; uint8_t v_tag_318_; 
lean_dec(v_a_312_);
v_tail_315_ = lean_string_utf8_extract(v_s_307_, v_a_313_, v_endPos_310_);
lean_dec(v_a_313_);
lean_dec_ref(v_s_307_);
v___x_316_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_317_ = lean_string_append(v___x_316_, v_tail_315_);
lean_dec_ref(v_tail_315_);
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
else
{
uint8_t v_tag_319_; 
lean_dec(v_a_313_);
lean_dec_ref(v_s_307_);
v_tag_319_ = 1;
struct lean_results_1 _res = {v_a_312_, v_tag_319_};
return _res;
}
}
else
{
lean_object* v_a_320_; uint8_t v_tag_321_; 
lean_dec_ref(v_s_307_);
v_a_320_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_311_, 2);
v_tag_321_ = 0;
struct lean_results_1 _res = {v_a_320_, v_tag_321_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___boxed(lean_object* v_00_u03b1_322_, lean_object* v_s_323_, lean_object* v_x_324_, lean_object* v_startPos_325_, lean_object* v_endPos_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l___private_Lake_Util_Version_0__Lake_runVerParse(v_00_u03b1_322_, v_s_323_, v_x_324_, v_startPos_325_, v_endPos_326_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v_endPos_326_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lake_instReprSemVerCore_repr_spec__0(lean_object* v_a_332_){
_start:
{
lean_object* v___x_333_; 
v___x_333_ = lean_nat_to_int(v_a_332_);
return v___x_333_;
}
}
static lean_object* _init_l_Lake_instReprSemVerCore_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_347_ = lean_unsigned_to_nat(9u);
v___x_348_ = lean_nat_to_int(v___x_347_);
return v___x_348_;
}
}
static lean_object* _init_l_Lake_instReprSemVerCore_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__0));
v___x_360_ = lean_string_length(v___x_359_);
return v___x_360_;
}
}
static lean_object* _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__15, &l_Lake_instReprSemVerCore_repr___redArg___closed__15_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__15);
v___x_362_ = lean_nat_to_int(v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr___redArg(lean_object* v_x_367_){
_start:
{
lean_object* v_major_368_; lean_object* v_minor_369_; lean_object* v_patch_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; uint8_t v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v_major_368_ = lean_ctor_get(v_x_367_, 0);
v_minor_369_ = lean_ctor_get(v_x_367_, 1);
v_patch_370_ = lean_ctor_get(v_x_367_, 2);
v___x_371_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_372_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__6));
v___x_373_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__7, &l_Lake_instReprSemVerCore_repr___redArg___closed__7_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__7);
v___x_374_ = l_Nat_reprFast(v_major_368_);
v___x_375_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
v___x_376_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_373_);
lean_ctor_set(v___x_376_, 1, v___x_375_);
v___x_377_ = 0;
v___x_378_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_378_, 0, v___x_376_);
lean_ctor_set_uint8(v___x_378_, sizeof(void*)*1, v___x_377_);
v___x_379_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_372_);
lean_ctor_set(v___x_379_, 1, v___x_378_);
v___x_380_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_381_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_379_);
lean_ctor_set(v___x_381_, 1, v___x_380_);
v___x_382_ = lean_box(1);
v___x_383_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_381_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
v___x_384_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__11));
v___x_385_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_383_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
v___x_386_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
lean_ctor_set(v___x_386_, 1, v___x_371_);
v___x_387_ = l_Nat_reprFast(v_minor_369_);
v___x_388_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
v___x_389_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_373_);
lean_ctor_set(v___x_389_, 1, v___x_388_);
v___x_390_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set_uint8(v___x_390_, sizeof(void*)*1, v___x_377_);
v___x_391_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_386_);
lean_ctor_set(v___x_391_, 1, v___x_390_);
v___x_392_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
lean_ctor_set(v___x_392_, 1, v___x_380_);
v___x_393_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v___x_382_);
v___x_394_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__13));
v___x_395_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_393_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
lean_ctor_set(v___x_396_, 1, v___x_371_);
v___x_397_ = l_Nat_reprFast(v_patch_370_);
v___x_398_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
v___x_399_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_373_);
lean_ctor_set(v___x_399_, 1, v___x_398_);
v___x_400_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set_uint8(v___x_400_, sizeof(void*)*1, v___x_377_);
v___x_401_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_396_);
lean_ctor_set(v___x_401_, 1, v___x_400_);
v___x_402_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_403_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_404_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v___x_401_);
v___x_405_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_406_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_406_, 0, v___x_404_);
lean_ctor_set(v___x_406_, 1, v___x_405_);
v___x_407_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_402_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
v___x_408_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_408_, 0, v___x_407_);
lean_ctor_set_uint8(v___x_408_, sizeof(void*)*1, v___x_377_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr___redArg___boxed(lean_object* v_x_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Lake_instReprSemVerCore_repr___redArg(v_x_409_);
lean_dec_ref(v_x_409_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr(lean_object* v_x_411_, lean_object* v_prec_412_){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lake_instReprSemVerCore_repr___redArg(v_x_411_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprSemVerCore_repr___boxed(lean_object* v_x_414_, lean_object* v_prec_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_Lake_instReprSemVerCore_repr(v_x_414_, v_prec_415_);
lean_dec(v_prec_415_);
lean_dec_ref(v_x_414_);
return v_res_416_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqSemVerCore_decEq(lean_object* v_x_419_, lean_object* v_x_420_){
_start:
{
lean_object* v_major_421_; lean_object* v_minor_422_; lean_object* v_patch_423_; lean_object* v_major_424_; lean_object* v_minor_425_; lean_object* v_patch_426_; uint8_t v___x_427_; 
v_major_421_ = lean_ctor_get(v_x_419_, 0);
v_minor_422_ = lean_ctor_get(v_x_419_, 1);
v_patch_423_ = lean_ctor_get(v_x_419_, 2);
v_major_424_ = lean_ctor_get(v_x_420_, 0);
v_minor_425_ = lean_ctor_get(v_x_420_, 1);
v_patch_426_ = lean_ctor_get(v_x_420_, 2);
v___x_427_ = lean_nat_dec_eq(v_major_421_, v_major_424_);
if (v___x_427_ == 0)
{
return v___x_427_;
}
else
{
uint8_t v___x_428_; 
v___x_428_ = lean_nat_dec_eq(v_minor_422_, v_minor_425_);
if (v___x_428_ == 0)
{
return v___x_428_;
}
else
{
uint8_t v___x_429_; 
v___x_429_ = lean_nat_dec_eq(v_patch_423_, v_patch_426_);
return v___x_429_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqSemVerCore_decEq___boxed(lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Lake_instDecidableEqSemVerCore_decEq(v_x_430_, v_x_431_);
lean_dec_ref(v_x_431_);
lean_dec_ref(v_x_430_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqSemVerCore(lean_object* v_x_434_, lean_object* v_x_435_){
_start:
{
uint8_t v___x_436_; 
v___x_436_ = l_Lake_instDecidableEqSemVerCore_decEq(v_x_434_, v_x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqSemVerCore___boxed(lean_object* v_x_437_, lean_object* v_x_438_){
_start:
{
uint8_t v_res_439_; lean_object* v_r_440_; 
v_res_439_ = l_Lake_instDecidableEqSemVerCore(v_x_437_, v_x_438_);
lean_dec_ref(v_x_438_);
lean_dec_ref(v_x_437_);
v_r_440_ = lean_box(v_res_439_);
return v_r_440_;
}
}
LEAN_EXPORT uint8_t l_Lake_instOrdSemVerCore_ord(lean_object* v_x_441_, lean_object* v_x_442_){
_start:
{
lean_object* v_major_443_; lean_object* v_minor_444_; lean_object* v_patch_445_; lean_object* v_major_446_; lean_object* v_minor_447_; lean_object* v_patch_448_; uint8_t v___x_449_; 
v_major_443_ = lean_ctor_get(v_x_441_, 0);
v_minor_444_ = lean_ctor_get(v_x_441_, 1);
v_patch_445_ = lean_ctor_get(v_x_441_, 2);
v_major_446_ = lean_ctor_get(v_x_442_, 0);
v_minor_447_ = lean_ctor_get(v_x_442_, 1);
v_patch_448_ = lean_ctor_get(v_x_442_, 2);
v___x_449_ = lean_nat_dec_lt(v_major_443_, v_major_446_);
if (v___x_449_ == 0)
{
uint8_t v___x_450_; 
v___x_450_ = lean_nat_dec_eq(v_major_443_, v_major_446_);
if (v___x_450_ == 0)
{
uint8_t v___x_451_; 
v___x_451_ = 2;
return v___x_451_;
}
else
{
uint8_t v___x_452_; 
v___x_452_ = lean_nat_dec_lt(v_minor_444_, v_minor_447_);
if (v___x_452_ == 0)
{
uint8_t v___x_453_; 
v___x_453_ = lean_nat_dec_eq(v_minor_444_, v_minor_447_);
if (v___x_453_ == 0)
{
uint8_t v___x_454_; 
v___x_454_ = 2;
return v___x_454_;
}
else
{
uint8_t v___x_455_; 
v___x_455_ = lean_nat_dec_lt(v_patch_445_, v_patch_448_);
if (v___x_455_ == 0)
{
uint8_t v___x_456_; 
v___x_456_ = lean_nat_dec_eq(v_patch_445_, v_patch_448_);
if (v___x_456_ == 0)
{
uint8_t v___x_457_; 
v___x_457_ = 2;
return v___x_457_;
}
else
{
uint8_t v___x_458_; 
v___x_458_ = 1;
return v___x_458_;
}
}
else
{
uint8_t v___x_459_; 
v___x_459_ = 0;
return v___x_459_;
}
}
}
else
{
uint8_t v___x_460_; 
v___x_460_ = 0;
return v___x_460_;
}
}
}
else
{
uint8_t v___x_461_; 
v___x_461_ = 0;
return v___x_461_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instOrdSemVerCore_ord___boxed(lean_object* v_x_462_, lean_object* v_x_463_){
_start:
{
uint8_t v_res_464_; lean_object* v_r_465_; 
v_res_464_ = l_Lake_instOrdSemVerCore_ord(v_x_462_, v_x_463_);
lean_dec_ref(v_x_463_);
lean_dec_ref(v_x_462_);
v_r_465_ = lean_box(v_res_464_);
return v_r_465_;
}
}
static lean_object* _init_l_Lake_SemVerCore_instLT(void){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = lean_box(0);
return v___x_468_;
}
}
static lean_object* _init_l_Lake_SemVerCore_instLE(void){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = lean_box(0);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMin___lam__0(lean_object* v_x_470_, lean_object* v_y_471_){
_start:
{
uint8_t v___x_472_; 
v___x_472_ = l_Lake_instOrdSemVerCore_ord(v_x_470_, v_y_471_);
if (v___x_472_ == 2)
{
lean_inc_ref(v_y_471_);
return v_y_471_;
}
else
{
lean_inc_ref(v_x_470_);
return v_x_470_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMin___lam__0___boxed(lean_object* v_x_473_, lean_object* v_y_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_Lake_SemVerCore_instMin___lam__0(v_x_473_, v_y_474_);
lean_dec_ref(v_y_474_);
lean_dec_ref(v_x_473_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMax___lam__0(lean_object* v_x_478_, lean_object* v_y_479_){
_start:
{
uint8_t v___x_480_; 
v___x_480_ = l_Lake_instOrdSemVerCore_ord(v_x_478_, v_y_479_);
if (v___x_480_ == 2)
{
lean_inc_ref(v_x_478_);
return v_x_478_;
}
else
{
lean_inc_ref(v_y_479_);
return v_y_479_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instMax___lam__0___boxed(lean_object* v_x_481_, lean_object* v_y_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Lake_SemVerCore_instMax___lam__0(v_x_481_, v_y_482_);
lean_dec_ref(v_y_482_);
lean_dec_ref(v_x_481_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(lean_object* v_s_492_, lean_object* v_a_493_){
_start:
{
lean_object* v_a_495_; lean_object* v_a_496_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v_a_503_; lean_object* v_a_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_555_; 
v___x_500_ = lean_unsigned_to_nat(0u);
v___x_501_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_493_);
v___x_502_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_492_, v___x_501_, v_a_493_, v_a_493_);
v_a_503_ = lean_ctor_get(v___x_502_, 0);
v_a_504_ = lean_ctor_get(v___x_502_, 1);
v_isSharedCheck_555_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_555_ == 0)
{
v___x_506_ = v___x_502_;
v_isShared_507_ = v_isSharedCheck_555_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_a_504_);
lean_inc(v_a_503_);
lean_dec(v___x_502_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_555_;
goto v_resetjp_505_;
}
v___jp_494_:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_497_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__0));
v___x_498_ = lean_string_append(v___x_497_, v_a_495_);
lean_dec_ref(v_a_495_);
v___x_499_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_498_);
lean_ctor_set(v___x_499_, 1, v_a_496_);
return v___x_499_;
}
v_resetjp_505_:
{
lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_508_ = lean_array_get_size(v_a_503_);
v___x_509_ = lean_unsigned_to_nat(3u);
v___x_510_ = lean_nat_dec_eq(v___x_508_, v___x_509_);
if (v___x_510_ == 0)
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
lean_del_object(v___x_506_);
lean_dec(v_a_503_);
v___x_511_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__1));
v___x_512_ = l_Nat_reprFast(v___x_508_);
v___x_513_ = lean_string_append(v___x_511_, v___x_512_);
lean_dec_ref(v___x_512_);
v___x_514_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__2));
v___x_515_ = lean_string_append(v___x_513_, v___x_514_);
v_a_495_ = v___x_515_;
v_a_496_ = v_a_504_;
goto v___jp_494_;
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_array_fget_borrowed(v_a_503_, v___x_500_);
lean_inc(v___x_516_);
v___x_517_ = lean_string_slice_to_nat(v___x_516_);
if (lean_obj_tag(v___x_517_) == 1)
{
lean_object* v_val_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v_val_518_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_val_518_);
lean_dec_ref_known(v___x_517_, 1);
v___x_519_ = lean_unsigned_to_nat(1u);
v___x_520_ = lean_array_fget_borrowed(v_a_503_, v___x_519_);
lean_inc(v___x_520_);
v___x_521_ = lean_string_slice_to_nat(v___x_520_);
if (lean_obj_tag(v___x_521_) == 1)
{
lean_object* v_val_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v_val_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_val_522_);
lean_dec_ref_known(v___x_521_, 1);
v___x_523_ = lean_unsigned_to_nat(2u);
v___x_524_ = lean_array_fget(v_a_503_, v___x_523_);
lean_dec(v_a_503_);
lean_inc(v___x_524_);
v___x_525_ = lean_string_slice_to_nat(v___x_524_);
if (lean_obj_tag(v___x_525_) == 1)
{
lean_object* v_val_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
lean_dec(v___x_524_);
v_val_526_ = lean_ctor_get(v___x_525_, 0);
lean_inc(v_val_526_);
lean_dec_ref_known(v___x_525_, 1);
v___x_527_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_527_, 0, v_val_518_);
lean_ctor_set(v___x_527_, 1, v_val_522_);
lean_ctor_set(v___x_527_, 2, v_val_526_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 0, v___x_527_);
v___x_529_ = v___x_506_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_a_504_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
else
{
lean_object* v_str_531_; lean_object* v_startInclusive_532_; lean_object* v_endExclusive_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
lean_dec(v___x_525_);
lean_dec(v_val_522_);
lean_dec(v_val_518_);
lean_del_object(v___x_506_);
v_str_531_ = lean_ctor_get(v___x_524_, 0);
lean_inc_ref(v_str_531_);
v_startInclusive_532_ = lean_ctor_get(v___x_524_, 1);
lean_inc(v_startInclusive_532_);
v_endExclusive_533_ = lean_ctor_get(v___x_524_, 2);
lean_inc(v_endExclusive_533_);
lean_dec(v___x_524_);
v___x_534_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3));
v___x_535_ = lean_string_utf8_extract_fast(v_str_531_, v_startInclusive_532_, v_endExclusive_533_);
lean_dec(v_endExclusive_533_);
lean_dec(v_startInclusive_532_);
lean_dec_ref(v_str_531_);
v___x_536_ = lean_string_append(v___x_534_, v___x_535_);
lean_dec_ref(v___x_535_);
v___x_537_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_538_ = lean_string_append(v___x_536_, v___x_537_);
v_a_495_ = v___x_538_;
v_a_496_ = v_a_504_;
goto v___jp_494_;
}
}
else
{
lean_object* v_str_539_; lean_object* v_startInclusive_540_; lean_object* v_endExclusive_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
lean_inc(v___x_520_);
lean_dec(v___x_521_);
lean_dec(v_val_518_);
lean_del_object(v___x_506_);
lean_dec(v_a_503_);
v_str_539_ = lean_ctor_get(v___x_520_, 0);
lean_inc_ref(v_str_539_);
v_startInclusive_540_ = lean_ctor_get(v___x_520_, 1);
lean_inc(v_startInclusive_540_);
v_endExclusive_541_ = lean_ctor_get(v___x_520_, 2);
lean_inc(v_endExclusive_541_);
lean_dec(v___x_520_);
v___x_542_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_543_ = lean_string_utf8_extract_fast(v_str_539_, v_startInclusive_540_, v_endExclusive_541_);
lean_dec(v_endExclusive_541_);
lean_dec(v_startInclusive_540_);
lean_dec_ref(v_str_539_);
v___x_544_ = lean_string_append(v___x_542_, v___x_543_);
lean_dec_ref(v___x_543_);
v___x_545_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_546_ = lean_string_append(v___x_544_, v___x_545_);
v_a_495_ = v___x_546_;
v_a_496_ = v_a_504_;
goto v___jp_494_;
}
}
else
{
lean_object* v_str_547_; lean_object* v_startInclusive_548_; lean_object* v_endExclusive_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
lean_inc(v___x_516_);
lean_dec(v___x_517_);
lean_del_object(v___x_506_);
lean_dec(v_a_503_);
v_str_547_ = lean_ctor_get(v___x_516_, 0);
lean_inc_ref(v_str_547_);
v_startInclusive_548_ = lean_ctor_get(v___x_516_, 1);
lean_inc(v_startInclusive_548_);
v_endExclusive_549_ = lean_ctor_get(v___x_516_, 2);
lean_inc(v_endExclusive_549_);
lean_dec(v___x_516_);
v___x_550_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_551_ = lean_string_utf8_extract_fast(v_str_547_, v_startInclusive_548_, v_endExclusive_549_);
lean_dec(v_endExclusive_549_);
lean_dec(v_startInclusive_548_);
lean_dec_ref(v_str_547_);
v___x_552_ = lean_string_append(v___x_550_, v___x_551_);
lean_dec_ref(v___x_551_);
v___x_553_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_554_ = lean_string_append(v___x_552_, v___x_553_);
v_a_495_ = v___x_554_;
v_a_496_ = v_a_504_;
goto v___jp_494_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_SemVerCore_parse(lean_object* v_s_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = lean_unsigned_to_nat(0u);
v___x_558_ = lean_string_utf8_byte_size(v_s_556_);
lean_inc_ref(v_s_556_);
v___x_559_ = l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(v_s_556_, v___x_557_);
if (lean_ptr_tag(v___x_559_) == 0)
{
lean_object* v_a_560_; lean_object* v_a_561_; uint8_t v_decide_562_; 
v_a_560_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_a_560_);
v_a_561_ = lean_ctor_get(v___x_559_, 1);
lean_inc(v_a_561_);
lean_dec_ref_known(v___x_559_, 2);
v_decide_562_ = lean_nat_dec_eq(v_a_561_, v___x_558_);
if (v_decide_562_ == 0)
{
lean_object* v_tail_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v_tag_566_; 
lean_dec(v_a_560_);
v_tail_563_ = lean_string_utf8_extract(v_s_556_, v_a_561_, v___x_558_);
lean_dec(v_a_561_);
lean_dec_ref(v_s_556_);
v___x_564_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_565_ = lean_string_append(v___x_564_, v_tail_563_);
lean_dec_ref(v_tail_563_);
v_tag_566_ = 0;
struct lean_results_1 _res = {v___x_565_, v_tag_566_};
return _res;
}
else
{
uint8_t v_tag_567_; 
lean_dec(v_a_561_);
lean_dec_ref(v_s_556_);
v_tag_567_ = 1;
struct lean_results_1 _res = {v_a_560_, v_tag_567_};
return _res;
}
}
else
{
lean_object* v_a_568_; uint8_t v_tag_569_; 
lean_dec_ref(v_s_556_);
v_a_568_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_a_568_);
lean_dec_ref_known(v___x_559_, 2);
v_tag_569_ = 0;
struct lean_results_1 _res = {v_a_568_, v_tag_569_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_parse___boxed(lean_object* v_s_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lake_SemVerCore_parse(v_s_570_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_toString(lean_object* v_ver_573_){
_start:
{
lean_object* v_major_574_; lean_object* v_minor_575_; lean_object* v_patch_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v_major_574_ = lean_ctor_get(v_ver_573_, 0);
v_minor_575_ = lean_ctor_get(v_ver_573_, 1);
v_patch_576_ = lean_ctor_get(v_ver_573_, 2);
v___x_577_ = l_Nat_reprFast(v_major_574_);
v___x_578_ = ((lean_object*)(l_Lake_SemVerCore_toString___closed__0));
v___x_579_ = lean_string_append(v___x_577_, v___x_578_);
v___x_580_ = l_Nat_reprFast(v_minor_575_);
v___x_581_ = lean_string_append(v___x_579_, v___x_580_);
lean_dec_ref(v___x_580_);
v___x_582_ = lean_string_append(v___x_581_, v___x_578_);
v___x_583_ = l_Nat_reprFast(v_patch_576_);
v___x_584_ = lean_string_append(v___x_582_, v___x_583_);
lean_dec_ref(v___x_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_toString___boxed(lean_object* v_ver_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Lake_SemVerCore_toString(v_ver_585_);
lean_dec_ref(v_ver_585_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instToJson___lam__0(lean_object* v_x_589_){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = l_Lake_SemVerCore_toString(v_x_589_);
v___x_591_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instToJson___lam__0___boxed(lean_object* v_x_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lake_SemVerCore_instToJson___lam__0(v_x_592_);
lean_dec_ref(v_x_592_);
return v_res_593_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_SemVerCore_instFromJson___lam__0(lean_object* v_x_596_){
_start:
{
lean_object* v___y_597_; uint8_t v___y_598_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_596_);
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
if (v___y_598_ == 0)
{
uint8_t v_tag_599_; 
v_tag_599_ = 0;
struct lean_results_1 _res = {v___y_597_, v_tag_599_};
return _res;
}
else
{
return l_Lake_SemVerCore_parse(v___y_597_);
}
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instFromJson___lam__0___boxed(lean_object* v_x_602_){
_start:
{
lean_object* v_res_603_; 
{
struct lean_results_1 _res = l_Lake_SemVerCore_instFromJson___lam__0(v_x_602_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
lean_dec(v_x_602_);
return v_res_603_;
}
}
static lean_object* _init_l_Lake_instReprStdVer_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_620_ = lean_unsigned_to_nat(16u);
v___x_621_ = lean_nat_to_int(v___x_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr___redArg(lean_object* v_x_625_){
_start:
{
lean_object* v_toSemVerCore_626_; lean_object* v_specialDescr_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_660_; 
v_toSemVerCore_626_ = lean_ctor_get(v_x_625_, 0);
v_specialDescr_627_ = lean_ctor_get(v_x_625_, 1);
v_isSharedCheck_660_ = !lean_is_exclusive(v_x_625_);
if (v_isSharedCheck_660_ == 0)
{
v___x_629_ = v_x_625_;
v_isShared_630_ = v_isSharedCheck_660_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_specialDescr_627_);
lean_inc(v_toSemVerCore_626_);
lean_dec(v_x_625_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_660_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_636_; 
v___x_631_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_632_ = ((lean_object*)(l_Lake_instReprStdVer_repr___redArg___closed__3));
v___x_633_ = lean_obj_once(&l_Lake_instReprStdVer_repr___redArg___closed__4, &l_Lake_instReprStdVer_repr___redArg___closed__4_once, _init_l_Lake_instReprStdVer_repr___redArg___closed__4);
v___x_634_ = l_Lake_instReprSemVerCore_repr___redArg(v_toSemVerCore_626_);
lean_dec_ref(v_toSemVerCore_626_);
if (v_isShared_630_ == 0)
{
lean_ctor_set_tag(v___x_629_, 4);
lean_ctor_set(v___x_629_, 1, v___x_634_);
lean_ctor_set(v___x_629_, 0, v___x_633_);
v___x_636_ = v___x_629_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_633_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v___x_634_);
v___x_636_ = v_reuseFailAlloc_659_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
uint8_t v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_637_ = 0;
v___x_638_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set_uint8(v___x_638_, sizeof(void*)*1, v___x_637_);
v___x_639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_632_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_641_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v___x_642_ = lean_box(1);
v___x_643_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_641_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
v___x_644_ = ((lean_object*)(l_Lake_instReprStdVer_repr___redArg___closed__6));
v___x_645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_643_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_645_);
lean_ctor_set(v___x_646_, 1, v___x_631_);
v___x_647_ = l_String_quote(v_specialDescr_627_);
v___x_648_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
v___x_649_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_649_, 0, v___x_633_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
v___x_650_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set_uint8(v___x_650_, sizeof(void*)*1, v___x_637_);
v___x_651_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_651_, 0, v___x_646_);
lean_ctor_set(v___x_651_, 1, v___x_650_);
v___x_652_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_653_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_654_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
lean_ctor_set(v___x_654_, 1, v___x_651_);
v___x_655_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_656_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_656_, 0, v___x_654_);
lean_ctor_set(v___x_656_, 1, v___x_655_);
v___x_657_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_657_, 0, v___x_652_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
v___x_658_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_658_, 0, v___x_657_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*1, v___x_637_);
return v___x_658_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr(lean_object* v_x_661_, lean_object* v_prec_662_){
_start:
{
lean_object* v___x_663_; 
v___x_663_ = l_Lake_instReprStdVer_repr___redArg(v_x_661_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr___boxed(lean_object* v_x_664_, lean_object* v_prec_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Lake_instReprStdVer_repr(v_x_664_, v_prec_665_);
lean_dec(v_prec_665_);
return v_res_666_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqStdVer_decEq(lean_object* v_x_669_, lean_object* v_x_670_){
_start:
{
lean_object* v_toSemVerCore_671_; lean_object* v_specialDescr_672_; lean_object* v_toSemVerCore_673_; lean_object* v_specialDescr_674_; uint8_t v___x_675_; 
v_toSemVerCore_671_ = lean_ctor_get(v_x_669_, 0);
v_specialDescr_672_ = lean_ctor_get(v_x_669_, 1);
v_toSemVerCore_673_ = lean_ctor_get(v_x_670_, 0);
v_specialDescr_674_ = lean_ctor_get(v_x_670_, 1);
v___x_675_ = l_Lake_instDecidableEqSemVerCore_decEq(v_toSemVerCore_671_, v_toSemVerCore_673_);
if (v___x_675_ == 0)
{
return v___x_675_;
}
else
{
uint8_t v___x_676_; 
v___x_676_ = lean_string_dec_eq(v_specialDescr_672_, v_specialDescr_674_);
return v___x_676_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqStdVer_decEq___boxed(lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
uint8_t v_res_679_; lean_object* v_r_680_; 
v_res_679_ = l_Lake_instDecidableEqStdVer_decEq(v_x_677_, v_x_678_);
lean_dec_ref(v_x_678_);
lean_dec_ref(v_x_677_);
v_r_680_ = lean_box(v_res_679_);
return v_r_680_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqStdVer(lean_object* v_x_681_, lean_object* v_x_682_){
_start:
{
uint8_t v___x_683_; 
v___x_683_ = l_Lake_instDecidableEqStdVer_decEq(v_x_681_, v_x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqStdVer___boxed(lean_object* v_x_684_, lean_object* v_x_685_){
_start:
{
uint8_t v_res_686_; lean_object* v_r_687_; 
v_res_686_ = l_Lake_instDecidableEqStdVer(v_x_684_, v_x_685_);
lean_dec_ref(v_x_685_);
lean_dec_ref(v_x_684_);
v_r_687_ = lean_box(v_res_686_);
return v_r_687_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instCoeSemVerCore___lam__0(lean_object* v_self_688_){
_start:
{
lean_object* v_toSemVerCore_689_; 
v_toSemVerCore_689_ = lean_ctor_get(v_self_688_, 0);
lean_inc_ref(v_toSemVerCore_689_);
return v_toSemVerCore_689_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instCoeSemVerCore___lam__0___boxed(lean_object* v_self_690_){
_start:
{
lean_object* v_res_691_; 
v_res_691_ = l_Lake_StdVer_instCoeSemVerCore___lam__0(v_self_690_);
lean_dec_ref(v_self_690_);
return v_res_691_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_ofSemVerCore(lean_object* v_ver_694_){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_696_, 0, v_ver_694_);
lean_ctor_set(v___x_696_, 1, v___x_695_);
return v___x_696_;
}
}
LEAN_EXPORT uint8_t l_Lake_StdVer_compare(lean_object* v_a_699_, lean_object* v_b_700_){
_start:
{
lean_object* v_toSemVerCore_701_; lean_object* v_specialDescr_702_; lean_object* v_toSemVerCore_703_; lean_object* v_specialDescr_704_; uint8_t v___x_705_; 
v_toSemVerCore_701_ = lean_ctor_get(v_a_699_, 0);
v_specialDescr_702_ = lean_ctor_get(v_a_699_, 1);
v_toSemVerCore_703_ = lean_ctor_get(v_b_700_, 0);
v_specialDescr_704_ = lean_ctor_get(v_b_700_, 1);
v___x_705_ = l_Lake_instOrdSemVerCore_ord(v_toSemVerCore_701_, v_toSemVerCore_703_);
if (v___x_705_ == 1)
{
lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_706_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_707_ = lean_string_dec_eq(v_specialDescr_702_, v___x_706_);
if (v___x_707_ == 0)
{
uint8_t v___x_708_; 
v___x_708_ = lean_string_dec_eq(v_specialDescr_704_, v___x_706_);
if (v___x_708_ == 0)
{
uint8_t v___x_709_; 
v___x_709_ = lean_string_compare(v_specialDescr_702_, v_specialDescr_704_);
return v___x_709_;
}
else
{
uint8_t v___x_710_; 
v___x_710_ = 0;
return v___x_710_;
}
}
else
{
uint8_t v___x_711_; 
v___x_711_ = lean_string_dec_eq(v_specialDescr_704_, v___x_706_);
if (v___x_711_ == 0)
{
uint8_t v___x_712_; 
v___x_712_ = 2;
return v___x_712_;
}
else
{
return v___x_705_;
}
}
}
else
{
return v___x_705_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_compare___boxed(lean_object* v_a_713_, lean_object* v_b_714_){
_start:
{
uint8_t v_res_715_; lean_object* v_r_716_; 
v_res_715_ = l_Lake_StdVer_compare(v_a_713_, v_b_714_);
lean_dec_ref(v_b_714_);
lean_dec_ref(v_a_713_);
v_r_716_ = lean_box(v_res_715_);
return v_r_716_;
}
}
static lean_object* _init_l_Lake_StdVer_instLT(void){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = lean_box(0);
return v___x_719_;
}
}
static lean_object* _init_l_Lake_StdVer_instLE(void){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = lean_box(0);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMin___lam__0(lean_object* v_x_721_, lean_object* v_y_722_){
_start:
{
uint8_t v___x_723_; 
v___x_723_ = l_Lake_StdVer_compare(v_x_721_, v_y_722_);
if (v___x_723_ == 2)
{
lean_inc_ref(v_y_722_);
return v_y_722_;
}
else
{
lean_inc_ref(v_x_721_);
return v_x_721_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMin___lam__0___boxed(lean_object* v_x_724_, lean_object* v_y_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Lake_StdVer_instMin___lam__0(v_x_724_, v_y_725_);
lean_dec_ref(v_y_725_);
lean_dec_ref(v_x_724_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMax___lam__0(lean_object* v_x_729_, lean_object* v_y_730_){
_start:
{
uint8_t v___x_731_; 
v___x_731_ = l_Lake_StdVer_compare(v_x_729_, v_y_730_);
if (v___x_731_ == 2)
{
lean_inc_ref(v_x_729_);
return v_x_729_;
}
else
{
lean_inc_ref(v_y_730_);
return v_y_730_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMax___lam__0___boxed(lean_object* v_x_732_, lean_object* v_y_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Lake_StdVer_instMax___lam__0(v_x_732_, v_y_733_);
lean_dec_ref(v_y_733_);
lean_dec_ref(v_x_732_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_parseM(lean_object* v_s_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___x_739_; 
lean_inc_ref(v_s_737_);
v___x_739_ = l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(v_s_737_, v_a_738_);
if (lean_ptr_tag(v___x_739_) == 0)
{
lean_object* v_a_740_; lean_object* v_a_741_; lean_object* v___x_742_; 
v_a_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_a_740_);
v_a_741_ = lean_ctor_get(v___x_739_, 1);
lean_inc(v_a_741_);
lean_dec_ref_known(v___x_739_, 2);
v___x_742_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_737_, v_a_741_);
lean_dec_ref(v_s_737_);
if (lean_ptr_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v_a_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_752_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
v_a_744_ = lean_ctor_get(v___x_742_, 1);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_752_ == 0)
{
v___x_746_ = v___x_742_;
v_isShared_747_ = v_isSharedCheck_752_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_a_744_);
lean_inc(v_a_743_);
lean_dec(v___x_742_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_752_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v_a_740_);
lean_ctor_set(v___x_748_, 1, v_a_743_);
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 0, v___x_748_);
v___x_750_ = v___x_746_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v_a_744_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
else
{
lean_object* v_a_753_; lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_761_; 
lean_dec(v_a_740_);
v_a_753_ = lean_ctor_get(v___x_742_, 0);
v_a_754_ = lean_ctor_get(v___x_742_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_761_ == 0)
{
v___x_756_ = v___x_742_;
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_inc(v_a_753_);
lean_dec(v___x_742_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_a_753_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_a_754_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
}
}
else
{
lean_object* v_a_762_; lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_770_; 
lean_dec_ref(v_s_737_);
v_a_762_ = lean_ctor_get(v___x_739_, 0);
v_a_763_ = lean_ctor_get(v___x_739_, 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_770_ == 0)
{
v___x_765_ = v___x_739_;
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_inc(v_a_762_);
lean_dec(v___x_739_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_766_ == 0)
{
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_762_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_a_763_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_StdVer_parse(lean_object* v_s_771_){
_start:
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_772_ = lean_unsigned_to_nat(0u);
v___x_773_ = lean_string_utf8_byte_size(v_s_771_);
lean_inc_ref(v_s_771_);
v___x_774_ = l_Lake_StdVer_parseM(v_s_771_, v___x_772_);
if (lean_ptr_tag(v___x_774_) == 0)
{
lean_object* v_a_775_; lean_object* v_a_776_; uint8_t v_decide_777_; 
v_a_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc(v_a_775_);
v_a_776_ = lean_ctor_get(v___x_774_, 1);
lean_inc(v_a_776_);
lean_dec_ref_known(v___x_774_, 2);
v_decide_777_ = lean_nat_dec_eq(v_a_776_, v___x_773_);
if (v_decide_777_ == 0)
{
lean_object* v_tail_778_; lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v_tag_781_; 
lean_dec(v_a_775_);
v_tail_778_ = lean_string_utf8_extract(v_s_771_, v_a_776_, v___x_773_);
lean_dec(v_a_776_);
lean_dec_ref(v_s_771_);
v___x_779_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_780_ = lean_string_append(v___x_779_, v_tail_778_);
lean_dec_ref(v_tail_778_);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_781_};
return _res;
}
else
{
uint8_t v_tag_782_; 
lean_dec(v_a_776_);
lean_dec_ref(v_s_771_);
v_tag_782_ = 1;
struct lean_results_1 _res = {v_a_775_, v_tag_782_};
return _res;
}
}
else
{
lean_object* v_a_783_; uint8_t v_tag_784_; 
lean_dec_ref(v_s_771_);
v_a_783_ = lean_ctor_get(v___x_774_, 0);
lean_inc(v_a_783_);
lean_dec_ref_known(v___x_774_, 2);
v_tag_784_ = 0;
struct lean_results_1 _res = {v_a_783_, v_tag_784_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_parse___boxed(lean_object* v_s_785_){
_start:
{
lean_object* v_res_786_; 
{
struct lean_results_1 _res = l_Lake_StdVer_parse(v_s_785_);
v_res_786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_786_, 0, _res.v0);
}
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_toString(lean_object* v_ver_788_){
_start:
{
lean_object* v_toSemVerCore_789_; lean_object* v_specialDescr_790_; lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v_toSemVerCore_789_ = lean_ctor_get(v_ver_788_, 0);
v_specialDescr_790_ = lean_ctor_get(v_ver_788_, 1);
v___x_791_ = lean_string_utf8_byte_size(v_specialDescr_790_);
v___x_792_ = lean_unsigned_to_nat(0u);
v___x_793_ = lean_nat_dec_eq(v___x_791_, v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_794_ = l_Lake_SemVerCore_toString(v_toSemVerCore_789_);
v___x_795_ = ((lean_object*)(l_Lake_StdVer_toString___closed__0));
v___x_796_ = lean_string_append(v___x_794_, v___x_795_);
v___x_797_ = lean_string_append(v___x_796_, v_specialDescr_790_);
return v___x_797_;
}
else
{
lean_object* v___x_798_; 
v___x_798_ = l_Lake_SemVerCore_toString(v_toSemVerCore_789_);
return v___x_798_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_toString___boxed(lean_object* v_ver_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lake_StdVer_toString(v_ver_799_);
lean_dec_ref(v_ver_799_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instToJson___lam__0(lean_object* v_x_803_){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = l_Lake_StdVer_toString(v_x_803_);
v___x_805_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_805_, 0, v___x_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instToJson___lam__0___boxed(lean_object* v_x_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_Lake_StdVer_instToJson___lam__0(v_x_806_);
lean_dec_ref(v_x_806_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_StdVer_instFromJson___lam__0(lean_object* v_x_810_){
_start:
{
lean_object* v___y_811_; uint8_t v___y_812_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_810_);
v___y_811_ = _res.v0;
v___y_812_ = _res.v1;
}
if (v___y_812_ == 0)
{
uint8_t v_tag_813_; 
v_tag_813_ = 0;
struct lean_results_1 _res = {v___y_811_, v_tag_813_};
return _res;
}
else
{
return l_Lake_StdVer_parse(v___y_811_);
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instFromJson___lam__0___boxed(lean_object* v_x_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l_Lake_StdVer_instFromJson___lam__0(v_x_816_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v_x_816_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorIdx___impl(lean_object* v_x_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = lean_obj_tag_nat(v_x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorIdx___impl___boxed(lean_object* v_x_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l_Lake_ToolchainVer_ctorIdx___impl(v_x_828_);
lean_dec_ref(v_x_828_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim___redArg(lean_object* v_t_830_, lean_object* v_k_831_){
_start:
{
switch(lean_ptr_tag(v_t_830_))
{
case 1:
{
lean_object* v_date_832_; lean_object* v_rev_833_; lean_object* v___x_834_; 
v_date_832_ = lean_ctor_get(v_t_830_, 0);
lean_inc_ref(v_date_832_);
v_rev_833_ = lean_ctor_get(v_t_830_, 1);
lean_inc(v_rev_833_);
lean_dec_ref_known(v_t_830_, 2);
v___x_834_ = lean_apply_2(v_k_831_, v_date_832_, v_rev_833_);
return v___x_834_;
}
case 2:
{
lean_object* v_n_835_; lean_object* v___x_836_; 
v_n_835_ = lean_ctor_get(v_t_830_, 0);
lean_inc(v_n_835_);
lean_dec_ref_known(v_t_830_, 1);
v___x_836_ = lean_apply_1(v_k_831_, v_n_835_);
return v___x_836_;
}
default: 
{
lean_object* v_ver_837_; lean_object* v___x_838_; 
v_ver_837_ = lean_ctor_get(v_t_830_, 0);
lean_inc_ref(v_ver_837_);
lean_dec_ref(v_t_830_);
v___x_838_ = lean_apply_1(v_k_831_, v_ver_837_);
return v___x_838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim(lean_object* v_motive_839_, lean_object* v_ctorIdx_840_, lean_object* v_t_841_, lean_object* v_h_842_, lean_object* v_k_843_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_841_, v_k_843_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim___boxed(lean_object* v_motive_845_, lean_object* v_ctorIdx_846_, lean_object* v_t_847_, lean_object* v_h_848_, lean_object* v_k_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l_Lake_ToolchainVer_ctorElim(v_motive_845_, v_ctorIdx_846_, v_t_847_, v_h_848_, v_k_849_);
lean_dec(v_ctorIdx_846_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release_elim___redArg(lean_object* v_t_851_, lean_object* v_release_852_){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_851_, v_release_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release_elim(lean_object* v_motive_854_, lean_object* v_t_855_, lean_object* v_h_856_, lean_object* v_release_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_855_, v_release_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly_elim___redArg(lean_object* v_t_859_, lean_object* v_nightly_860_){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_859_, v_nightly_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly_elim(lean_object* v_motive_862_, lean_object* v_t_863_, lean_object* v_h_864_, lean_object* v_nightly_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_863_, v_nightly_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr_elim___redArg(lean_object* v_t_867_, lean_object* v_pr_868_){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_867_, v_pr_868_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr_elim(lean_object* v_motive_870_, lean_object* v_t_871_, lean_object* v_h_872_, lean_object* v_pr_873_){
_start:
{
lean_object* v___x_874_; 
v___x_874_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_871_, v_pr_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other_elim___redArg(lean_object* v_t_875_, lean_object* v_other_876_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_875_, v_other_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other_elim(lean_object* v_motive_878_, lean_object* v_t_879_, lean_object* v_h_880_, lean_object* v_other_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_879_, v_other_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_casesOn___override___redArg(lean_object* v_t_883_, lean_object* v_release_884_, lean_object* v_nightly_885_, lean_object* v_pr_886_, lean_object* v_other_887_){
_start:
{
switch(lean_ptr_tag(v_t_883_))
{
case 0:
{
lean_object* v_ver_888_; lean_object* v___x_889_; 
lean_dec(v_other_887_);
lean_dec(v_pr_886_);
lean_dec(v_nightly_885_);
v_ver_888_ = lean_ctor_get(v_t_883_, 1);
lean_inc_ref(v_ver_888_);
lean_dec_ref_known(v_t_883_, 2);
v___x_889_ = lean_apply_1(v_release_884_, v_ver_888_);
return v___x_889_;
}
case 1:
{
lean_object* v_date_890_; lean_object* v_rev_891_; lean_object* v___x_892_; 
lean_dec(v_other_887_);
lean_dec(v_pr_886_);
lean_dec(v_release_884_);
v_date_890_ = lean_ctor_get(v_t_883_, 1);
lean_inc_ref(v_date_890_);
v_rev_891_ = lean_ctor_get(v_t_883_, 2);
lean_inc(v_rev_891_);
lean_dec_ref_known(v_t_883_, 3);
v___x_892_ = lean_apply_2(v_nightly_885_, v_date_890_, v_rev_891_);
return v___x_892_;
}
case 2:
{
lean_object* v_n_893_; lean_object* v___x_894_; 
lean_dec(v_other_887_);
lean_dec(v_nightly_885_);
lean_dec(v_release_884_);
v_n_893_ = lean_ctor_get(v_t_883_, 1);
lean_inc(v_n_893_);
lean_dec_ref_known(v_t_883_, 2);
v___x_894_ = lean_apply_1(v_pr_886_, v_n_893_);
return v___x_894_;
}
case 3:
{
lean_object* v_v_895_; lean_object* v___x_896_; 
lean_dec(v_pr_886_);
lean_dec(v_nightly_885_);
lean_dec(v_release_884_);
v_v_895_ = lean_ctor_get(v_t_883_, 1);
lean_inc_ref(v_v_895_);
lean_dec_ref_known(v_t_883_, 2);
v___x_896_ = lean_apply_1(v_other_887_, v_v_895_);
return v___x_896_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_casesOn___override(lean_object* v_motive_897_, lean_object* v_t_898_, lean_object* v_release_899_, lean_object* v_nightly_900_, lean_object* v_pr_901_, lean_object* v_other_902_){
_start:
{
switch(lean_ptr_tag(v_t_898_))
{
case 0:
{
lean_object* v_ver_903_; lean_object* v___x_904_; 
lean_dec(v_other_902_);
lean_dec(v_pr_901_);
lean_dec(v_nightly_900_);
v_ver_903_ = lean_ctor_get(v_t_898_, 1);
lean_inc_ref(v_ver_903_);
lean_dec_ref_known(v_t_898_, 2);
v___x_904_ = lean_apply_1(v_release_899_, v_ver_903_);
return v___x_904_;
}
case 1:
{
lean_object* v_date_905_; lean_object* v_rev_906_; lean_object* v___x_907_; 
lean_dec(v_other_902_);
lean_dec(v_pr_901_);
lean_dec(v_release_899_);
v_date_905_ = lean_ctor_get(v_t_898_, 1);
lean_inc_ref(v_date_905_);
v_rev_906_ = lean_ctor_get(v_t_898_, 2);
lean_inc(v_rev_906_);
lean_dec_ref_known(v_t_898_, 3);
v___x_907_ = lean_apply_2(v_nightly_900_, v_date_905_, v_rev_906_);
return v___x_907_;
}
case 2:
{
lean_object* v_n_908_; lean_object* v___x_909_; 
lean_dec(v_other_902_);
lean_dec(v_nightly_900_);
lean_dec(v_release_899_);
v_n_908_ = lean_ctor_get(v_t_898_, 1);
lean_inc(v_n_908_);
lean_dec_ref_known(v_t_898_, 2);
v___x_909_ = lean_apply_1(v_pr_901_, v_n_908_);
return v___x_909_;
}
case 3:
{
lean_object* v_v_910_; lean_object* v___x_911_; 
lean_dec(v_pr_901_);
lean_dec(v_nightly_900_);
lean_dec(v_release_899_);
v_v_910_ = lean_ctor_get(v_t_898_, 1);
lean_inc_ref(v_v_910_);
lean_dec_ref_known(v_t_898_, 2);
v___x_911_ = lean_apply_1(v_other_902_, v_v_910_);
return v___x_911_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release___override(lean_object* v_ver_913_){
_start:
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_914_ = ((lean_object*)(l_Lake_ToolchainVer_release___override___closed__0));
v___x_915_ = l_Lake_StdVer_toString(v_ver_913_);
v___x_916_ = lean_string_append(v___x_914_, v___x_915_);
lean_dec_ref(v___x_915_);
v___x_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
lean_ctor_set(v___x_917_, 1, v_ver_913_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly___override(lean_object* v_date_920_, lean_object* v_rev_921_){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___y_926_; 
v___x_922_ = ((lean_object*)(l_Lake_ToolchainVer_nightly___override___closed__0));
v___x_923_ = l_Lake_Date_toString(v_date_920_);
v___x_924_ = lean_string_append(v___x_922_, v___x_923_);
lean_dec_ref(v___x_923_);
if (!lean_is_scalar(v_rev_921_))
{
lean_object* v_val_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v_val_930_ = lean_ctor_get(v_rev_921_, 0);
v___x_931_ = ((lean_object*)(l_Lake_ToolchainVer_nightly___override___closed__1));
v___x_932_ = l_Nat_reprFast(v_val_930_);
v___x_933_ = lean_string_append(v___x_931_, v___x_932_);
lean_dec_ref(v___x_932_);
v___y_926_ = v___x_933_;
goto v___jp_925_;
}
else
{
lean_object* v___x_929_; 
v___x_929_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___y_926_ = v___x_929_;
goto v___jp_925_;
}
v___jp_925_:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = lean_string_append(v___x_924_, v___y_926_);
lean_dec_ref(v___y_926_);
v___x_928_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
lean_ctor_set(v___x_928_, 1, v_date_920_);
lean_ctor_set(v___x_928_, 2, v_rev_921_);
return v___x_928_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr___override(lean_object* v_n_935_){
_start:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_936_ = ((lean_object*)(l_Lake_ToolchainVer_pr___override___closed__0));
v___x_937_ = l_Nat_reprFast(v_n_935_);
v___x_938_ = lean_string_append(v___x_936_, v___x_937_);
lean_dec_ref(v___x_937_);
v___x_939_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
lean_ctor_set(v___x_939_, 1, v_n_935_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other___override(lean_object* v_v_940_){
_start:
{
lean_object* v___x_941_; 
lean_inc_ref(v_v_940_);
v___x_941_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_941_, 0, v_v_940_);
lean_ctor_set(v___x_941_, 1, v_v_940_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_toString___override(lean_object* v_x_942_){
_start:
{
lean_object* v_toString_943_; 
v_toString_943_ = lean_ctor_get(v_x_942_, 0);
lean_inc_ref(v_toString_943_);
return v_toString_943_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_toString___override___boxed(lean_object* v_x_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_Lake_ToolchainVer_toString___override(v_x_944_);
lean_dec_ref(v_x_944_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(lean_object* v_x_952_, lean_object* v_x_953_){
_start:
{
if (!lean_is_scalar(v_x_952_))
{
lean_object* v_val_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_966_; 
v_val_955_ = lean_ctor_get(v_x_952_, 0);
v_isSharedCheck_966_ = !lean_is_exclusive(v_x_952_);
if (v_isSharedCheck_966_ == 0)
{
v___x_957_ = v_x_952_;
v_isShared_958_ = v_isSharedCheck_966_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_val_955_);
lean_dec(v_x_952_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_966_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_962_; 
v___x_959_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__3));
v___x_960_ = l_Nat_reprFast(v_val_955_);
lean_dec(v_val_955_);
if (v_isShared_958_ == 0)
{
lean_ctor_set_tag(v___x_957_, 3);
lean_ctor_set(v___x_957_, 0, v___x_960_);
v___x_962_ = v___x_957_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v___x_960_);
v___x_962_ = v_reuseFailAlloc_965_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_959_);
lean_ctor_set(v___x_963_, 1, v___x_962_);
v___x_964_ = l_Repr_addAppParen(v___x_963_, v_x_953_);
return v___x_964_;
}
}
}
else
{
lean_object* v___x_954_; 
v___x_954_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__1));
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___boxed(lean_object* v_x_967_, lean_object* v_x_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(v_x_967_, v_x_968_);
lean_dec(v_x_968_);
return v_res_969_;
}
}
static lean_object* _init_l_Lake_instReprToolchainVer_repr___closed__3(void){
_start:
{
lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_976_ = lean_unsigned_to_nat(2u);
v___x_977_ = lean_nat_to_int(v___x_976_);
return v___x_977_;
}
}
static lean_object* _init_l_Lake_instReprToolchainVer_repr___closed__4(void){
_start:
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_nat_to_int(v___x_978_);
return v___x_979_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprToolchainVer_repr(lean_object* v_x_998_, lean_object* v_prec_999_){
_start:
{
switch(lean_ptr_tag(v_x_998_))
{
case 0:
{
lean_object* v_ver_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1019_; 
v_ver_1000_ = lean_ctor_get(v_x_998_, 1);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1019_ == 0)
{
lean_object* v_unused_1020_; 
v_unused_1020_ = lean_ctor_get(v_x_998_, 0);
lean_dec(v_unused_1020_);
v___x_1002_ = v_x_998_;
v_isShared_1003_ = v_isSharedCheck_1019_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_ver_1000_);
lean_dec(v_x_998_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1019_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___y_1005_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1015_ = lean_unsigned_to_nat(1024u);
v___x_1016_ = lean_nat_dec_le(v___x_1015_, v_prec_999_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1005_ = v___x_1017_;
goto v___jp_1004_;
}
else
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1005_ = v___x_1018_;
goto v___jp_1004_;
}
v___jp_1004_:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1009_; 
v___x_1006_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__2));
v___x_1007_ = l_Lake_instReprStdVer_repr___redArg(v_ver_1000_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 5);
lean_ctor_set(v___x_1002_, 1, v___x_1007_);
lean_ctor_set(v___x_1002_, 0, v___x_1006_);
v___x_1009_ = v___x_1002_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v___x_1007_);
v___x_1009_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; uint8_t v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
lean_inc(v___y_1005_);
v___x_1010_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___y_1005_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
v___x_1011_ = 0;
v___x_1012_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1012_, 0, v___x_1010_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*1, v___x_1011_);
v___x_1013_ = l_Repr_addAppParen(v___x_1012_, v_prec_999_);
return v___x_1013_;
}
}
}
}
case 1:
{
lean_object* v_date_1021_; lean_object* v_rev_1022_; lean_object* v___y_1024_; lean_object* v___x_1037_; uint8_t v___x_1038_; 
v_date_1021_ = lean_ctor_get(v_x_998_, 1);
lean_inc_ref(v_date_1021_);
v_rev_1022_ = lean_ctor_get(v_x_998_, 2);
lean_inc(v_rev_1022_);
lean_dec_ref_known(v_x_998_, 3);
v___x_1037_ = lean_unsigned_to_nat(1024u);
v___x_1038_ = lean_nat_dec_le(v___x_1037_, v_prec_999_);
if (v___x_1038_ == 0)
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1024_ = v___x_1039_;
goto v___jp_1023_;
}
else
{
lean_object* v___x_1040_; 
v___x_1040_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1024_ = v___x_1040_;
goto v___jp_1023_;
}
v___jp_1023_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1025_ = lean_box(1);
v___x_1026_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__7));
v___x_1027_ = lean_unsigned_to_nat(1024u);
v___x_1028_ = l_Lake_instReprDate_repr___redArg(v_date_1021_);
lean_dec_ref(v_date_1021_);
v___x_1029_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1026_);
lean_ctor_set(v___x_1029_, 1, v___x_1028_);
v___x_1030_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
lean_ctor_set(v___x_1030_, 1, v___x_1025_);
v___x_1031_ = l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(v_rev_1022_, v___x_1027_);
v___x_1032_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1030_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
lean_inc(v___y_1024_);
v___x_1033_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___y_1024_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
v___x_1034_ = 0;
v___x_1035_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1035_, 0, v___x_1033_);
lean_ctor_set_uint8(v___x_1035_, sizeof(void*)*1, v___x_1034_);
v___x_1036_ = l_Repr_addAppParen(v___x_1035_, v_prec_999_);
return v___x_1036_;
}
}
case 2:
{
lean_object* v_n_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1061_; 
v_n_1041_ = lean_ctor_get(v_x_998_, 1);
v_isSharedCheck_1061_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1061_ == 0)
{
lean_object* v_unused_1062_; 
v_unused_1062_ = lean_ctor_get(v_x_998_, 0);
lean_dec(v_unused_1062_);
v___x_1043_ = v_x_998_;
v_isShared_1044_ = v_isSharedCheck_1061_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_n_1041_);
lean_dec(v_x_998_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1061_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___y_1046_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v___x_1057_ = lean_unsigned_to_nat(1024u);
v___x_1058_ = lean_nat_dec_le(v___x_1057_, v_prec_999_);
if (v___x_1058_ == 0)
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1046_ = v___x_1059_;
goto v___jp_1045_;
}
else
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1046_ = v___x_1060_;
goto v___jp_1045_;
}
v___jp_1045_:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1051_; 
v___x_1047_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__10));
v___x_1048_ = l_Nat_reprFast(v_n_1041_);
lean_dec(v_n_1041_);
v___x_1049_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
if (v_isShared_1044_ == 0)
{
lean_ctor_set_tag(v___x_1043_, 5);
lean_ctor_set(v___x_1043_, 1, v___x_1049_);
lean_ctor_set(v___x_1043_, 0, v___x_1047_);
v___x_1051_ = v___x_1043_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v___x_1047_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1052_; uint8_t v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
lean_inc(v___y_1046_);
v___x_1052_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___y_1046_);
lean_ctor_set(v___x_1052_, 1, v___x_1051_);
v___x_1053_ = 0;
v___x_1054_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1054_, 0, v___x_1052_);
lean_ctor_set_uint8(v___x_1054_, sizeof(void*)*1, v___x_1053_);
v___x_1055_ = l_Repr_addAppParen(v___x_1054_, v_prec_999_);
return v___x_1055_;
}
}
}
}
case 3:
{
lean_object* v_v_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1083_; 
v_v_1063_ = lean_ctor_get(v_x_998_, 1);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1083_ == 0)
{
lean_object* v_unused_1084_; 
v_unused_1084_ = lean_ctor_get(v_x_998_, 0);
lean_dec(v_unused_1084_);
v___x_1065_ = v_x_998_;
v_isShared_1066_ = v_isSharedCheck_1083_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_v_1063_);
lean_dec(v_x_998_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1083_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v___y_1068_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = lean_unsigned_to_nat(1024u);
v___x_1080_ = lean_nat_dec_le(v___x_1079_, v_prec_999_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1068_ = v___x_1081_;
goto v___jp_1067_;
}
else
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1068_ = v___x_1082_;
goto v___jp_1067_;
}
v___jp_1067_:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1073_; 
v___x_1069_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__13));
v___x_1070_ = l_String_quote(v_v_1063_);
v___x_1071_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1070_);
if (v_isShared_1066_ == 0)
{
lean_ctor_set_tag(v___x_1065_, 5);
lean_ctor_set(v___x_1065_, 1, v___x_1071_);
lean_ctor_set(v___x_1065_, 0, v___x_1069_);
v___x_1073_ = v___x_1065_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_1069_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v___x_1071_);
v___x_1073_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
lean_object* v___x_1074_; uint8_t v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
lean_inc(v___y_1068_);
v___x_1074_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___y_1068_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = 0;
v___x_1076_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1076_, 0, v___x_1074_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1, v___x_1075_);
v___x_1077_ = l_Repr_addAppParen(v___x_1076_, v_prec_999_);
return v___x_1077_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprToolchainVer_repr___boxed(lean_object* v_x_1085_, lean_object* v_prec_1086_){
_start:
{
lean_object* v_res_1087_; 
v_res_1087_ = l_Lake_instReprToolchainVer_repr(v_x_1085_, v_prec_1086_);
lean_dec(v_prec_1086_);
return v_res_1087_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqToolchainVer_decEq(lean_object* v_x_1090_, lean_object* v_x_1091_){
_start:
{
switch(lean_ptr_tag(v_x_1090_))
{
case 0:
{
if (lean_ptr_tag(v_x_1091_) == 0)
{
lean_object* v_ver_1092_; lean_object* v_ver_1093_; uint8_t v___x_1094_; 
v_ver_1092_ = lean_ctor_get(v_x_1090_, 1);
lean_inc_ref(v_ver_1092_);
lean_dec_ref_known(v_x_1090_, 2);
v_ver_1093_ = lean_ctor_get(v_x_1091_, 1);
lean_inc_ref(v_ver_1093_);
lean_dec_ref_known(v_x_1091_, 2);
v___x_1094_ = l_Lake_instDecidableEqStdVer_decEq(v_ver_1092_, v_ver_1093_);
lean_dec_ref(v_ver_1093_);
lean_dec_ref(v_ver_1092_);
return v___x_1094_;
}
else
{
uint8_t v___x_1095_; 
lean_dec_ref_known(v_x_1090_, 2);
lean_dec_ref(v_x_1091_);
v___x_1095_ = 0;
return v___x_1095_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_1091_) == 1)
{
lean_object* v_date_1096_; lean_object* v_rev_1097_; lean_object* v_date_1098_; lean_object* v_rev_1099_; uint8_t v___x_1100_; 
v_date_1096_ = lean_ctor_get(v_x_1090_, 1);
lean_inc_ref(v_date_1096_);
v_rev_1097_ = lean_ctor_get(v_x_1090_, 2);
lean_inc(v_rev_1097_);
lean_dec_ref_known(v_x_1090_, 3);
v_date_1098_ = lean_ctor_get(v_x_1091_, 1);
lean_inc_ref(v_date_1098_);
v_rev_1099_ = lean_ctor_get(v_x_1091_, 2);
lean_inc(v_rev_1099_);
lean_dec_ref_known(v_x_1091_, 3);
v___x_1100_ = l_Lake_instDecidableEqDate_decEq(v_date_1096_, v_date_1098_);
lean_dec_ref(v_date_1098_);
lean_dec_ref(v_date_1096_);
if (v___x_1100_ == 0)
{
lean_dec(v_rev_1099_);
lean_dec(v_rev_1097_);
return v___x_1100_;
}
else
{
lean_object* v___x_1101_; uint8_t v___x_1102_; 
v___x_1101_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_1102_ = l_Option_instDecidableEq___redArg(v___x_1101_, v_rev_1097_, v_rev_1099_);
return v___x_1102_;
}
}
else
{
uint8_t v___x_1103_; 
lean_dec_ref_known(v_x_1090_, 3);
lean_dec_ref(v_x_1091_);
v___x_1103_ = 0;
return v___x_1103_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_1091_) == 2)
{
lean_object* v_n_1104_; lean_object* v_n_1105_; uint8_t v___x_1106_; 
v_n_1104_ = lean_ctor_get(v_x_1090_, 1);
lean_inc(v_n_1104_);
lean_dec_ref_known(v_x_1090_, 2);
v_n_1105_ = lean_ctor_get(v_x_1091_, 1);
lean_inc(v_n_1105_);
lean_dec_ref_known(v_x_1091_, 2);
v___x_1106_ = lean_nat_dec_eq(v_n_1104_, v_n_1105_);
lean_dec(v_n_1105_);
lean_dec(v_n_1104_);
return v___x_1106_;
}
else
{
uint8_t v___x_1107_; 
lean_dec_ref_known(v_x_1090_, 2);
lean_dec_ref(v_x_1091_);
v___x_1107_ = 0;
return v___x_1107_;
}
}
case 3:
{
if (lean_ptr_tag(v_x_1091_) == 3)
{
lean_object* v_v_1108_; lean_object* v_v_1109_; uint8_t v___x_1110_; 
v_v_1108_ = lean_ctor_get(v_x_1090_, 1);
lean_inc_ref(v_v_1108_);
lean_dec_ref_known(v_x_1090_, 2);
v_v_1109_ = lean_ctor_get(v_x_1091_, 1);
lean_inc_ref(v_v_1109_);
lean_dec_ref_known(v_x_1091_, 2);
v___x_1110_ = lean_string_dec_eq(v_v_1108_, v_v_1109_);
lean_dec_ref(v_v_1109_);
lean_dec_ref(v_v_1108_);
return v___x_1110_;
}
else
{
uint8_t v___x_1111_; 
lean_dec_ref_known(v_x_1090_, 2);
lean_dec_ref(v_x_1091_);
v___x_1111_ = 0;
return v___x_1111_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqToolchainVer_decEq___boxed(lean_object* v_x_1112_, lean_object* v_x_1113_){
_start:
{
uint8_t v_res_1114_; lean_object* v_r_1115_; 
v_res_1114_ = l_Lake_instDecidableEqToolchainVer_decEq(v_x_1112_, v_x_1113_);
v_r_1115_ = lean_box(v_res_1114_);
return v_r_1115_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqToolchainVer(lean_object* v_x_1116_, lean_object* v_x_1117_){
_start:
{
uint8_t v___x_1118_; 
v___x_1118_ = l_Lake_instDecidableEqToolchainVer_decEq(v_x_1116_, v_x_1117_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqToolchainVer___boxed(lean_object* v_x_1119_, lean_object* v_x_1120_){
_start:
{
uint8_t v_res_1121_; lean_object* v_r_1122_; 
v_res_1121_ = l_Lake_instDecidableEqToolchainVer(v_x_1119_, v_x_1120_);
v_r_1122_ = lean_box(v_res_1121_);
return v_r_1122_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(lean_object* v_s_1126_){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1127_ = lean_string_utf8_byte_size(v_s_1126_);
v___x_1128_ = lean_unsigned_to_nat(8u);
v___x_1129_ = lean_nat_dec_le(v___x_1128_, v___x_1127_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; 
lean_dec_ref(v_s_1126_);
v___x_1130_ = lean_box(0);
return v___x_1130_;
}
else
{
lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; 
v___x_1131_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg___closed__0));
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = lean_string_memcmp(v_s_1126_, v___x_1131_, v___x_1132_, v___x_1132_, v___x_1128_);
if (v___x_1133_ == 0)
{
lean_object* v___x_1134_; 
lean_dec_ref(v_s_1126_);
v___x_1134_ = lean_box(0);
return v___x_1134_;
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_inc_ref(v_s_1126_);
v___x_1135_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1135_, 0, v_s_1126_);
lean_ctor_set(v___x_1135_, 1, v___x_1132_);
lean_ctor_set(v___x_1135_, 2, v___x_1127_);
v___x_1136_ = l_String_Slice_pos_x21(v___x_1135_, v___x_1128_);
lean_dec_ref_known(v___x_1135_, 3);
v___x_1137_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1137_, 0, v_s_1126_);
lean_ctor_set(v___x_1137_, 1, v___x_1136_);
lean_ctor_set(v___x_1137_, 2, v___x_1127_);
v___x_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
return v___x_1138_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0(lean_object* v_s_1139_, lean_object* v_pat_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(v_s_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___boxed(lean_object* v_s_1142_, lean_object* v_pat_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0(v_s_1142_, v_pat_1143_);
lean_dec_ref(v_pat_1143_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(lean_object* v_s_1145_){
_start:
{
lean_object* v___x_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1146_ = lean_string_utf8_byte_size(v_s_1145_);
v___x_1147_ = lean_unsigned_to_nat(16u);
v___x_1148_ = lean_nat_dec_le(v___x_1147_, v___x_1146_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; 
lean_dec_ref(v_s_1145_);
v___x_1149_ = lean_box(0);
return v___x_1149_;
}
else
{
lean_object* v___x_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v___x_1150_ = ((lean_object*)(l_Lake_ToolchainVer_defaultOrigin___closed__0));
v___x_1151_ = lean_unsigned_to_nat(0u);
v___x_1152_ = lean_string_memcmp(v_s_1145_, v___x_1150_, v___x_1151_, v___x_1151_, v___x_1147_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
lean_dec_ref(v_s_1145_);
v___x_1153_ = lean_box(0);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
lean_inc_ref(v_s_1145_);
v___x_1154_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1154_, 0, v_s_1145_);
lean_ctor_set(v___x_1154_, 1, v___x_1151_);
lean_ctor_set(v___x_1154_, 2, v___x_1146_);
v___x_1155_ = l_String_Slice_pos_x21(v___x_1154_, v___x_1147_);
lean_dec_ref_known(v___x_1154_, 3);
v___x_1156_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1156_, 0, v_s_1145_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
lean_ctor_set(v___x_1156_, 2, v___x_1146_);
v___x_1157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
return v___x_1157_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1(lean_object* v_s_1158_, lean_object* v_pat_1159_){
_start:
{
lean_object* v___x_1160_; 
v___x_1160_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(v_s_1158_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___boxed(lean_object* v_s_1161_, lean_object* v_pat_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1(v_s_1161_, v_pat_1162_);
lean_dec_ref(v_pat_1162_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(lean_object* v_s_1165_){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; uint8_t v___x_1168_; 
v___x_1166_ = lean_string_utf8_byte_size(v_s_1165_);
v___x_1167_ = lean_unsigned_to_nat(11u);
v___x_1168_ = lean_nat_dec_le(v___x_1167_, v___x_1166_);
if (v___x_1168_ == 0)
{
lean_object* v___x_1169_; 
lean_dec_ref(v_s_1165_);
v___x_1169_ = lean_box(0);
return v___x_1169_;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; 
v___x_1170_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg___closed__0));
v___x_1171_ = lean_unsigned_to_nat(0u);
v___x_1172_ = lean_string_memcmp(v_s_1165_, v___x_1170_, v___x_1171_, v___x_1171_, v___x_1167_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; 
lean_dec_ref(v_s_1165_);
v___x_1173_ = lean_box(0);
return v___x_1173_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
lean_inc_ref(v_s_1165_);
v___x_1174_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1174_, 0, v_s_1165_);
lean_ctor_set(v___x_1174_, 1, v___x_1171_);
lean_ctor_set(v___x_1174_, 2, v___x_1166_);
v___x_1175_ = l_String_Slice_pos_x21(v___x_1174_, v___x_1167_);
lean_dec_ref_known(v___x_1174_, 3);
v___x_1176_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1176_, 0, v_s_1165_);
lean_ctor_set(v___x_1176_, 1, v___x_1175_);
lean_ctor_set(v___x_1176_, 2, v___x_1166_);
v___x_1177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
return v___x_1177_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3(lean_object* v_s_1178_, lean_object* v_pat_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(v_s_1178_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___boxed(lean_object* v_s_1181_, lean_object* v_pat_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3(v_s_1181_, v_pat_1182_);
lean_dec_ref(v_pat_1182_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(lean_object* v___x_1184_, lean_object* v_ver_1185_, lean_object* v_a_1186_, lean_object* v_b_1187_){
_start:
{
uint8_t v_decide_1188_; 
v_decide_1188_ = lean_nat_dec_eq(v_a_1186_, v___x_1184_);
if (v_decide_1188_ == 0)
{
uint32_t v___x_1189_; uint32_t v___x_1190_; uint8_t v___x_1191_; 
v___x_1189_ = lean_string_utf8_get_fast(v_ver_1185_, v_a_1186_);
v___x_1190_ = 58;
v___x_1191_ = lean_uint32_dec_eq(v___x_1189_, v___x_1190_);
if (v___x_1191_ == 0)
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = lean_box(0);
v___x_1193_ = lean_string_utf8_next_fast(v_ver_1185_, v_a_1186_);
lean_dec(v_a_1186_);
v_a_1186_ = v___x_1193_;
v_b_1187_ = v___x_1192_;
goto _start;
}
else
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1195_, 0, v_a_1186_);
return v___x_1195_;
}
}
else
{
lean_dec(v_a_1186_);
lean_inc(v_b_1187_);
return v_b_1187_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg___boxed(lean_object* v___x_1196_, lean_object* v_ver_1197_, lean_object* v_a_1198_, lean_object* v_b_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(v___x_1196_, v_ver_1197_, v_a_1198_, v_b_1199_);
lean_dec(v_b_1199_);
lean_dec_ref(v_ver_1197_);
lean_dec(v___x_1196_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(lean_object* v___x_1201_, lean_object* v_rest_1202_, lean_object* v_a_1203_, lean_object* v_b_1204_){
_start:
{
uint8_t v_decide_1205_; 
v_decide_1205_ = lean_nat_dec_eq(v_a_1203_, v___x_1201_);
if (v_decide_1205_ == 0)
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1206_ = lean_string_utf8_next_fast(v_rest_1202_, v_a_1203_);
lean_dec(v_a_1203_);
v___x_1207_ = lean_unsigned_to_nat(1u);
v___x_1208_ = lean_nat_add(v_b_1204_, v___x_1207_);
lean_dec(v_b_1204_);
v_a_1203_ = v___x_1206_;
v_b_1204_ = v___x_1208_;
goto _start;
}
else
{
lean_dec(v_a_1203_);
return v_b_1204_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg___boxed(lean_object* v___x_1210_, lean_object* v_rest_1211_, lean_object* v_a_1212_, lean_object* v_b_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(v___x_1210_, v_rest_1211_, v_a_1212_, v_b_1213_);
lean_dec_ref(v_rest_1211_);
lean_dec(v___x_1210_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofString(lean_object* v_ver_1217_){
_start:
{
lean_object* v___y_1219_; lean_object* v___y_1220_; lean_object* v___y_1221_; lean_object* v___y_1222_; uint8_t v___y_1223_; lean_object* v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; lean_object* v___y_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; lean_object* v___y_1267_; lean_object* v_fst_1313_; lean_object* v_snd_1314_; lean_object* v___y_1335_; lean_object* v_searcher_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v_searcher_1343_ = lean_unsigned_to_nat(0u);
v___x_1344_ = lean_string_utf8_byte_size(v_ver_1217_);
v___x_1345_ = lean_box(0);
v___x_1346_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(v___x_1344_, v_ver_1217_, v_searcher_1343_, v___x_1345_);
if (!lean_is_scalar(v___x_1346_))
{
lean_object* v_val_1347_; 
v_val_1347_ = lean_ctor_get(v___x_1346_, 0);
lean_inc(v_val_1347_);
lean_dec_ref_known(v___x_1346_, 1);
v___y_1335_ = v_val_1347_;
goto v___jp_1334_;
}
else
{
v___y_1335_ = v___x_1344_;
goto v___jp_1334_;
}
v___jp_1218_:
{
if (v___y_1223_ == 0)
{
lean_object* v___x_1224_; 
v___x_1224_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(v___y_1222_);
if (lean_obj_tag(v___x_1224_) == 1)
{
lean_object* v_val_1225_; lean_object* v_startInclusive_1226_; lean_object* v_endExclusive_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v_val_1225_ = lean_ctor_get(v___x_1224_, 0);
lean_inc(v_val_1225_);
lean_dec_ref_known(v___x_1224_, 1);
v_startInclusive_1226_ = lean_ctor_get(v_val_1225_, 1);
v_endExclusive_1227_ = lean_ctor_get(v_val_1225_, 2);
v___x_1228_ = lean_nat_sub(v_endExclusive_1227_, v_startInclusive_1226_);
v___x_1229_ = lean_nat_dec_eq(v___x_1228_, v___y_1221_);
lean_dec(v___x_1228_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1230_ = ((lean_object*)(l_Lake_ToolchainVer_ofString___closed__0));
v___x_1231_ = lean_unsigned_to_nat(8u);
v___x_1232_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1230_);
lean_ctor_set(v___x_1232_, 1, v___y_1221_);
lean_ctor_set(v___x_1232_, 2, v___x_1231_);
v___x_1233_ = l_String_Slice_beq(v_val_1225_, v___x_1232_);
lean_dec_ref_known(v___x_1232_, 3);
lean_dec(v_val_1225_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; 
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_inc_ref(v_ver_1217_);
v___x_1234_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1234_, 0, v_ver_1217_);
lean_ctor_set(v___x_1234_, 1, v_ver_1217_);
return v___x_1234_;
}
else
{
lean_object* v___x_1235_; 
lean_dec_ref(v_ver_1217_);
v___x_1235_ = l_Lake_ToolchainVer_nightly___override(v___y_1219_, v___y_1220_);
return v___x_1235_;
}
}
else
{
lean_object* v___x_1236_; 
lean_dec(v_val_1225_);
lean_dec(v___y_1221_);
lean_dec_ref(v_ver_1217_);
v___x_1236_ = l_Lake_ToolchainVer_nightly___override(v___y_1219_, v___y_1220_);
return v___x_1236_;
}
}
else
{
lean_object* v___x_1237_; 
lean_dec(v___x_1224_);
lean_dec(v___y_1221_);
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_inc_ref(v_ver_1217_);
v___x_1237_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1237_, 0, v_ver_1217_);
lean_ctor_set(v___x_1237_, 1, v_ver_1217_);
return v___x_1237_;
}
}
else
{
lean_object* v___x_1238_; 
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
lean_dec_ref(v_ver_1217_);
v___x_1238_ = l_Lake_ToolchainVer_nightly___override(v___y_1219_, v___y_1220_);
return v___x_1238_;
}
}
v___jp_1239_:
{
lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
lean_dec_ref(v___y_1245_);
v___x_1249_ = lean_unsigned_to_nat(0u);
lean_inc(v___y_1243_);
v___x_1250_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(v___y_1246_, v___y_1240_, v___x_1249_, v___y_1243_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1246_);
v___x_1251_ = lean_nat_dec_le(v___x_1250_, v___y_1242_);
lean_dec(v___y_1242_);
lean_dec(v___x_1250_);
if (v___x_1251_ == 0)
{
if (!lean_is_scalar(v___y_1248_))
{
v___y_1219_ = v___y_1241_;
v___y_1220_ = v___y_1248_;
v___y_1221_ = v___y_1243_;
v___y_1222_ = v___y_1244_;
v___y_1223_ = v___y_1247_;
goto v___jp_1218_;
}
else
{
lean_object* v___x_1252_; 
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1241_);
lean_inc_ref(v_ver_1217_);
v___x_1252_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1252_, 0, v_ver_1217_);
lean_ctor_set(v___x_1252_, 1, v_ver_1217_);
return v___x_1252_;
}
}
else
{
v___y_1219_ = v___y_1241_;
v___y_1220_ = v___y_1248_;
v___y_1221_ = v___y_1243_;
v___y_1222_ = v___y_1244_;
v___y_1223_ = v___y_1247_;
goto v___jp_1218_;
}
}
v___jp_1253_:
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_box(0);
v___y_1240_ = v___y_1255_;
v___y_1241_ = v___y_1254_;
v___y_1242_ = v___y_1256_;
v___y_1243_ = v___y_1257_;
v___y_1244_ = v___y_1258_;
v___y_1245_ = v___y_1260_;
v___y_1246_ = v___y_1259_;
v___y_1247_ = v___y_1261_;
v___y_1248_ = v___x_1262_;
goto v___jp_1239_;
}
v___jp_1263_:
{
lean_object* v___x_1268_; 
lean_inc_ref(v___y_1267_);
v___x_1268_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(v___y_1267_);
if (lean_obj_tag(v___x_1268_) == 1)
{
lean_object* v_val_1269_; lean_object* v_rest_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
lean_dec_ref(v___y_1267_);
v_val_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_val_1269_);
lean_dec_ref_known(v___x_1268_, 1);
v_rest_1270_ = l_String_Slice_toString(v_val_1269_);
lean_dec(v_val_1269_);
v___x_1271_ = lean_unsigned_to_nat(10u);
v___x_1272_ = lean_string_utf8_byte_size(v_rest_1270_);
lean_inc_n(v___y_1264_, 3);
lean_inc_ref_n(v_rest_1270_, 2);
v___x_1273_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1273_, 0, v_rest_1270_);
lean_ctor_set(v___x_1273_, 1, v___y_1264_);
lean_ctor_set(v___x_1273_, 2, v___x_1272_);
v___x_1274_ = l_String_Slice_Pos_nextn(v___x_1273_, v___y_1264_, v___x_1271_);
lean_inc(v___x_1274_);
v___x_1275_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1275_, 0, v_rest_1270_);
lean_ctor_set(v___x_1275_, 1, v___y_1264_);
lean_ctor_set(v___x_1275_, 2, v___x_1274_);
v___x_1276_ = l_String_Slice_toString(v___x_1275_);
lean_dec_ref_known(v___x_1275_, 3);
v___x_1277_ = l_Lake_Date_ofString_x3f(v___x_1276_);
if (lean_obj_tag(v___x_1277_) == 1)
{
lean_object* v_val_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v_val_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_val_1278_);
lean_dec_ref_known(v___x_1277_, 1);
v___x_1279_ = lean_unsigned_to_nat(4u);
v___x_1280_ = lean_nat_sub(v___x_1272_, v___x_1274_);
v___x_1281_ = lean_nat_dec_le(v___x_1279_, v___x_1280_);
lean_dec(v___x_1280_);
if (v___x_1281_ == 0)
{
lean_dec(v___x_1274_);
v___y_1254_ = v_val_1278_;
v___y_1255_ = v_rest_1270_;
v___y_1256_ = v___x_1271_;
v___y_1257_ = v___y_1264_;
v___y_1258_ = v___y_1265_;
v___y_1259_ = v___x_1272_;
v___y_1260_ = v___x_1273_;
v___y_1261_ = v___y_1266_;
goto v___jp_1253_;
}
else
{
lean_object* v___x_1282_; uint8_t v___x_1283_; 
v___x_1282_ = ((lean_object*)(l_Lake_ToolchainVer_nightly___override___closed__1));
v___x_1283_ = lean_string_memcmp(v_rest_1270_, v___x_1282_, v___x_1274_, v___y_1264_, v___x_1279_);
if (v___x_1283_ == 0)
{
lean_dec(v___x_1274_);
v___y_1254_ = v_val_1278_;
v___y_1255_ = v_rest_1270_;
v___y_1256_ = v___x_1271_;
v___y_1257_ = v___y_1264_;
v___y_1258_ = v___y_1265_;
v___y_1259_ = v___x_1272_;
v___y_1260_ = v___x_1273_;
v___y_1261_ = v___y_1266_;
goto v___jp_1253_;
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
lean_inc(v___x_1274_);
lean_inc_ref_n(v_rest_1270_, 2);
v___x_1284_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1284_, 0, v_rest_1270_);
lean_ctor_set(v___x_1284_, 1, v___x_1274_);
lean_ctor_set(v___x_1284_, 2, v___x_1272_);
v___x_1285_ = l_String_Slice_pos_x21(v___x_1284_, v___x_1279_);
lean_dec_ref_known(v___x_1284_, 3);
v___x_1286_ = lean_nat_add(v___x_1274_, v___x_1285_);
lean_dec(v___x_1285_);
lean_dec(v___x_1274_);
v___x_1287_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1287_, 0, v_rest_1270_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
lean_ctor_set(v___x_1287_, 2, v___x_1272_);
v___x_1288_ = l_String_Slice_toString(v___x_1287_);
lean_dec_ref_known(v___x_1287_, 3);
v___x_1289_ = lean_string_utf8_byte_size(v___x_1288_);
lean_inc(v___y_1264_);
v___x_1290_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___y_1264_);
lean_ctor_set(v___x_1290_, 2, v___x_1289_);
v___x_1291_ = lean_string_slice_to_nat(v___x_1290_);
v___y_1240_ = v_rest_1270_;
v___y_1241_ = v_val_1278_;
v___y_1242_ = v___x_1271_;
v___y_1243_ = v___y_1264_;
v___y_1244_ = v___y_1265_;
v___y_1245_ = v___x_1273_;
v___y_1246_ = v___x_1272_;
v___y_1247_ = v___y_1266_;
v___y_1248_ = v___x_1291_;
goto v___jp_1239_;
}
}
}
else
{
lean_object* v___x_1292_; 
lean_dec(v___x_1277_);
lean_dec(v___x_1274_);
lean_dec_ref_known(v___x_1273_, 3);
lean_dec_ref(v_rest_1270_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_inc_ref(v_ver_1217_);
v___x_1292_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1292_, 0, v_ver_1217_);
lean_ctor_set(v___x_1292_, 1, v_ver_1217_);
return v___x_1292_;
}
}
else
{
lean_object* v___x_1293_; 
lean_dec(v___x_1268_);
lean_dec(v___y_1264_);
v___x_1293_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(v___y_1267_);
if (lean_obj_tag(v___x_1293_) == 1)
{
lean_object* v_val_1294_; lean_object* v___x_1295_; 
v_val_1294_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_val_1294_);
lean_dec_ref_known(v___x_1293_, 1);
v___x_1295_ = lean_string_slice_to_nat(v_val_1294_);
if (lean_obj_tag(v___x_1295_) == 1)
{
if (v___y_1266_ == 0)
{
lean_object* v_val_1296_; lean_object* v___x_1297_; uint8_t v___x_1298_; 
v_val_1296_ = lean_ctor_get(v___x_1295_, 0);
lean_inc(v_val_1296_);
lean_dec_ref_known(v___x_1295_, 1);
v___x_1297_ = ((lean_object*)(l_Lake_ToolchainVer_prOrigin___closed__0));
v___x_1298_ = lean_string_dec_eq(v___y_1265_, v___x_1297_);
lean_dec_ref(v___y_1265_);
if (v___x_1298_ == 0)
{
lean_object* v___x_1299_; 
lean_dec(v_val_1296_);
lean_inc_ref(v_ver_1217_);
v___x_1299_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1299_, 0, v_ver_1217_);
lean_ctor_set(v___x_1299_, 1, v_ver_1217_);
return v___x_1299_;
}
else
{
lean_object* v___x_1300_; 
lean_dec_ref(v_ver_1217_);
v___x_1300_ = l_Lake_ToolchainVer_pr___override(v_val_1296_);
return v___x_1300_;
}
}
else
{
lean_object* v_val_1301_; lean_object* v___x_1302_; 
lean_dec_ref(v___y_1265_);
lean_dec_ref(v_ver_1217_);
v_val_1301_ = lean_ctor_get(v___x_1295_, 0);
lean_inc(v_val_1301_);
lean_dec_ref_known(v___x_1295_, 1);
v___x_1302_ = l_Lake_ToolchainVer_pr___override(v_val_1301_);
return v___x_1302_;
}
}
else
{
lean_object* v___x_1303_; 
lean_dec(v___x_1295_);
lean_dec_ref(v___y_1265_);
lean_inc_ref(v_ver_1217_);
v___x_1303_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1303_, 0, v_ver_1217_);
lean_ctor_set(v___x_1303_, 1, v_ver_1217_);
return v___x_1303_;
}
}
else
{
lean_object* v___y_1304_; uint8_t v___y_1305_; 
lean_dec(v___x_1293_);
lean_inc_ref(v_ver_1217_);
{
struct lean_results_1 _res = l_Lake_StdVer_parse(v_ver_1217_);
v___y_1304_ = _res.v0;
v___y_1305_ = _res.v1;
}
if (v___y_1305_ == 1)
{
if (v___y_1266_ == 0)
{
lean_object* v___x_1306_; uint8_t v___x_1307_; 
v___x_1306_ = ((lean_object*)(l_Lake_ToolchainVer_defaultOrigin___closed__0));
v___x_1307_ = lean_string_dec_eq(v___y_1265_, v___x_1306_);
lean_dec_ref(v___y_1265_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; 
lean_dec(v___y_1304_);
lean_inc_ref(v_ver_1217_);
v___x_1308_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1308_, 0, v_ver_1217_);
lean_ctor_set(v___x_1308_, 1, v_ver_1217_);
return v___x_1308_;
}
else
{
lean_object* v___x_1309_; 
lean_dec_ref(v_ver_1217_);
v___x_1309_ = l_Lake_ToolchainVer_release___override(v___y_1304_);
return v___x_1309_;
}
}
else
{
lean_object* v___x_1310_; 
lean_dec_ref(v___y_1265_);
lean_dec_ref(v_ver_1217_);
v___x_1310_ = l_Lake_ToolchainVer_release___override(v___y_1304_);
return v___x_1310_;
}
}
else
{
lean_object* v___x_1311_; 
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1265_);
lean_inc_ref(v_ver_1217_);
v___x_1311_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1311_, 0, v_ver_1217_);
lean_ctor_set(v___x_1311_, 1, v_ver_1217_);
return v___x_1311_;
}
}
}
}
v___jp_1312_:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; uint8_t v_noOrigin_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1315_ = lean_string_utf8_byte_size(v_fst_1313_);
v___x_1316_ = lean_unsigned_to_nat(0u);
v_noOrigin_1317_ = lean_nat_dec_eq(v___x_1315_, v___x_1316_);
v___x_1318_ = lean_string_utf8_byte_size(v_snd_1314_);
v___x_1319_ = lean_unsigned_to_nat(1u);
v___x_1320_ = lean_nat_dec_le(v___x_1319_, v___x_1318_);
if (v___x_1320_ == 0)
{
v___y_1264_ = v___x_1316_;
v___y_1265_ = v_fst_1313_;
v___y_1266_ = v_noOrigin_1317_;
v___y_1267_ = v_snd_1314_;
goto v___jp_1263_;
}
else
{
lean_object* v___x_1321_; uint8_t v___x_1322_; 
v___x_1321_ = ((lean_object*)(l_Lake_ToolchainVer_ofString___closed__1));
v___x_1322_ = lean_string_memcmp(v_snd_1314_, v___x_1321_, v___x_1316_, v___x_1316_, v___x_1319_);
if (v___x_1322_ == 0)
{
v___y_1264_ = v___x_1316_;
v___y_1265_ = v_fst_1313_;
v___y_1266_ = v_noOrigin_1317_;
v___y_1267_ = v_snd_1314_;
goto v___jp_1263_;
}
else
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___y_1326_; uint8_t v___y_1327_; 
lean_inc_ref(v_snd_1314_);
v___x_1323_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1323_, 0, v_snd_1314_);
lean_ctor_set(v___x_1323_, 1, v___x_1316_);
lean_ctor_set(v___x_1323_, 2, v___x_1318_);
v___x_1324_ = l_String_Slice_Pos_nextn(v___x_1323_, v___x_1316_, v___x_1319_);
lean_dec_ref_known(v___x_1323_, 3);
v___x_1325_ = lean_string_utf8_extract_fast(v_snd_1314_, v___x_1324_, v___x_1318_);
lean_dec(v___x_1324_);
lean_dec_ref(v_snd_1314_);
{
struct lean_results_1 _res = l_Lake_StdVer_parse(v___x_1325_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
if (v___y_1327_ == 1)
{
if (v_noOrigin_1317_ == 0)
{
lean_object* v___x_1328_; uint8_t v___x_1329_; 
v___x_1328_ = ((lean_object*)(l_Lake_ToolchainVer_defaultOrigin___closed__0));
v___x_1329_ = lean_string_dec_eq(v_fst_1313_, v___x_1328_);
lean_dec_ref(v_fst_1313_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1330_; 
lean_dec(v___y_1326_);
lean_inc_ref(v_ver_1217_);
v___x_1330_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1330_, 0, v_ver_1217_);
lean_ctor_set(v___x_1330_, 1, v_ver_1217_);
return v___x_1330_;
}
else
{
lean_object* v___x_1331_; 
lean_dec_ref(v_ver_1217_);
v___x_1331_ = l_Lake_ToolchainVer_release___override(v___y_1326_);
return v___x_1331_;
}
}
else
{
lean_object* v___x_1332_; 
lean_dec_ref(v_fst_1313_);
lean_dec_ref(v_ver_1217_);
v___x_1332_ = l_Lake_ToolchainVer_release___override(v___y_1326_);
return v___x_1332_;
}
}
else
{
lean_object* v___x_1333_; 
lean_dec(v___y_1326_);
lean_dec_ref(v_fst_1313_);
lean_inc_ref(v_ver_1217_);
v___x_1333_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1333_, 0, v_ver_1217_);
lean_ctor_set(v___x_1333_, 1, v_ver_1217_);
return v___x_1333_;
}
}
}
}
v___jp_1334_:
{
lean_object* v___x_1336_; uint8_t v_decide_1337_; 
v___x_1336_ = lean_string_utf8_byte_size(v_ver_1217_);
v_decide_1337_ = lean_nat_dec_eq(v___y_1335_, v___x_1336_);
if (v_decide_1337_ == 0)
{
lean_object* v_pos_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v_pos_1338_ = lean_string_utf8_next_fast(v_ver_1217_, v___y_1335_);
v___x_1339_ = lean_unsigned_to_nat(0u);
v___x_1340_ = lean_string_utf8_extract_fast(v_ver_1217_, v___x_1339_, v___y_1335_);
lean_dec(v___y_1335_);
v___x_1341_ = lean_string_utf8_extract_fast(v_ver_1217_, v_pos_1338_, v___x_1336_);
v_fst_1313_ = v___x_1340_;
v_snd_1314_ = v___x_1341_;
goto v___jp_1312_;
}
else
{
lean_object* v___x_1342_; 
lean_dec(v___y_1335_);
v___x_1342_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
lean_inc_ref(v_ver_1217_);
v_fst_1313_ = v___x_1342_;
v_snd_1314_ = v_ver_1217_;
goto v___jp_1312_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2(lean_object* v___x_1348_, lean_object* v___x_1349_, lean_object* v_rest_1350_, lean_object* v_inst_1351_, lean_object* v_R_1352_, lean_object* v_a_1353_, lean_object* v_b_1354_, lean_object* v_c_1355_){
_start:
{
lean_object* v___x_1356_; 
v___x_1356_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(v___x_1348_, v_rest_1350_, v_a_1353_, v_b_1354_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___boxed(lean_object* v___x_1357_, lean_object* v___x_1358_, lean_object* v_rest_1359_, lean_object* v_inst_1360_, lean_object* v_R_1361_, lean_object* v_a_1362_, lean_object* v_b_1363_, lean_object* v_c_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2(v___x_1357_, v___x_1358_, v_rest_1359_, v_inst_1360_, v_R_1361_, v_a_1362_, v_b_1363_, v_c_1364_);
lean_dec_ref(v_rest_1359_);
lean_dec_ref(v___x_1358_);
lean_dec(v___x_1357_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4(lean_object* v___x_1366_, lean_object* v___x_1367_, lean_object* v_ver_1368_, lean_object* v_inst_1369_, lean_object* v_R_1370_, lean_object* v_a_1371_, lean_object* v_b_1372_, lean_object* v_c_1373_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(v___x_1366_, v_ver_1368_, v_a_1371_, v_b_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___boxed(lean_object* v___x_1375_, lean_object* v___x_1376_, lean_object* v_ver_1377_, lean_object* v_inst_1378_, lean_object* v_R_1379_, lean_object* v_a_1380_, lean_object* v_b_1381_, lean_object* v_c_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4(v___x_1375_, v___x_1376_, v_ver_1377_, v_inst_1378_, v_R_1379_, v_a_1380_, v_b_1381_, v_c_1382_);
lean_dec(v_b_1381_);
lean_dec_ref(v_ver_1377_);
lean_dec_ref(v___x_1376_);
lean_dec(v___x_1375_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ToolchainVer_ofFile_x3f(lean_object* v_toolchainFile_1384_){
_start:
{
lean_object* v___y_1386_; uint8_t v___y_1387_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_toolchainFile_1384_);
v___y_1386_ = _res.v0;
v___y_1387_ = _res.v1;
}
if (v___y_1387_ == 0)
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v_str_1392_; lean_object* v_startInclusive_1393_; lean_object* v_endExclusive_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; uint8_t v_tag_1398_; 
v___x_1388_ = lean_unsigned_to_nat(0u);
v___x_1389_ = lean_string_utf8_byte_size(v___y_1386_);
v___x_1390_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1390_, 0, v___y_1386_);
lean_ctor_set(v___x_1390_, 1, v___x_1388_);
lean_ctor_set(v___x_1390_, 2, v___x_1389_);
v___x_1391_ = l_String_Slice_trimAscii(v___x_1390_);
v_str_1392_ = lean_ctor_get(v___x_1391_, 0);
lean_inc_ref(v_str_1392_);
v_startInclusive_1393_ = lean_ctor_get(v___x_1391_, 1);
lean_inc(v_startInclusive_1393_);
v_endExclusive_1394_ = lean_ctor_get(v___x_1391_, 2);
lean_inc(v_endExclusive_1394_);
lean_dec_ref(v___x_1391_);
v___x_1395_ = lean_string_utf8_extract_fast(v_str_1392_, v_startInclusive_1393_, v_endExclusive_1394_);
lean_dec(v_endExclusive_1394_);
lean_dec(v_startInclusive_1393_);
lean_dec_ref(v_str_1392_);
v___x_1396_ = l_Lake_ToolchainVer_ofString(v___x_1395_);
v___x_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1396_);
v_tag_1398_ = 0;
struct lean_results_1 _res = {v___x_1397_, v_tag_1398_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1386_) == 11)
{
lean_object* v___x_1399_; uint8_t v_tag_1400_; 
lean_dec_ref_known(v___y_1386_, 2);
v___x_1399_ = lean_box(0);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v___x_1399_, v_tag_1400_};
return _res;
}
else
{
uint8_t v_tag_1401_; 
v_tag_1401_ = 1;
struct lean_results_1 _res = {v___y_1386_, v_tag_1401_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofFile_x3f___boxed(lean_object* v_toolchainFile_1402_, lean_object* v_a_1403_){
_start:
{
lean_object* v_res_1404_; 
{
struct lean_results_1 _res = l_Lake_ToolchainVer_ofFile_x3f(v_toolchainFile_1402_);
v_res_1404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1404_, 0, _res.v0);
}
lean_dec_ref(v_toolchainFile_1402_);
return v_res_1404_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ToolchainVer_ofDir_x3f(lean_object* v_dir_1405_){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___y_1409_; uint8_t v___y_1410_; 
v___x_1407_ = ((lean_object*)(l_Lake_toolchainFileName___closed__0));
v___x_1408_ = l_System_FilePath_join(v_dir_1405_, v___x_1407_);
{
struct lean_results_1 _res = l_Lake_ToolchainVer_ofFile_x3f(v___x_1408_);
v___y_1409_ = _res.v0;
v___y_1410_ = _res.v1;
}
lean_dec_ref(v___x_1408_);
struct lean_results_1 _res = {v___y_1409_, v___y_1410_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofDir_x3f___boxed(lean_object* v_dir_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v_res_1413_; 
{
struct lean_results_1 _res = l_Lake_ToolchainVer_ofDir_x3f(v_dir_1411_);
v_res_1413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1413_, 0, _res.v0);
}
return v_res_1413_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0(lean_object* v_x_1416_){
_start:
{
lean_object* v_toString_1417_; lean_object* v___x_1418_; 
v_toString_1417_ = lean_ctor_get(v_x_1416_, 0);
lean_inc_ref(v_toString_1417_);
v___x_1418_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1418_, 0, v_toString_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0___boxed(lean_object* v_x_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l_Lake_ToolchainVer_instToJson___lam__0(v_x_1419_);
lean_dec_ref(v_x_1419_);
return v_res_1420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ToolchainVer_instFromJson___lam__0(lean_object* v_x_1423_){
_start:
{
lean_object* v___y_1424_; uint8_t v___y_1425_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_1423_);
v___y_1424_ = _res.v0;
v___y_1425_ = _res.v1;
}
if (v___y_1425_ == 0)
{
uint8_t v_tag_1426_; 
v_tag_1426_ = 0;
struct lean_results_1 _res = {v___y_1424_, v_tag_1426_};
return _res;
}
else
{
lean_object* v___x_1427_; uint8_t v_tag_1428_; 
v___x_1427_ = l_Lake_ToolchainVer_ofString(v___y_1424_);
v_tag_1428_ = 1;
struct lean_results_1 _res = {v___x_1427_, v_tag_1428_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instFromJson___lam__0___boxed(lean_object* v_x_1429_){
_start:
{
lean_object* v_res_1430_; 
{
struct lean_results_1 _res = l_Lake_ToolchainVer_instFromJson___lam__0(v_x_1429_);
v_res_1430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1430_, 0, _res.v0);
}
lean_dec(v_x_1429_);
return v_res_1430_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_blt(lean_object* v_a_1433_, lean_object* v_b_1434_){
_start:
{
switch(lean_ptr_tag(v_a_1433_))
{
case 0:
{
if (lean_ptr_tag(v_b_1434_) == 0)
{
lean_object* v_ver_1435_; lean_object* v_ver_1436_; uint8_t v___x_1437_; 
v_ver_1435_ = lean_ctor_get(v_a_1433_, 1);
v_ver_1436_ = lean_ctor_get(v_b_1434_, 1);
v___x_1437_ = l_Lake_StdVer_compare(v_ver_1435_, v_ver_1436_);
if (v___x_1437_ == 0)
{
uint8_t v___x_1438_; 
v___x_1438_ = 1;
return v___x_1438_;
}
else
{
uint8_t v___x_1439_; 
v___x_1439_ = 0;
return v___x_1439_;
}
}
else
{
uint8_t v___x_1440_; 
v___x_1440_ = 0;
return v___x_1440_;
}
}
case 1:
{
if (lean_ptr_tag(v_b_1434_) == 1)
{
lean_object* v_date_1441_; lean_object* v_rev_1442_; lean_object* v_date_1443_; lean_object* v_rev_1444_; lean_object* v___y_1446_; uint8_t v___x_1455_; 
v_date_1441_ = lean_ctor_get(v_a_1433_, 1);
v_rev_1442_ = lean_ctor_get(v_a_1433_, 2);
v_date_1443_ = lean_ctor_get(v_b_1434_, 1);
v_rev_1444_ = lean_ctor_get(v_b_1434_, 2);
v___x_1455_ = l_Lake_instOrdDate_ord(v_date_1441_, v_date_1443_);
if (v___x_1455_ == 0)
{
uint8_t v___x_1456_; 
v___x_1456_ = 1;
return v___x_1456_;
}
else
{
goto v___jp_1451_;
}
v___jp_1445_:
{
if (!lean_is_scalar(v_rev_1444_))
{
lean_object* v_val_1449_; uint8_t v___x_1450_; 
v_val_1449_ = lean_ctor_get(v_rev_1444_, 0);
v___x_1450_ = lean_nat_dec_lt(v___y_1446_, v_val_1449_);
return v___x_1450_;
}
else
{
lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1447_ = lean_unsigned_to_nat(0u);
v___x_1448_ = lean_nat_dec_lt(v___y_1446_, v___x_1447_);
return v___x_1448_;
}
}
v___jp_1451_:
{
uint8_t v___x_1452_; 
v___x_1452_ = l_Lake_instDecidableEqDate_decEq(v_date_1441_, v_date_1443_);
if (v___x_1452_ == 0)
{
return v___x_1452_;
}
else
{
if (!lean_is_scalar(v_rev_1442_))
{
lean_object* v_val_1454_; 
v_val_1454_ = lean_ctor_get(v_rev_1442_, 0);
v___y_1446_ = v_val_1454_;
goto v___jp_1445_;
}
else
{
lean_object* v___x_1453_; 
v___x_1453_ = lean_unsigned_to_nat(0u);
v___y_1446_ = v___x_1453_;
goto v___jp_1445_;
}
}
}
}
else
{
uint8_t v___x_1457_; 
v___x_1457_ = 0;
return v___x_1457_;
}
}
default: 
{
uint8_t v___x_1458_; 
v___x_1458_ = 0;
return v___x_1458_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_blt___boxed(lean_object* v_a_1459_, lean_object* v_b_1460_){
_start:
{
uint8_t v_res_1461_; lean_object* v_r_1462_; 
v_res_1461_ = l_Lake_ToolchainVer_blt(v_a_1459_, v_b_1460_);
lean_dec_ref(v_b_1460_);
lean_dec_ref(v_a_1459_);
v_r_1462_ = lean_box(v_res_1461_);
return v_r_1462_;
}
}
static lean_object* _init_l_Lake_ToolchainVer_instLT(void){
_start:
{
lean_object* v___x_1463_; 
v___x_1463_ = lean_box(0);
return v___x_1463_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_decLt(lean_object* v_a_1464_, lean_object* v_b_1465_){
_start:
{
uint8_t v___x_1466_; 
v___x_1466_ = l_Lake_ToolchainVer_blt(v_a_1464_, v_b_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_decLt___boxed(lean_object* v_a_1467_, lean_object* v_b_1468_){
_start:
{
uint8_t v_res_1469_; lean_object* v_r_1470_; 
v_res_1469_ = l_Lake_ToolchainVer_decLt(v_a_1467_, v_b_1468_);
lean_dec_ref(v_b_1468_);
lean_dec_ref(v_a_1467_);
v_r_1470_ = lean_box(v_res_1469_);
return v_r_1470_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_ble(lean_object* v_a_1471_, lean_object* v_b_1472_){
_start:
{
switch(lean_ptr_tag(v_a_1471_))
{
case 0:
{
if (lean_ptr_tag(v_b_1472_) == 0)
{
lean_object* v_ver_1473_; lean_object* v_ver_1474_; uint8_t v___x_1475_; 
v_ver_1473_ = lean_ctor_get(v_a_1471_, 1);
v_ver_1474_ = lean_ctor_get(v_b_1472_, 1);
v___x_1475_ = l_Lake_StdVer_compare(v_ver_1473_, v_ver_1474_);
if (v___x_1475_ == 2)
{
uint8_t v___x_1476_; 
v___x_1476_ = 0;
return v___x_1476_;
}
else
{
uint8_t v___x_1477_; 
v___x_1477_ = 1;
return v___x_1477_;
}
}
else
{
uint8_t v___x_1478_; 
v___x_1478_ = 0;
return v___x_1478_;
}
}
case 1:
{
if (lean_ptr_tag(v_b_1472_) == 1)
{
lean_object* v_date_1479_; lean_object* v_rev_1480_; lean_object* v_date_1481_; lean_object* v_rev_1482_; lean_object* v___y_1484_; uint8_t v___x_1493_; 
v_date_1479_ = lean_ctor_get(v_a_1471_, 1);
v_rev_1480_ = lean_ctor_get(v_a_1471_, 2);
v_date_1481_ = lean_ctor_get(v_b_1472_, 1);
v_rev_1482_ = lean_ctor_get(v_b_1472_, 2);
v___x_1493_ = l_Lake_instOrdDate_ord(v_date_1479_, v_date_1481_);
if (v___x_1493_ == 0)
{
uint8_t v___x_1494_; 
v___x_1494_ = 1;
return v___x_1494_;
}
else
{
goto v___jp_1489_;
}
v___jp_1483_:
{
if (!lean_is_scalar(v_rev_1482_))
{
lean_object* v_val_1487_; uint8_t v___x_1488_; 
v_val_1487_ = lean_ctor_get(v_rev_1482_, 0);
v___x_1488_ = lean_nat_dec_le(v___y_1484_, v_val_1487_);
return v___x_1488_;
}
else
{
lean_object* v___x_1485_; uint8_t v___x_1486_; 
v___x_1485_ = lean_unsigned_to_nat(0u);
v___x_1486_ = lean_nat_dec_le(v___y_1484_, v___x_1485_);
return v___x_1486_;
}
}
v___jp_1489_:
{
uint8_t v___x_1490_; 
v___x_1490_ = l_Lake_instDecidableEqDate_decEq(v_date_1479_, v_date_1481_);
if (v___x_1490_ == 0)
{
return v___x_1490_;
}
else
{
if (!lean_is_scalar(v_rev_1480_))
{
lean_object* v_val_1492_; 
v_val_1492_ = lean_ctor_get(v_rev_1480_, 0);
v___y_1484_ = v_val_1492_;
goto v___jp_1483_;
}
else
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_unsigned_to_nat(0u);
v___y_1484_ = v___x_1491_;
goto v___jp_1483_;
}
}
}
}
else
{
uint8_t v___x_1495_; 
v___x_1495_ = 0;
return v___x_1495_;
}
}
case 2:
{
if (lean_ptr_tag(v_b_1472_) == 2)
{
lean_object* v_n_1496_; lean_object* v_n_1497_; uint8_t v___x_1498_; 
v_n_1496_ = lean_ctor_get(v_a_1471_, 1);
v_n_1497_ = lean_ctor_get(v_b_1472_, 1);
v___x_1498_ = lean_nat_dec_eq(v_n_1496_, v_n_1497_);
return v___x_1498_;
}
else
{
uint8_t v___x_1499_; 
v___x_1499_ = 0;
return v___x_1499_;
}
}
case 3:
{
if (lean_ptr_tag(v_b_1472_) == 3)
{
lean_object* v_v_1500_; lean_object* v_v_1501_; uint8_t v___x_1502_; 
v_v_1500_ = lean_ctor_get(v_a_1471_, 1);
v_v_1501_ = lean_ctor_get(v_b_1472_, 1);
v___x_1502_ = lean_string_dec_eq(v_v_1500_, v_v_1501_);
return v___x_1502_;
}
else
{
uint8_t v___x_1503_; 
v___x_1503_ = 0;
return v___x_1503_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ble___boxed(lean_object* v_a_1504_, lean_object* v_b_1505_){
_start:
{
uint8_t v_res_1506_; lean_object* v_r_1507_; 
v_res_1506_ = l_Lake_ToolchainVer_ble(v_a_1504_, v_b_1505_);
lean_dec_ref(v_b_1505_);
lean_dec_ref(v_a_1504_);
v_r_1507_ = lean_box(v_res_1506_);
return v_r_1507_;
}
}
static lean_object* _init_l_Lake_ToolchainVer_instLE(void){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_box(0);
return v___x_1508_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_decLe(lean_object* v_a_1509_, lean_object* v_b_1510_){
_start:
{
uint8_t v___x_1511_; 
v___x_1511_ = l_Lake_ToolchainVer_ble(v_a_1509_, v_b_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_decLe___boxed(lean_object* v_a_1512_, lean_object* v_b_1513_){
_start:
{
uint8_t v_res_1514_; lean_object* v_r_1515_; 
v_res_1514_ = l_Lake_ToolchainVer_decLe(v_a_1512_, v_b_1513_);
lean_dec_ref(v_b_1513_);
lean_dec_ref(v_a_1512_);
v_r_1515_ = lean_box(v_res_1514_);
return v_r_1515_;
}
}
LEAN_EXPORT lean_object* l_Lake_normalizeToolchain(lean_object* v_s_1516_){
_start:
{
lean_object* v___x_1517_; lean_object* v_toString_1518_; 
v___x_1517_ = l_Lake_ToolchainVer_ofString(v_s_1516_);
v_toString_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc_ref(v_toString_1518_);
lean_dec_ref(v___x_1517_);
return v_toString_1518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instDecodeVersionToolchainVer___lam__0(lean_object* v_x_1523_){
_start:
{
lean_object* v___x_1524_; uint8_t v_tag_1525_; 
v___x_1524_ = l_Lake_ToolchainVer_ofString(v_x_1523_);
v_tag_1525_ = 1;
struct lean_results_1 _res = {v___x_1524_, v_tag_1525_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecodeVersionToolchainVer___lam__0___boxed(lean_object* v_x_1526_){
_start:
{
lean_object* v_res_1527_; 
{
struct lean_results_1 _res = l_Lake_instDecodeVersionToolchainVer___lam__0(v_x_1526_);
v_res_1527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1527_, 0, _res.v0);
}
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorIdx___impl(uint8_t v_x_1530_){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = lean_box(v_x_1530_);
v___x_1532_ = lean_obj_tag_nat(v___x_1531_);
lean_dec(v___x_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorIdx___impl___boxed(lean_object* v_x_1533_){
_start:
{
uint8_t v_x_4__boxed_1534_; lean_object* v_res_1535_; 
v_x_4__boxed_1534_ = lean_unbox(v_x_1533_);
v_res_1535_ = l_Lake_ComparatorOp_ctorIdx___impl(v_x_4__boxed_1534_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___redArg(lean_object* v_k_1536_){
_start:
{
lean_inc(v_k_1536_);
return v_k_1536_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___redArg___boxed(lean_object* v_k_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_Lake_ComparatorOp_ctorElim___redArg(v_k_1537_);
lean_dec(v_k_1537_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim(lean_object* v_motive_1539_, lean_object* v_ctorIdx_1540_, uint8_t v_t_1541_, lean_object* v_h_1542_, lean_object* v_k_1543_){
_start:
{
lean_inc(v_k_1543_);
return v_k_1543_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___boxed(lean_object* v_motive_1544_, lean_object* v_ctorIdx_1545_, lean_object* v_t_1546_, lean_object* v_h_1547_, lean_object* v_k_1548_){
_start:
{
uint8_t v_t_boxed_1549_; lean_object* v_res_1550_; 
v_t_boxed_1549_ = lean_unbox(v_t_1546_);
v_res_1550_ = l_Lake_ComparatorOp_ctorElim(v_motive_1544_, v_ctorIdx_1545_, v_t_boxed_1549_, v_h_1547_, v_k_1548_);
lean_dec(v_k_1548_);
lean_dec(v_ctorIdx_1545_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___redArg(lean_object* v_lt_1551_){
_start:
{
lean_inc(v_lt_1551_);
return v_lt_1551_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___redArg___boxed(lean_object* v_lt_1552_){
_start:
{
lean_object* v_res_1553_; 
v_res_1553_ = l_Lake_ComparatorOp_lt_elim___redArg(v_lt_1552_);
lean_dec(v_lt_1552_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim(lean_object* v_motive_1554_, uint8_t v_t_1555_, lean_object* v_h_1556_, lean_object* v_lt_1557_){
_start:
{
lean_inc(v_lt_1557_);
return v_lt_1557_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___boxed(lean_object* v_motive_1558_, lean_object* v_t_1559_, lean_object* v_h_1560_, lean_object* v_lt_1561_){
_start:
{
uint8_t v_t_boxed_1562_; lean_object* v_res_1563_; 
v_t_boxed_1562_ = lean_unbox(v_t_1559_);
v_res_1563_ = l_Lake_ComparatorOp_lt_elim(v_motive_1558_, v_t_boxed_1562_, v_h_1560_, v_lt_1561_);
lean_dec(v_lt_1561_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___redArg(lean_object* v_le_1564_){
_start:
{
lean_inc(v_le_1564_);
return v_le_1564_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___redArg___boxed(lean_object* v_le_1565_){
_start:
{
lean_object* v_res_1566_; 
v_res_1566_ = l_Lake_ComparatorOp_le_elim___redArg(v_le_1565_);
lean_dec(v_le_1565_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim(lean_object* v_motive_1567_, uint8_t v_t_1568_, lean_object* v_h_1569_, lean_object* v_le_1570_){
_start:
{
lean_inc(v_le_1570_);
return v_le_1570_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___boxed(lean_object* v_motive_1571_, lean_object* v_t_1572_, lean_object* v_h_1573_, lean_object* v_le_1574_){
_start:
{
uint8_t v_t_boxed_1575_; lean_object* v_res_1576_; 
v_t_boxed_1575_ = lean_unbox(v_t_1572_);
v_res_1576_ = l_Lake_ComparatorOp_le_elim(v_motive_1571_, v_t_boxed_1575_, v_h_1573_, v_le_1574_);
lean_dec(v_le_1574_);
return v_res_1576_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___redArg(lean_object* v_gt_1577_){
_start:
{
lean_inc(v_gt_1577_);
return v_gt_1577_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___redArg___boxed(lean_object* v_gt_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Lake_ComparatorOp_gt_elim___redArg(v_gt_1578_);
lean_dec(v_gt_1578_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim(lean_object* v_motive_1580_, uint8_t v_t_1581_, lean_object* v_h_1582_, lean_object* v_gt_1583_){
_start:
{
lean_inc(v_gt_1583_);
return v_gt_1583_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___boxed(lean_object* v_motive_1584_, lean_object* v_t_1585_, lean_object* v_h_1586_, lean_object* v_gt_1587_){
_start:
{
uint8_t v_t_boxed_1588_; lean_object* v_res_1589_; 
v_t_boxed_1588_ = lean_unbox(v_t_1585_);
v_res_1589_ = l_Lake_ComparatorOp_gt_elim(v_motive_1584_, v_t_boxed_1588_, v_h_1586_, v_gt_1587_);
lean_dec(v_gt_1587_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___redArg(lean_object* v_ge_1590_){
_start:
{
lean_inc(v_ge_1590_);
return v_ge_1590_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___redArg___boxed(lean_object* v_ge_1591_){
_start:
{
lean_object* v_res_1592_; 
v_res_1592_ = l_Lake_ComparatorOp_ge_elim___redArg(v_ge_1591_);
lean_dec(v_ge_1591_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim(lean_object* v_motive_1593_, uint8_t v_t_1594_, lean_object* v_h_1595_, lean_object* v_ge_1596_){
_start:
{
lean_inc(v_ge_1596_);
return v_ge_1596_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___boxed(lean_object* v_motive_1597_, lean_object* v_t_1598_, lean_object* v_h_1599_, lean_object* v_ge_1600_){
_start:
{
uint8_t v_t_boxed_1601_; lean_object* v_res_1602_; 
v_t_boxed_1601_ = lean_unbox(v_t_1598_);
v_res_1602_ = l_Lake_ComparatorOp_ge_elim(v_motive_1597_, v_t_boxed_1601_, v_h_1599_, v_ge_1600_);
lean_dec(v_ge_1600_);
return v_res_1602_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___redArg(lean_object* v_eq_1603_){
_start:
{
lean_inc(v_eq_1603_);
return v_eq_1603_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___redArg___boxed(lean_object* v_eq_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Lake_ComparatorOp_eq_elim___redArg(v_eq_1604_);
lean_dec(v_eq_1604_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim(lean_object* v_motive_1606_, uint8_t v_t_1607_, lean_object* v_h_1608_, lean_object* v_eq_1609_){
_start:
{
lean_inc(v_eq_1609_);
return v_eq_1609_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___boxed(lean_object* v_motive_1610_, lean_object* v_t_1611_, lean_object* v_h_1612_, lean_object* v_eq_1613_){
_start:
{
uint8_t v_t_boxed_1614_; lean_object* v_res_1615_; 
v_t_boxed_1614_ = lean_unbox(v_t_1611_);
v_res_1615_ = l_Lake_ComparatorOp_eq_elim(v_motive_1610_, v_t_boxed_1614_, v_h_1612_, v_eq_1613_);
lean_dec(v_eq_1613_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___redArg(lean_object* v_ne_1616_){
_start:
{
lean_inc(v_ne_1616_);
return v_ne_1616_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___redArg___boxed(lean_object* v_ne_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l_Lake_ComparatorOp_ne_elim___redArg(v_ne_1617_);
lean_dec(v_ne_1617_);
return v_res_1618_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim(lean_object* v_motive_1619_, uint8_t v_t_1620_, lean_object* v_h_1621_, lean_object* v_ne_1622_){
_start:
{
lean_inc(v_ne_1622_);
return v_ne_1622_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___boxed(lean_object* v_motive_1623_, lean_object* v_t_1624_, lean_object* v_h_1625_, lean_object* v_ne_1626_){
_start:
{
uint8_t v_t_boxed_1627_; lean_object* v_res_1628_; 
v_t_boxed_1627_ = lean_unbox(v_t_1624_);
v_res_1628_ = l_Lake_ComparatorOp_ne_elim(v_motive_1623_, v_t_boxed_1627_, v_h_1625_, v_ne_1626_);
lean_dec(v_ne_1626_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprComparatorOp_repr(uint8_t v_x_1647_, lean_object* v_prec_1648_){
_start:
{
lean_object* v___y_1650_; lean_object* v___y_1657_; lean_object* v___y_1664_; lean_object* v___y_1671_; lean_object* v___y_1678_; lean_object* v___y_1685_; 
switch(v_x_1647_)
{
case 0:
{
lean_object* v___x_1691_; uint8_t v___x_1692_; 
v___x_1691_ = lean_unsigned_to_nat(1024u);
v___x_1692_ = lean_nat_dec_le(v___x_1691_, v_prec_1648_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1693_; 
v___x_1693_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1650_ = v___x_1693_;
goto v___jp_1649_;
}
else
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1650_ = v___x_1694_;
goto v___jp_1649_;
}
}
case 1:
{
lean_object* v___x_1695_; uint8_t v___x_1696_; 
v___x_1695_ = lean_unsigned_to_nat(1024u);
v___x_1696_ = lean_nat_dec_le(v___x_1695_, v_prec_1648_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1657_ = v___x_1697_;
goto v___jp_1656_;
}
else
{
lean_object* v___x_1698_; 
v___x_1698_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1657_ = v___x_1698_;
goto v___jp_1656_;
}
}
case 2:
{
lean_object* v___x_1699_; uint8_t v___x_1700_; 
v___x_1699_ = lean_unsigned_to_nat(1024u);
v___x_1700_ = lean_nat_dec_le(v___x_1699_, v_prec_1648_);
if (v___x_1700_ == 0)
{
lean_object* v___x_1701_; 
v___x_1701_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1664_ = v___x_1701_;
goto v___jp_1663_;
}
else
{
lean_object* v___x_1702_; 
v___x_1702_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1664_ = v___x_1702_;
goto v___jp_1663_;
}
}
case 3:
{
lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1703_ = lean_unsigned_to_nat(1024u);
v___x_1704_ = lean_nat_dec_le(v___x_1703_, v_prec_1648_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; 
v___x_1705_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1671_ = v___x_1705_;
goto v___jp_1670_;
}
else
{
lean_object* v___x_1706_; 
v___x_1706_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1671_ = v___x_1706_;
goto v___jp_1670_;
}
}
case 4:
{
lean_object* v___x_1707_; uint8_t v___x_1708_; 
v___x_1707_ = lean_unsigned_to_nat(1024u);
v___x_1708_ = lean_nat_dec_le(v___x_1707_, v_prec_1648_);
if (v___x_1708_ == 0)
{
lean_object* v___x_1709_; 
v___x_1709_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1678_ = v___x_1709_;
goto v___jp_1677_;
}
else
{
lean_object* v___x_1710_; 
v___x_1710_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1678_ = v___x_1710_;
goto v___jp_1677_;
}
}
case 5:
{
lean_object* v___x_1711_; uint8_t v___x_1712_; 
v___x_1711_ = lean_unsigned_to_nat(1024u);
v___x_1712_ = lean_nat_dec_le(v___x_1711_, v_prec_1648_);
if (v___x_1712_ == 0)
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1685_ = v___x_1713_;
goto v___jp_1684_;
}
else
{
lean_object* v___x_1714_; 
v___x_1714_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1685_ = v___x_1714_;
goto v___jp_1684_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1649_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1651_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__1));
lean_inc(v___y_1650_);
v___x_1652_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___y_1650_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
v___x_1653_ = 0;
v___x_1654_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1654_, 0, v___x_1652_);
lean_ctor_set_uint8(v___x_1654_, sizeof(void*)*1, v___x_1653_);
v___x_1655_ = l_Repr_addAppParen(v___x_1654_, v_prec_1648_);
return v___x_1655_;
}
v___jp_1656_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1658_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__3));
lean_inc(v___y_1657_);
v___x_1659_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___y_1657_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
v___x_1660_ = 0;
v___x_1661_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1661_, 0, v___x_1659_);
lean_ctor_set_uint8(v___x_1661_, sizeof(void*)*1, v___x_1660_);
v___x_1662_ = l_Repr_addAppParen(v___x_1661_, v_prec_1648_);
return v___x_1662_;
}
v___jp_1663_:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1665_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__5));
lean_inc(v___y_1664_);
v___x_1666_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___y_1664_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v___x_1667_ = 0;
v___x_1668_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set_uint8(v___x_1668_, sizeof(void*)*1, v___x_1667_);
v___x_1669_ = l_Repr_addAppParen(v___x_1668_, v_prec_1648_);
return v___x_1669_;
}
v___jp_1670_:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; uint8_t v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1672_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__7));
lean_inc(v___y_1671_);
v___x_1673_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1673_, 0, v___y_1671_);
lean_ctor_set(v___x_1673_, 1, v___x_1672_);
v___x_1674_ = 0;
v___x_1675_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1675_, 0, v___x_1673_);
lean_ctor_set_uint8(v___x_1675_, sizeof(void*)*1, v___x_1674_);
v___x_1676_ = l_Repr_addAppParen(v___x_1675_, v_prec_1648_);
return v___x_1676_;
}
v___jp_1677_:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; uint8_t v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1679_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__9));
lean_inc(v___y_1678_);
v___x_1680_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1680_, 0, v___y_1678_);
lean_ctor_set(v___x_1680_, 1, v___x_1679_);
v___x_1681_ = 0;
v___x_1682_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1682_, 0, v___x_1680_);
lean_ctor_set_uint8(v___x_1682_, sizeof(void*)*1, v___x_1681_);
v___x_1683_ = l_Repr_addAppParen(v___x_1682_, v_prec_1648_);
return v___x_1683_;
}
v___jp_1684_:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; uint8_t v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1686_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__11));
lean_inc(v___y_1685_);
v___x_1687_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___y_1685_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
v___x_1688_ = 0;
v___x_1689_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1689_, 0, v___x_1687_);
lean_ctor_set_uint8(v___x_1689_, sizeof(void*)*1, v___x_1688_);
v___x_1690_ = l_Repr_addAppParen(v___x_1689_, v_prec_1648_);
return v___x_1690_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprComparatorOp_repr___boxed(lean_object* v_x_1715_, lean_object* v_prec_1716_){
_start:
{
uint8_t v_x_329__boxed_1717_; lean_object* v_res_1718_; 
v_x_329__boxed_1717_ = lean_unbox(v_x_1715_);
v_res_1718_ = l_Lake_instReprComparatorOp_repr(v_x_329__boxed_1717_, v_prec_1716_);
lean_dec(v_prec_1716_);
return v_res_1718_;
}
}
static uint8_t _init_l_Lake_instInhabitedComparatorOp_default(void){
_start:
{
uint8_t v___x_1721_; 
v___x_1721_ = 0;
return v___x_1721_;
}
}
static uint8_t _init_l_Lake_instInhabitedComparatorOp(void){
_start:
{
uint8_t v___x_1722_; 
v___x_1722_ = 0;
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(lean_object* v_sym_1723_, uint8_t v_cmp_1724_, lean_object* v_t_1725_){
_start:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1726_ = lean_box(v_cmp_1724_);
lean_inc_ref(v_sym_1723_);
v___x_1727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1727_, 0, v_sym_1723_);
lean_ctor_set(v___x_1727_, 1, v___x_1726_);
v___x_1728_ = l_Lean_Data_Trie_insert___redArg(v_t_1725_, v_sym_1723_, v___x_1727_);
lean_dec_ref(v_sym_1723_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0___boxed(lean_object* v_sym_1729_, lean_object* v_cmp_1730_, lean_object* v_t_1731_){
_start:
{
uint8_t v_cmp_boxed_1732_; lean_object* v_res_1733_; 
v_cmp_boxed_1732_ = lean_unbox(v_cmp_1730_);
v_res_1733_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v_sym_1729_, v_cmp_boxed_1732_, v_t_1731_);
return v_res_1733_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9(void){
_start:
{
lean_object* v___x_1743_; 
v___x_1743_ = l_Lean_Data_Trie_empty___redArg();
return v___x_1743_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10(void){
_start:
{
lean_object* v___x_1744_; uint8_t v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1744_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9);
v___x_1745_ = 0;
v___x_1746_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8));
v___x_1747_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1746_, v___x_1745_, v___x_1744_);
return v___x_1747_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11(void){
_start:
{
lean_object* v___x_1748_; uint8_t v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1748_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10);
v___x_1749_ = 1;
v___x_1750_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__7));
v___x_1751_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1750_, v___x_1749_, v___x_1748_);
return v___x_1751_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12(void){
_start:
{
lean_object* v___x_1752_; uint8_t v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1752_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11);
v___x_1753_ = 1;
v___x_1754_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6));
v___x_1755_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1754_, v___x_1753_, v___x_1752_);
return v___x_1755_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13(void){
_start:
{
lean_object* v___x_1756_; uint8_t v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; 
v___x_1756_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12);
v___x_1757_ = 2;
v___x_1758_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5));
v___x_1759_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1758_, v___x_1757_, v___x_1756_);
return v___x_1759_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14(void){
_start:
{
lean_object* v___x_1760_; uint8_t v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v___x_1760_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13);
v___x_1761_ = 3;
v___x_1762_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__4));
v___x_1763_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1762_, v___x_1761_, v___x_1760_);
return v___x_1763_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15(void){
_start:
{
lean_object* v___x_1764_; uint8_t v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1764_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14);
v___x_1765_ = 3;
v___x_1766_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3));
v___x_1767_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1766_, v___x_1765_, v___x_1764_);
return v___x_1767_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16(void){
_start:
{
lean_object* v___x_1768_; uint8_t v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1768_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15);
v___x_1769_ = 4;
v___x_1770_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2));
v___x_1771_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1770_, v___x_1769_, v___x_1768_);
return v___x_1771_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17(void){
_start:
{
lean_object* v___x_1772_; uint8_t v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1772_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16);
v___x_1773_ = 5;
v___x_1774_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__1));
v___x_1775_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1774_, v___x_1773_, v___x_1772_);
return v___x_1775_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18(void){
_start:
{
lean_object* v___x_1776_; uint8_t v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v___x_1776_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17);
v___x_1777_ = 5;
v___x_1778_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0));
v___x_1779_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1778_, v___x_1777_, v___x_1776_);
return v___x_1779_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie(void){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(lean_object* v_s_1783_, lean_object* v_p_1784_){
_start:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1785_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie;
v___x_1786_ = lean_string_utf8_byte_size(v_s_1783_);
lean_inc(v_p_1784_);
v___x_1787_ = l_Lean_Data_Trie_matchPrefix___redArg(v_s_1783_, v___x_1785_, v_p_1784_, v___x_1786_);
if (lean_obj_tag(v___x_1787_) == 1)
{
lean_object* v_val_1788_; lean_object* v_fst_1789_; lean_object* v_snd_1790_; lean_object* v___x_1792_; uint8_t v_isShared_1793_; uint8_t v_isSharedCheck_1804_; 
v_val_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_val_1788_);
lean_dec_ref_known(v___x_1787_, 1);
v_fst_1789_ = lean_ctor_get(v_val_1788_, 0);
v_snd_1790_ = lean_ctor_get(v_val_1788_, 1);
v_isSharedCheck_1804_ = !lean_is_exclusive(v_val_1788_);
if (v_isSharedCheck_1804_ == 0)
{
v___x_1792_ = v_val_1788_;
v_isShared_1793_ = v_isSharedCheck_1804_;
goto v_resetjp_1791_;
}
else
{
lean_inc(v_snd_1790_);
lean_inc(v_fst_1789_);
lean_dec(v_val_1788_);
v___x_1792_ = lean_box(0);
v_isShared_1793_ = v_isSharedCheck_1804_;
goto v_resetjp_1791_;
}
v_resetjp_1791_:
{
lean_object* v___x_1794_; lean_object* v_p_x27_1795_; uint8_t v___x_1796_; 
v___x_1794_ = lean_string_utf8_byte_size(v_fst_1789_);
lean_dec(v_fst_1789_);
v_p_x27_1795_ = lean_nat_add(v_p_1784_, v___x_1794_);
v___x_1796_ = lean_string_is_valid_pos(v_s_1783_, v_p_x27_1795_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; lean_object* v___x_1799_; 
lean_dec(v_p_x27_1795_);
lean_dec(v_snd_1790_);
v___x_1797_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__0));
if (v_isShared_1793_ == 0)
{
lean_ctor_set_tag(v___x_1792_, 1);
lean_ctor_set(v___x_1792_, 1, v_p_1784_);
lean_ctor_set(v___x_1792_, 0, v___x_1797_);
v___x_1799_ = v___x_1792_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v___x_1797_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v_p_1784_);
v___x_1799_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
return v___x_1799_;
}
}
else
{
lean_object* v___x_1802_; 
lean_dec(v_p_1784_);
if (v_isShared_1793_ == 0)
{
lean_ctor_set(v___x_1792_, 1, v_p_x27_1795_);
lean_ctor_set(v___x_1792_, 0, v_snd_1790_);
v___x_1802_ = v___x_1792_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v_snd_1790_);
lean_ctor_set(v_reuseFailAlloc_1803_, 1, v_p_x27_1795_);
v___x_1802_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
return v___x_1802_;
}
}
}
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1806_; 
lean_dec(v___x_1787_);
v___x_1805_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__1));
v___x_1806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1805_);
lean_ctor_set(v___x_1806_, 1, v_p_1784_);
return v___x_1806_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___boxed(lean_object* v_s_1807_, lean_object* v_p_1808_){
_start:
{
lean_object* v_res_1809_; 
v_res_1809_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(v_s_1807_, v_p_1808_);
lean_dec_ref(v_s_1807_);
return v_res_1809_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ofString_x3f(lean_object* v_s_1810_){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1811_ = lean_unsigned_to_nat(0u);
v___x_1812_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(v_s_1810_, v___x_1811_);
if (lean_ptr_tag(v___x_1812_) == 0)
{
lean_object* v_a_1813_; lean_object* v_a_1814_; lean_object* v___x_1815_; uint8_t v_decide_1816_; 
v_a_1813_ = lean_ctor_get(v___x_1812_, 0);
lean_inc(v_a_1813_);
v_a_1814_ = lean_ctor_get(v___x_1812_, 1);
lean_inc(v_a_1814_);
lean_dec_ref_known(v___x_1812_, 2);
v___x_1815_ = lean_string_utf8_byte_size(v_s_1810_);
v_decide_1816_ = lean_nat_dec_eq(v_a_1814_, v___x_1815_);
lean_dec(v_a_1814_);
if (v_decide_1816_ == 0)
{
lean_object* v___x_1817_; 
lean_dec(v_a_1813_);
v___x_1817_ = lean_box(0);
return v___x_1817_;
}
else
{
lean_object* v___x_1818_; 
v___x_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1818_, 0, v_a_1813_);
return v___x_1818_;
}
}
else
{
lean_object* v___x_1819_; 
lean_dec_ref_known(v___x_1812_, 2);
v___x_1819_ = lean_box(0);
return v___x_1819_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ofString_x3f___boxed(lean_object* v_s_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l_Lake_ComparatorOp_ofString_x3f(v_s_1820_);
lean_dec_ref(v_s_1820_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_toString(uint8_t v_self_1822_){
_start:
{
switch(v_self_1822_)
{
case 0:
{
lean_object* v___x_1823_; 
v___x_1823_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8));
return v___x_1823_;
}
case 1:
{
lean_object* v___x_1824_; 
v___x_1824_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6));
return v___x_1824_;
}
case 2:
{
lean_object* v___x_1825_; 
v___x_1825_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5));
return v___x_1825_;
}
case 3:
{
lean_object* v___x_1826_; 
v___x_1826_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3));
return v___x_1826_;
}
case 4:
{
lean_object* v___x_1827_; 
v___x_1827_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2));
return v___x_1827_;
}
case 5:
{
lean_object* v___x_1828_; 
v___x_1828_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0));
return v___x_1828_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_toString___boxed(lean_object* v_self_1829_){
_start:
{
uint8_t v_self_boxed_1830_; lean_object* v_res_1831_; 
v_self_boxed_1830_ = lean_unbox(v_self_1829_);
v_res_1831_ = l_Lake_ComparatorOp_toString(v_self_boxed_1830_);
return v_res_1831_;
}
}
static lean_object* _init_l_Lake_instReprVerComparator_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = lean_unsigned_to_nat(7u);
v___x_1844_ = lean_nat_to_int(v___x_1843_);
return v___x_1844_;
}
}
static lean_object* _init_l_Lake_instReprVerComparator_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = lean_unsigned_to_nat(6u);
v___x_1849_ = lean_nat_to_int(v___x_1848_);
return v___x_1849_;
}
}
static lean_object* _init_l_Lake_instReprVerComparator_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = lean_unsigned_to_nat(19u);
v___x_1854_ = lean_nat_to_int(v___x_1853_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr___redArg(lean_object* v_x_1855_){
_start:
{
lean_object* v_ver_1856_; uint8_t v_op_1857_; uint8_t v_includeSuffixes_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; uint8_t v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v_ver_1856_ = lean_ctor_get(v_x_1855_, 0);
lean_inc_ref(v_ver_1856_);
v_op_1857_ = lean_ctor_get_uint8(v_x_1855_, sizeof(void*)*1);
v_includeSuffixes_1858_ = lean_ctor_get_uint8(v_x_1855_, sizeof(void*)*1 + 1);
lean_dec_ref(v_x_1855_);
v___x_1859_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_1860_ = ((lean_object*)(l_Lake_instReprVerComparator_repr___redArg___closed__3));
v___x_1861_ = lean_obj_once(&l_Lake_instReprVerComparator_repr___redArg___closed__4, &l_Lake_instReprVerComparator_repr___redArg___closed__4_once, _init_l_Lake_instReprVerComparator_repr___redArg___closed__4);
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = l_Lake_instReprStdVer_repr___redArg(v_ver_1856_);
v___x_1864_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1861_);
lean_ctor_set(v___x_1864_, 1, v___x_1863_);
v___x_1865_ = 0;
v___x_1866_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1866_, 0, v___x_1864_);
lean_ctor_set_uint8(v___x_1866_, sizeof(void*)*1, v___x_1865_);
v___x_1867_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1860_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
v___x_1868_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_1869_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1867_);
lean_ctor_set(v___x_1869_, 1, v___x_1868_);
v___x_1870_ = lean_box(1);
v___x_1871_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1869_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
v___x_1872_ = ((lean_object*)(l_Lake_instReprVerComparator_repr___redArg___closed__6));
v___x_1873_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1871_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
v___x_1874_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
lean_ctor_set(v___x_1874_, 1, v___x_1859_);
v___x_1875_ = lean_obj_once(&l_Lake_instReprVerComparator_repr___redArg___closed__7, &l_Lake_instReprVerComparator_repr___redArg___closed__7_once, _init_l_Lake_instReprVerComparator_repr___redArg___closed__7);
v___x_1876_ = l_Lake_instReprComparatorOp_repr(v_op_1857_, v___x_1862_);
v___x_1877_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1875_);
lean_ctor_set(v___x_1877_, 1, v___x_1876_);
v___x_1878_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
lean_ctor_set_uint8(v___x_1878_, sizeof(void*)*1, v___x_1865_);
v___x_1879_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1874_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___x_1880_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
lean_ctor_set(v___x_1880_, 1, v___x_1868_);
v___x_1881_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v___x_1870_);
v___x_1882_ = ((lean_object*)(l_Lake_instReprVerComparator_repr___redArg___closed__9));
v___x_1883_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1881_);
lean_ctor_set(v___x_1883_, 1, v___x_1882_);
v___x_1884_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
lean_ctor_set(v___x_1884_, 1, v___x_1859_);
v___x_1885_ = lean_obj_once(&l_Lake_instReprVerComparator_repr___redArg___closed__10, &l_Lake_instReprVerComparator_repr___redArg___closed__10_once, _init_l_Lake_instReprVerComparator_repr___redArg___closed__10);
v___x_1886_ = l_Bool_repr___redArg(v_includeSuffixes_1858_);
v___x_1887_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1885_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
v___x_1888_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
lean_ctor_set_uint8(v___x_1888_, sizeof(void*)*1, v___x_1865_);
v___x_1889_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1884_);
lean_ctor_set(v___x_1889_, 1, v___x_1888_);
v___x_1890_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_1891_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_1892_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1891_);
lean_ctor_set(v___x_1892_, 1, v___x_1889_);
v___x_1893_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_1894_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1892_);
lean_ctor_set(v___x_1894_, 1, v___x_1893_);
v___x_1895_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1895_, 0, v___x_1890_);
lean_ctor_set(v___x_1895_, 1, v___x_1894_);
v___x_1896_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1896_, 0, v___x_1895_);
lean_ctor_set_uint8(v___x_1896_, sizeof(void*)*1, v___x_1865_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr(lean_object* v_x_1897_, lean_object* v_prec_1898_){
_start:
{
lean_object* v___x_1899_; 
v___x_1899_ = l_Lake_instReprVerComparator_repr___redArg(v_x_1897_);
return v___x_1899_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr___boxed(lean_object* v_x_1900_, lean_object* v_prec_1901_){
_start:
{
lean_object* v_res_1902_; 
v_res_1902_ = l_Lake_instReprVerComparator_repr(v_x_1900_, v_prec_1901_);
lean_dec(v_prec_1901_);
return v_res_1902_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(lean_object* v_s_1916_, lean_object* v_a_1917_){
_start:
{
lean_object* v___x_1918_; 
lean_inc(v_a_1917_);
v___x_1918_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(v_s_1916_, v_a_1917_);
if (lean_ptr_tag(v___x_1918_) == 0)
{
lean_object* v_a_1919_; lean_object* v_a_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1985_; 
v_a_1919_ = lean_ctor_get(v___x_1918_, 0);
v_a_1920_ = lean_ctor_get(v___x_1918_, 1);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1918_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1922_ = v___x_1918_;
v_isShared_1923_ = v_isSharedCheck_1985_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_a_1920_);
lean_inc(v_a_1919_);
lean_dec(v___x_1918_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1985_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v___x_1924_; uint8_t v_decide_1925_; 
v___x_1924_ = lean_string_utf8_byte_size(v_s_1916_);
v_decide_1925_ = lean_nat_dec_eq(v_a_1920_, v___x_1924_);
if (v_decide_1925_ == 0)
{
lean_object* v___x_1926_; 
lean_del_object(v___x_1922_);
lean_dec(v_a_1917_);
lean_inc_ref(v_s_1916_);
v___x_1926_ = l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(v_s_1916_, v_a_1920_);
if (lean_ptr_tag(v___x_1926_) == 0)
{
lean_object* v_a_1927_; lean_object* v_a_1928_; lean_object* v___x_1929_; lean_object* v_a_1930_; 
v_a_1927_ = lean_ctor_get(v___x_1926_, 0);
lean_inc(v_a_1927_);
v_a_1928_ = lean_ctor_get(v___x_1926_, 1);
lean_inc(v_a_1928_);
lean_dec_ref_known(v___x_1926_, 2);
v___x_1929_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f(v_s_1916_, v_a_1928_);
lean_dec_ref(v_s_1916_);
v_a_1930_ = lean_ctor_get(v___x_1929_, 0);
if (lean_obj_tag(v_a_1930_) == 1)
{
lean_object* v_a_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1952_; 
lean_inc_ref(v_a_1930_);
v_a_1931_ = lean_ctor_get(v___x_1929_, 1);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_1952_ == 0)
{
lean_object* v_unused_1953_; 
v_unused_1953_ = lean_ctor_get(v___x_1929_, 0);
lean_dec(v_unused_1953_);
v___x_1933_ = v___x_1929_;
v_isShared_1934_ = v_isSharedCheck_1952_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_a_1931_);
lean_dec(v___x_1929_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1952_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v_val_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; uint8_t v___x_1938_; 
v_val_1935_ = lean_ctor_get(v_a_1930_, 0);
lean_inc(v_val_1935_);
lean_dec_ref_known(v_a_1930_, 1);
v___x_1936_ = lean_string_utf8_byte_size(v_val_1935_);
v___x_1937_ = lean_unsigned_to_nat(0u);
v___x_1938_ = lean_nat_dec_eq(v___x_1936_, v___x_1937_);
if (v___x_1938_ == 0)
{
lean_object* v___x_1939_; lean_object* v___x_1940_; uint8_t v___x_1941_; lean_object* v___x_1943_; 
v___x_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1939_, 0, v_a_1927_);
lean_ctor_set(v___x_1939_, 1, v_val_1935_);
v___x_1940_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1940_, 0, v___x_1939_);
v___x_1941_ = lean_unbox(v_a_1919_);
lean_dec(v_a_1919_);
lean_ctor_set_uint8(v___x_1940_, sizeof(void*)*1, v___x_1941_);
lean_ctor_set_uint8(v___x_1940_, sizeof(void*)*1 + 1, v___x_1938_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 0, v___x_1940_);
v___x_1943_ = v___x_1933_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1940_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v_a_1931_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
else
{
lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; uint8_t v___x_1948_; lean_object* v___x_1950_; 
lean_dec(v_val_1935_);
v___x_1945_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_1946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1946_, 0, v_a_1927_);
lean_ctor_set(v___x_1946_, 1, v___x_1945_);
v___x_1947_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1947_, 0, v___x_1946_);
v___x_1948_ = lean_unbox(v_a_1919_);
lean_dec(v_a_1919_);
lean_ctor_set_uint8(v___x_1947_, sizeof(void*)*1, v___x_1948_);
lean_ctor_set_uint8(v___x_1947_, sizeof(void*)*1 + 1, v___x_1938_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 0, v___x_1947_);
v___x_1950_ = v___x_1933_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v___x_1947_);
lean_ctor_set(v_reuseFailAlloc_1951_, 1, v_a_1931_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
}
}
else
{
lean_object* v_a_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1965_; 
v_a_1954_ = lean_ctor_get(v___x_1929_, 1);
v_isSharedCheck_1965_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_1965_ == 0)
{
lean_object* v_unused_1966_; 
v_unused_1966_ = lean_ctor_get(v___x_1929_, 0);
lean_dec(v_unused_1966_);
v___x_1956_ = v___x_1929_;
v_isShared_1957_ = v_isSharedCheck_1965_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_a_1954_);
lean_dec(v___x_1929_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1965_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; lean_object* v___x_1963_; 
v___x_1958_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_1959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1959_, 0, v_a_1927_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
v___x_1961_ = lean_unbox(v_a_1919_);
lean_dec(v_a_1919_);
lean_ctor_set_uint8(v___x_1960_, sizeof(void*)*1, v___x_1961_);
lean_ctor_set_uint8(v___x_1960_, sizeof(void*)*1 + 1, v_decide_1925_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 0, v___x_1960_);
v___x_1963_ = v___x_1956_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1960_);
lean_ctor_set(v_reuseFailAlloc_1964_, 1, v_a_1954_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
}
}
else
{
lean_object* v_a_1967_; lean_object* v_a_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1975_; 
lean_dec(v_a_1919_);
lean_dec_ref(v_s_1916_);
v_a_1967_ = lean_ctor_get(v___x_1926_, 0);
v_a_1968_ = lean_ctor_get(v___x_1926_, 1);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1926_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1970_ = v___x_1926_;
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_a_1968_);
lean_inc(v_a_1967_);
lean_dec(v___x_1926_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1973_; 
if (v_isShared_1971_ == 0)
{
v___x_1973_ = v___x_1970_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_a_1967_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_a_1968_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
}
}
else
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1983_; 
lean_dec(v_a_1919_);
v___x_1976_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__0));
v___x_1977_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1977_, 0, v_s_1916_);
lean_ctor_set(v___x_1977_, 1, v_a_1917_);
lean_ctor_set(v___x_1977_, 2, v___x_1924_);
v___x_1978_ = l_String_Slice_toString(v___x_1977_);
lean_dec_ref_known(v___x_1977_, 3);
v___x_1979_ = lean_string_append(v___x_1976_, v___x_1978_);
lean_dec_ref(v___x_1978_);
v___x_1980_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__1));
v___x_1981_ = lean_string_append(v___x_1979_, v___x_1980_);
if (v_isShared_1923_ == 0)
{
lean_ctor_set_tag(v___x_1922_, 1);
lean_ctor_set(v___x_1922_, 0, v___x_1981_);
v___x_1983_ = v___x_1922_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1981_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v_a_1920_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
return v___x_1983_;
}
}
}
}
else
{
lean_object* v_a_1986_; lean_object* v_a_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1994_; 
lean_dec(v_a_1917_);
lean_dec_ref(v_s_1916_);
v_a_1986_ = lean_ctor_get(v___x_1918_, 0);
v_a_1987_ = lean_ctor_get(v___x_1918_, 1);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1918_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1989_ = v___x_1918_;
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_a_1987_);
lean_inc(v_a_1986_);
lean_dec(v___x_1918_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1992_; 
if (v_isShared_1990_ == 0)
{
v___x_1992_ = v___x_1989_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_a_1986_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v_a_1987_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_VerComparator_parse(lean_object* v_s_1995_){
_start:
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1996_ = lean_unsigned_to_nat(0u);
v___x_1997_ = lean_string_utf8_byte_size(v_s_1995_);
lean_inc_ref(v_s_1995_);
v___x_1998_ = l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(v_s_1995_, v___x_1996_);
if (lean_ptr_tag(v___x_1998_) == 0)
{
lean_object* v_a_1999_; lean_object* v_a_2000_; uint8_t v_decide_2001_; 
v_a_1999_ = lean_ctor_get(v___x_1998_, 0);
lean_inc(v_a_1999_);
v_a_2000_ = lean_ctor_get(v___x_1998_, 1);
lean_inc(v_a_2000_);
lean_dec_ref_known(v___x_1998_, 2);
v_decide_2001_ = lean_nat_dec_eq(v_a_2000_, v___x_1997_);
if (v_decide_2001_ == 0)
{
lean_object* v_tail_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; uint8_t v_tag_2005_; 
lean_dec(v_a_1999_);
v_tail_2002_ = lean_string_utf8_extract(v_s_1995_, v_a_2000_, v___x_1997_);
lean_dec(v_a_2000_);
lean_dec_ref(v_s_1995_);
v___x_2003_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_2004_ = lean_string_append(v___x_2003_, v_tail_2002_);
lean_dec_ref(v_tail_2002_);
v_tag_2005_ = 0;
struct lean_results_1 _res = {v___x_2004_, v_tag_2005_};
return _res;
}
else
{
uint8_t v_tag_2006_; 
lean_dec(v_a_2000_);
lean_dec_ref(v_s_1995_);
v_tag_2006_ = 1;
struct lean_results_1 _res = {v_a_1999_, v_tag_2006_};
return _res;
}
}
else
{
lean_object* v_a_2007_; uint8_t v_tag_2008_; 
lean_dec_ref(v_s_1995_);
v_a_2007_ = lean_ctor_get(v___x_1998_, 0);
lean_inc(v_a_2007_);
lean_dec_ref_known(v___x_1998_, 2);
v_tag_2008_ = 0;
struct lean_results_1 _res = {v_a_2007_, v_tag_2008_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_parse___boxed(lean_object* v_s_2009_){
_start:
{
lean_object* v_res_2010_; 
{
struct lean_results_1 _res = l_Lake_VerComparator_parse(v_s_2009_);
v_res_2010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2010_, 0, _res.v0);
}
return v_res_2010_;
}
}
LEAN_EXPORT uint8_t l_Lake_VerComparator_test(lean_object* v_self_2011_, lean_object* v_ver_2012_){
_start:
{
lean_object* v_ver_2013_; uint8_t v_op_2014_; uint8_t v_includeSuffixes_2015_; lean_object* v_ver_2017_; 
v_ver_2013_ = lean_ctor_get(v_self_2011_, 0);
v_op_2014_ = lean_ctor_get_uint8(v_self_2011_, sizeof(void*)*1);
v_includeSuffixes_2015_ = lean_ctor_get_uint8(v_self_2011_, sizeof(void*)*1 + 1);
if (v_includeSuffixes_2015_ == 0)
{
lean_object* v_toSemVerCore_2034_; lean_object* v_specialDescr_2035_; lean_object* v___x_2036_; uint8_t v___x_2037_; 
v_toSemVerCore_2034_ = lean_ctor_get(v_ver_2012_, 0);
v_specialDescr_2035_ = lean_ctor_get(v_ver_2012_, 1);
v___x_2036_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_2037_ = lean_string_dec_eq(v_specialDescr_2035_, v___x_2036_);
if (v___x_2037_ == 0)
{
lean_object* v_toSemVerCore_2038_; lean_object* v_specialDescr_2039_; uint8_t v___x_2040_; 
v_toSemVerCore_2038_ = lean_ctor_get(v_ver_2013_, 0);
v_specialDescr_2039_ = lean_ctor_get(v_ver_2013_, 1);
v___x_2040_ = lean_string_dec_eq(v_specialDescr_2039_, v___x_2036_);
if (v___x_2040_ == 0)
{
uint8_t v___x_2041_; 
v___x_2041_ = l_Lake_instDecidableEqSemVerCore_decEq(v_toSemVerCore_2038_, v_toSemVerCore_2034_);
if (v___x_2041_ == 0)
{
return v___x_2041_;
}
else
{
switch(v_op_2014_)
{
case 0:
{
uint8_t v___x_2042_; 
v___x_2042_ = lean_string_dec_lt(v_specialDescr_2035_, v_specialDescr_2039_);
return v___x_2042_;
}
case 1:
{
uint8_t v___x_2043_; 
v___x_2043_ = l_String_decLE(v_specialDescr_2035_, v_specialDescr_2039_);
return v___x_2043_;
}
case 2:
{
uint8_t v___x_2044_; 
v___x_2044_ = lean_string_dec_lt(v_specialDescr_2039_, v_specialDescr_2035_);
return v___x_2044_;
}
case 3:
{
uint8_t v___x_2045_; 
v___x_2045_ = l_String_decLE(v_specialDescr_2039_, v_specialDescr_2035_);
return v___x_2045_;
}
case 4:
{
uint8_t v___x_2046_; 
v___x_2046_ = lean_string_dec_eq(v_specialDescr_2035_, v_specialDescr_2039_);
return v___x_2046_;
}
case 5:
{
uint8_t v___x_2047_; 
v___x_2047_ = lean_string_dec_eq(v_specialDescr_2035_, v_specialDescr_2039_);
if (v___x_2047_ == 0)
{
return v___x_2041_;
}
else
{
return v___x_2040_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_includeSuffixes_2015_;
}
}
else
{
v_ver_2017_ = v_ver_2012_;
goto v___jp_2016_;
}
}
else
{
v_ver_2017_ = v_ver_2012_;
goto v___jp_2016_;
}
v___jp_2016_:
{
switch(v_op_2014_)
{
case 0:
{
uint8_t v___x_2018_; 
v___x_2018_ = l_Lake_StdVer_compare(v_ver_2017_, v_ver_2013_);
if (v___x_2018_ == 0)
{
uint8_t v___x_2019_; 
v___x_2019_ = 1;
return v___x_2019_;
}
else
{
uint8_t v___x_2020_; 
v___x_2020_ = 0;
return v___x_2020_;
}
}
case 1:
{
uint8_t v___x_2021_; 
v___x_2021_ = l_Lake_StdVer_compare(v_ver_2017_, v_ver_2013_);
if (v___x_2021_ == 2)
{
uint8_t v___x_2022_; 
v___x_2022_ = 0;
return v___x_2022_;
}
else
{
uint8_t v___x_2023_; 
v___x_2023_ = 1;
return v___x_2023_;
}
}
case 2:
{
uint8_t v___x_2024_; 
v___x_2024_ = l_Lake_StdVer_compare(v_ver_2013_, v_ver_2017_);
if (v___x_2024_ == 0)
{
uint8_t v___x_2025_; 
v___x_2025_ = 1;
return v___x_2025_;
}
else
{
uint8_t v___x_2026_; 
v___x_2026_ = 0;
return v___x_2026_;
}
}
case 3:
{
uint8_t v___x_2027_; 
v___x_2027_ = l_Lake_StdVer_compare(v_ver_2013_, v_ver_2017_);
if (v___x_2027_ == 2)
{
uint8_t v___x_2028_; 
v___x_2028_ = 0;
return v___x_2028_;
}
else
{
uint8_t v___x_2029_; 
v___x_2029_ = 1;
return v___x_2029_;
}
}
case 4:
{
uint8_t v___x_2030_; 
v___x_2030_ = l_Lake_instDecidableEqStdVer_decEq(v_ver_2017_, v_ver_2013_);
return v___x_2030_;
}
case 5:
{
uint8_t v___x_2031_; 
v___x_2031_ = l_Lake_instDecidableEqStdVer_decEq(v_ver_2017_, v_ver_2013_);
if (v___x_2031_ == 0)
{
uint8_t v___x_2032_; 
v___x_2032_ = 1;
return v___x_2032_;
}
else
{
uint8_t v___x_2033_; 
v___x_2033_ = 0;
return v___x_2033_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_test___boxed(lean_object* v_self_2048_, lean_object* v_ver_2049_){
_start:
{
uint8_t v_res_2050_; lean_object* v_r_2051_; 
v_res_2050_ = l_Lake_VerComparator_test(v_self_2048_, v_ver_2049_);
lean_dec_ref(v_ver_2049_);
lean_dec_ref(v_self_2048_);
v_r_2051_ = lean_box(v_res_2050_);
return v_r_2051_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_toString(lean_object* v_self_2052_){
_start:
{
lean_object* v_ver_2053_; uint8_t v_op_2054_; uint8_t v_includeSuffixes_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
v_ver_2053_ = lean_ctor_get(v_self_2052_, 0);
v_op_2054_ = lean_ctor_get_uint8(v_self_2052_, sizeof(void*)*1);
v_includeSuffixes_2055_ = lean_ctor_get_uint8(v_self_2052_, sizeof(void*)*1 + 1);
v___x_2056_ = l_Lake_ComparatorOp_toString(v_op_2054_);
v___x_2057_ = l_Lake_StdVer_toString(v_ver_2053_);
v___x_2058_ = lean_string_append(v___x_2056_, v___x_2057_);
lean_dec_ref(v___x_2057_);
if (v_includeSuffixes_2055_ == 0)
{
return v___x_2058_;
}
else
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = ((lean_object*)(l_Lake_StdVer_toString___closed__0));
v___x_2060_ = lean_string_append(v___x_2058_, v___x_2059_);
return v___x_2060_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_toString___boxed(lean_object* v_self_2061_){
_start:
{
lean_object* v_res_2062_; 
v_res_2062_ = l_Lake_VerComparator_toString(v_self_2061_);
lean_dec_ref(v_self_2061_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_x_2065_, lean_object* v_x_2066_, lean_object* v_x_2067_){
_start:
{
if (!lean_is_scalar(v_x_2067_))
{
lean_object* v_head_2068_; lean_object* v_tail_2069_; lean_object* v___x_2071_; uint8_t v_isShared_2072_; uint8_t v_isSharedCheck_2079_; 
v_head_2068_ = lean_ctor_get(v_x_2067_, 0);
v_tail_2069_ = lean_ctor_get(v_x_2067_, 1);
v_isSharedCheck_2079_ = !lean_is_exclusive(v_x_2067_);
if (v_isSharedCheck_2079_ == 0)
{
v___x_2071_ = v_x_2067_;
v_isShared_2072_ = v_isSharedCheck_2079_;
goto v_resetjp_2070_;
}
else
{
lean_inc(v_tail_2069_);
lean_inc(v_head_2068_);
lean_dec(v_x_2067_);
v___x_2071_ = lean_box(0);
v_isShared_2072_ = v_isSharedCheck_2079_;
goto v_resetjp_2070_;
}
v_resetjp_2070_:
{
lean_object* v___x_2074_; 
lean_inc(v_x_2065_);
if (v_isShared_2072_ == 0)
{
lean_ctor_set_tag(v___x_2071_, 5);
lean_ctor_set(v___x_2071_, 1, v_x_2065_);
lean_ctor_set(v___x_2071_, 0, v_x_2066_);
v___x_2074_ = v___x_2071_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_x_2066_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_x_2065_);
v___x_2074_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2075_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2068_);
v___x_2076_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2074_);
lean_ctor_set(v___x_2076_, 1, v___x_2075_);
v_x_2066_ = v___x_2076_;
v_x_2067_ = v_tail_2069_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2065_);
return v_x_2066_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_2080_, lean_object* v_x_2081_, lean_object* v_x_2082_){
_start:
{
if (!lean_is_scalar(v_x_2082_))
{
lean_object* v_head_2083_; lean_object* v_tail_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2094_; 
v_head_2083_ = lean_ctor_get(v_x_2082_, 0);
v_tail_2084_ = lean_ctor_get(v_x_2082_, 1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_x_2082_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2086_ = v_x_2082_;
v_isShared_2087_ = v_isSharedCheck_2094_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_tail_2084_);
lean_inc(v_head_2083_);
lean_dec(v_x_2082_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2094_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2089_; 
lean_inc(v_x_2080_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set_tag(v___x_2086_, 5);
lean_ctor_set(v___x_2086_, 1, v_x_2080_);
lean_ctor_set(v___x_2086_, 0, v_x_2081_);
v___x_2089_ = v___x_2086_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_x_2081_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_x_2080_);
v___x_2089_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2090_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2083_);
v___x_2091_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2089_);
lean_ctor_set(v___x_2091_, 1, v___x_2090_);
v___x_2092_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2_spec__4(v_x_2080_, v___x_2091_, v_tail_2084_);
return v___x_2092_;
}
}
}
else
{
lean_dec(v_x_2080_);
return v_x_2081_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1(lean_object* v_x_2095_, lean_object* v_x_2096_){
_start:
{
if (!lean_is_scalar(v_x_2095_))
{
lean_object* v_tail_2098_; 
v_tail_2098_ = lean_ctor_get(v_x_2095_, 1);
if (!lean_is_scalar(v_tail_2098_))
{
lean_object* v_head_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
lean_inc_ref(v_tail_2098_);
v_head_2101_ = lean_ctor_get(v_x_2095_, 0);
lean_inc(v_head_2101_);
lean_dec_ref_known(v_x_2095_, 2);
v___x_2102_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2101_);
v___x_2103_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2(v_x_2096_, v___x_2102_, v_tail_2098_);
return v___x_2103_;
}
else
{
lean_object* v_head_2099_; lean_object* v___x_2100_; 
lean_dec(v_x_2096_);
v_head_2099_ = lean_ctor_get(v_x_2095_, 0);
lean_inc(v_head_2099_);
lean_dec_ref_known(v_x_2095_, 2);
v___x_2100_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2099_);
return v___x_2100_;
}
}
else
{
lean_object* v___x_2097_; 
lean_dec(v_x_2096_);
v___x_2097_ = lean_box(0);
return v___x_2097_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__0));
v___x_2110_ = lean_string_length(v___x_2109_);
return v___x_2110_;
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2111_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3, &l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3_once, _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3);
v___x_2112_ = lean_nat_to_int(v___x_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(lean_object* v_xs_2120_){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; 
v___x_2121_ = lean_array_get_size(v_xs_2120_);
v___x_2122_ = lean_unsigned_to_nat(0u);
v___x_2123_ = lean_nat_dec_eq(v___x_2121_, v___x_2122_);
if (v___x_2123_ == 0)
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; 
v___x_2124_ = lean_array_to_list(v_xs_2120_);
v___x_2125_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1));
v___x_2126_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1(v___x_2124_, v___x_2125_);
v___x_2127_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4);
v___x_2128_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5));
v___x_2129_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
lean_ctor_set(v___x_2129_, 1, v___x_2126_);
v___x_2130_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6));
v___x_2131_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2129_);
lean_ctor_set(v___x_2131_, 1, v___x_2130_);
v___x_2132_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2127_);
lean_ctor_set(v___x_2132_, 1, v___x_2131_);
v___x_2133_ = l_Std_Format_fill(v___x_2132_);
return v___x_2133_;
}
else
{
lean_object* v___x_2134_; 
lean_dec_ref(v_xs_2120_);
v___x_2134_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8));
return v___x_2134_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1_spec__3(lean_object* v_x_2135_, lean_object* v_x_2136_, lean_object* v_x_2137_){
_start:
{
if (!lean_is_scalar(v_x_2137_))
{
lean_object* v_head_2138_; lean_object* v_tail_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2149_; 
v_head_2138_ = lean_ctor_get(v_x_2137_, 0);
v_tail_2139_ = lean_ctor_get(v_x_2137_, 1);
v_isSharedCheck_2149_ = !lean_is_exclusive(v_x_2137_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2141_ = v_x_2137_;
v_isShared_2142_ = v_isSharedCheck_2149_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_tail_2139_);
lean_inc(v_head_2138_);
lean_dec(v_x_2137_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2149_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2144_; 
lean_inc(v_x_2135_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set_tag(v___x_2141_, 5);
lean_ctor_set(v___x_2141_, 1, v_x_2135_);
lean_ctor_set(v___x_2141_, 0, v_x_2136_);
v___x_2144_ = v___x_2141_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v_x_2136_);
lean_ctor_set(v_reuseFailAlloc_2148_, 1, v_x_2135_);
v___x_2144_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2145_ = l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(v_head_2138_);
v___x_2146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2144_);
lean_ctor_set(v___x_2146_, 1, v___x_2145_);
v_x_2136_ = v___x_2146_;
v_x_2137_ = v_tail_2139_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2135_);
return v_x_2136_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1(lean_object* v_x_2150_, lean_object* v_x_2151_){
_start:
{
if (!lean_is_scalar(v_x_2150_))
{
lean_object* v_tail_2153_; 
v_tail_2153_ = lean_ctor_get(v_x_2150_, 1);
if (!lean_is_scalar(v_tail_2153_))
{
lean_object* v_head_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; 
lean_inc_ref(v_tail_2153_);
v_head_2156_ = lean_ctor_get(v_x_2150_, 0);
lean_inc(v_head_2156_);
lean_dec_ref_known(v_x_2150_, 2);
v___x_2157_ = l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(v_head_2156_);
v___x_2158_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1_spec__3(v_x_2151_, v___x_2157_, v_tail_2153_);
return v___x_2158_;
}
else
{
lean_object* v_head_2154_; lean_object* v___x_2155_; 
lean_dec(v_x_2151_);
v_head_2154_ = lean_ctor_get(v_x_2150_, 0);
lean_inc(v_head_2154_);
lean_dec_ref_known(v_x_2150_, 2);
v___x_2155_ = l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(v_head_2154_);
return v___x_2155_;
}
}
else
{
lean_object* v___x_2152_; 
lean_dec(v_x_2151_);
v___x_2152_ = lean_box(0);
return v___x_2152_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lake_instReprVerRange_repr_spec__0(lean_object* v_xs_2159_){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; uint8_t v___x_2162_; 
v___x_2160_ = lean_array_get_size(v_xs_2159_);
v___x_2161_ = lean_unsigned_to_nat(0u);
v___x_2162_ = lean_nat_dec_eq(v___x_2160_, v___x_2161_);
if (v___x_2162_ == 0)
{
lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2163_ = lean_array_to_list(v_xs_2159_);
v___x_2164_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1));
v___x_2165_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1(v___x_2163_, v___x_2164_);
v___x_2166_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4);
v___x_2167_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5));
v___x_2168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2167_);
lean_ctor_set(v___x_2168_, 1, v___x_2165_);
v___x_2169_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6));
v___x_2170_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2168_);
lean_ctor_set(v___x_2170_, 1, v___x_2169_);
v___x_2171_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2166_);
lean_ctor_set(v___x_2171_, 1, v___x_2170_);
v___x_2172_ = l_Std_Format_fill(v___x_2171_);
return v___x_2172_;
}
else
{
lean_object* v___x_2173_; 
lean_dec_ref(v_xs_2159_);
v___x_2173_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8));
return v___x_2173_;
}
}
}
static lean_object* _init_l_Lake_instReprVerRange_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2183_ = lean_unsigned_to_nat(12u);
v___x_2184_ = lean_nat_to_int(v___x_2183_);
return v___x_2184_;
}
}
static lean_object* _init_l_Lake_instReprVerRange_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; 
v___x_2188_ = lean_unsigned_to_nat(11u);
v___x_2189_ = lean_nat_to_int(v___x_2188_);
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr___redArg(lean_object* v_x_2190_){
_start:
{
lean_object* v_toString_2191_; lean_object* v_clauses_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2226_; 
v_toString_2191_ = lean_ctor_get(v_x_2190_, 0);
v_clauses_2192_ = lean_ctor_get(v_x_2190_, 1);
v_isSharedCheck_2226_ = !lean_is_exclusive(v_x_2190_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2194_ = v_x_2190_;
v_isShared_2195_ = v_isSharedCheck_2226_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_clauses_2192_);
lean_inc(v_toString_2191_);
lean_dec(v_x_2190_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2226_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2202_; 
v___x_2196_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_2197_ = ((lean_object*)(l_Lake_instReprVerRange_repr___redArg___closed__3));
v___x_2198_ = lean_obj_once(&l_Lake_instReprVerRange_repr___redArg___closed__4, &l_Lake_instReprVerRange_repr___redArg___closed__4_once, _init_l_Lake_instReprVerRange_repr___redArg___closed__4);
v___x_2199_ = l_String_quote(v_toString_2191_);
v___x_2200_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2199_);
if (v_isShared_2195_ == 0)
{
lean_ctor_set_tag(v___x_2194_, 4);
lean_ctor_set(v___x_2194_, 1, v___x_2200_);
lean_ctor_set(v___x_2194_, 0, v___x_2198_);
v___x_2202_ = v___x_2194_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v___x_2198_);
lean_ctor_set(v_reuseFailAlloc_2225_, 1, v___x_2200_);
v___x_2202_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
uint8_t v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; 
v___x_2203_ = 0;
v___x_2204_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2204_, 0, v___x_2202_);
lean_ctor_set_uint8(v___x_2204_, sizeof(void*)*1, v___x_2203_);
v___x_2205_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2197_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
v___x_2206_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_2207_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2205_);
lean_ctor_set(v___x_2207_, 1, v___x_2206_);
v___x_2208_ = lean_box(1);
v___x_2209_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2207_);
lean_ctor_set(v___x_2209_, 1, v___x_2208_);
v___x_2210_ = ((lean_object*)(l_Lake_instReprVerRange_repr___redArg___closed__6));
v___x_2211_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2209_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
v___x_2212_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2211_);
lean_ctor_set(v___x_2212_, 1, v___x_2196_);
v___x_2213_ = lean_obj_once(&l_Lake_instReprVerRange_repr___redArg___closed__7, &l_Lake_instReprVerRange_repr___redArg___closed__7_once, _init_l_Lake_instReprVerRange_repr___redArg___closed__7);
v___x_2214_ = l_Array_repr___at___00Lake_instReprVerRange_repr_spec__0(v_clauses_2192_);
v___x_2215_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2213_);
lean_ctor_set(v___x_2215_, 1, v___x_2214_);
v___x_2216_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
lean_ctor_set_uint8(v___x_2216_, sizeof(void*)*1, v___x_2203_);
v___x_2217_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2212_);
lean_ctor_set(v___x_2217_, 1, v___x_2216_);
v___x_2218_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_2219_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_2220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2220_, 0, v___x_2219_);
lean_ctor_set(v___x_2220_, 1, v___x_2217_);
v___x_2221_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_2222_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2220_);
lean_ctor_set(v___x_2222_, 1, v___x_2221_);
v___x_2223_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2223_, 0, v___x_2218_);
lean_ctor_set(v___x_2223_, 1, v___x_2222_);
v___x_2224_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2224_, 0, v___x_2223_);
lean_ctor_set_uint8(v___x_2224_, sizeof(void*)*1, v___x_2203_);
return v___x_2224_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr(lean_object* v_x_2227_, lean_object* v_prec_2228_){
_start:
{
lean_object* v___x_2229_; 
v___x_2229_ = l_Lake_instReprVerRange_repr___redArg(v_x_2227_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr___boxed(lean_object* v_x_2230_, lean_object* v_prec_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Lake_instReprVerRange_repr(v_x_2230_, v_prec_2231_);
lean_dec(v_prec_2231_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_instToString___lam__0(lean_object* v_self_2242_){
_start:
{
lean_object* v_toString_2243_; 
v_toString_2243_ = lean_ctor_get(v_self_2242_, 0);
lean_inc_ref(v_toString_2243_);
return v_toString_2243_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_instToString___lam__0___boxed(lean_object* v_self_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l_Lake_VerRange_instToString___lam__0(v_self_2244_);
lean_dec_ref(v_self_2244_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(lean_object* v_as_2249_, size_t v_i_2250_, size_t v_stop_2251_, lean_object* v_b_2252_){
_start:
{
uint8_t v___x_2253_; 
v___x_2253_ = lean_usize_dec_eq(v_i_2250_, v_stop_2251_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; size_t v___x_2259_; size_t v___x_2260_; 
v___x_2254_ = lean_array_uget_borrowed(v_as_2249_, v_i_2250_);
v___x_2255_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___closed__0));
v___x_2256_ = lean_string_append(v_b_2252_, v___x_2255_);
v___x_2257_ = l_Lake_VerComparator_toString(v___x_2254_);
v___x_2258_ = lean_string_append(v___x_2256_, v___x_2257_);
lean_dec_ref(v___x_2257_);
v___x_2259_ = ((size_t)1ULL);
v___x_2260_ = lean_usize_add(v_i_2250_, v___x_2259_);
v_i_2250_ = v___x_2260_;
v_b_2252_ = v___x_2258_;
goto _start;
}
else
{
return v_b_2252_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___boxed(lean_object* v_as_2262_, lean_object* v_i_2263_, lean_object* v_stop_2264_, lean_object* v_b_2265_){
_start:
{
size_t v_i_boxed_2266_; size_t v_stop_boxed_2267_; lean_object* v_res_2268_; 
v_i_boxed_2266_ = lean_unbox_usize(v_i_2263_);
lean_dec(v_i_2263_);
v_stop_boxed_2267_ = lean_unbox_usize(v_stop_2264_);
lean_dec(v_stop_2264_);
v_res_2268_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(v_as_2262_, v_i_boxed_2266_, v_stop_boxed_2267_, v_b_2265_);
lean_dec_ref(v_as_2262_);
return v_res_2268_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(lean_object* v_ands_2270_){
_start:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; uint8_t v___x_2273_; 
v___x_2271_ = lean_array_get_size(v_ands_2270_);
v___x_2272_ = lean_unsigned_to_nat(0u);
v___x_2273_ = lean_nat_dec_eq(v___x_2271_, v___x_2272_);
if (v___x_2273_ == 0)
{
lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; uint8_t v___x_2277_; 
v___x_2274_ = lean_array_fget_borrowed(v_ands_2270_, v___x_2272_);
v___x_2275_ = l_Lake_VerComparator_toString(v___x_2274_);
v___x_2276_ = lean_unsigned_to_nat(1u);
v___x_2277_ = lean_nat_dec_lt(v___x_2276_, v___x_2271_);
if (v___x_2277_ == 0)
{
return v___x_2275_;
}
else
{
size_t v___x_2278_; size_t v___x_2279_; lean_object* v___x_2280_; 
v___x_2278_ = ((size_t)1ULL);
v___x_2279_ = lean_usize_of_nat(v___x_2271_);
v___x_2280_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(v_ands_2270_, v___x_2278_, v___x_2279_, v___x_2275_);
return v___x_2280_;
}
}
else
{
lean_object* v___x_2281_; 
v___x_2281_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___closed__0));
return v___x_2281_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___boxed(lean_object* v_ands_2282_){
_start:
{
lean_object* v_res_2283_; 
v_res_2283_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(v_ands_2282_);
lean_dec_ref(v_ands_2282_);
return v_res_2283_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(lean_object* v_as_2285_, size_t v_i_2286_, size_t v_stop_2287_, lean_object* v_b_2288_){
_start:
{
uint8_t v___x_2289_; 
v___x_2289_ = lean_usize_dec_eq(v_i_2286_, v_stop_2287_);
if (v___x_2289_ == 0)
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; size_t v___x_2295_; size_t v___x_2296_; 
v___x_2290_ = lean_array_uget_borrowed(v_as_2285_, v_i_2286_);
v___x_2291_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___closed__0));
v___x_2292_ = lean_string_append(v_b_2288_, v___x_2291_);
v___x_2293_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(v___x_2290_);
v___x_2294_ = lean_string_append(v___x_2292_, v___x_2293_);
lean_dec_ref(v___x_2293_);
v___x_2295_ = ((size_t)1ULL);
v___x_2296_ = lean_usize_add(v_i_2286_, v___x_2295_);
v_i_2286_ = v___x_2296_;
v_b_2288_ = v___x_2294_;
goto _start;
}
else
{
return v_b_2288_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___boxed(lean_object* v_as_2298_, lean_object* v_i_2299_, lean_object* v_stop_2300_, lean_object* v_b_2301_){
_start:
{
size_t v_i_boxed_2302_; size_t v_stop_boxed_2303_; lean_object* v_res_2304_; 
v_i_boxed_2302_ = lean_unbox_usize(v_i_2299_);
lean_dec(v_i_2299_);
v_stop_boxed_2303_ = lean_unbox_usize(v_stop_2300_);
lean_dec(v_stop_2300_);
v_res_2304_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(v_as_2298_, v_i_boxed_2302_, v_stop_boxed_2303_, v_b_2301_);
lean_dec_ref(v_as_2298_);
return v_res_2304_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(lean_object* v_ors_2305_){
_start:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; uint8_t v___x_2308_; 
v___x_2306_ = lean_array_get_size(v_ors_2305_);
v___x_2307_ = lean_unsigned_to_nat(0u);
v___x_2308_ = lean_nat_dec_eq(v___x_2306_, v___x_2307_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; 
v___x_2309_ = lean_array_fget_borrowed(v_ors_2305_, v___x_2307_);
v___x_2310_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(v___x_2309_);
v___x_2311_ = lean_unsigned_to_nat(1u);
v___x_2312_ = lean_nat_dec_lt(v___x_2311_, v___x_2306_);
if (v___x_2312_ == 0)
{
return v___x_2310_;
}
else
{
size_t v___x_2313_; size_t v___x_2314_; lean_object* v___x_2315_; 
v___x_2313_ = ((size_t)1ULL);
v___x_2314_ = lean_usize_of_nat(v___x_2306_);
v___x_2315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(v_ors_2305_, v___x_2313_, v___x_2314_, v___x_2310_);
return v___x_2315_;
}
}
else
{
lean_object* v___x_2316_; 
v___x_2316_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
return v___x_2316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs___boxed(lean_object* v_ors_2317_){
_start:
{
lean_object* v_res_2318_; 
v_res_2318_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(v_ors_2317_);
lean_dec_ref(v_ors_2317_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_ofClauses(lean_object* v_clauses_2319_){
_start:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2320_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(v_clauses_2319_);
v___x_2321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2321_, 0, v___x_2320_);
lean_ctor_set(v___x_2321_, 1, v_clauses_2319_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_appendRange(lean_object* v_ands_2322_, lean_object* v_minVer_2323_, lean_object* v_maxVer_2324_, lean_object* v_specialDescr_2325_){
_start:
{
lean_object* v_minVer_2326_; lean_object* v___x_2327_; lean_object* v_maxVer_2328_; uint8_t v___x_2329_; uint8_t v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; uint8_t v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v_minVer_2326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2326_, 0, v_minVer_2323_);
lean_ctor_set(v_minVer_2326_, 1, v_specialDescr_2325_);
v___x_2327_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2328_, 0, v_maxVer_2324_);
lean_ctor_set(v_maxVer_2328_, 1, v___x_2327_);
v___x_2329_ = 3;
v___x_2330_ = 0;
v___x_2331_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2331_, 0, v_minVer_2326_);
lean_ctor_set_uint8(v___x_2331_, sizeof(void*)*1, v___x_2329_);
lean_ctor_set_uint8(v___x_2331_, sizeof(void*)*1 + 1, v___x_2330_);
v___x_2332_ = lean_array_push(v_ands_2322_, v___x_2331_);
v___x_2333_ = 0;
v___x_2334_ = 1;
v___x_2335_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2335_, 0, v_maxVer_2328_);
lean_ctor_set_uint8(v___x_2335_, sizeof(void*)*1, v___x_2333_);
lean_ctor_set_uint8(v___x_2335_, sizeof(void*)*1 + 1, v___x_2334_);
v___x_2336_ = lean_array_push(v___x_2332_, v___x_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde(lean_object* v_s_2339_, lean_object* v_ands_2340_, lean_object* v_a_2341_){
_start:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v_a_2345_; lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2517_; 
v___x_2342_ = lean_unsigned_to_nat(0u);
v___x_2343_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_2341_);
lean_inc_ref(v_s_2339_);
v___x_2344_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_2339_, v___x_2343_, v_a_2341_, v_a_2341_);
v_a_2345_ = lean_ctor_get(v___x_2344_, 0);
v_a_2346_ = lean_ctor_get(v___x_2344_, 1);
v_isSharedCheck_2517_ = !lean_is_exclusive(v___x_2344_);
if (v_isSharedCheck_2517_ == 0)
{
v___x_2348_ = v___x_2344_;
v_isShared_2349_ = v_isSharedCheck_2517_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_inc(v_a_2345_);
lean_dec(v___x_2344_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2517_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2350_; 
v___x_2350_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_2339_, v_a_2346_);
lean_dec_ref(v_s_2339_);
if (lean_ptr_tag(v___x_2350_) == 0)
{
lean_object* v_a_2351_; lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2507_; 
v_a_2351_ = lean_ctor_get(v___x_2350_, 0);
v_a_2352_ = lean_ctor_get(v___x_2350_, 1);
v_isSharedCheck_2507_ = !lean_is_exclusive(v___x_2350_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2354_ = v___x_2350_;
v_isShared_2355_ = v_isSharedCheck_2507_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_inc(v_a_2351_);
lean_dec(v___x_2350_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2507_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2356_ = lean_array_get_size(v_a_2345_);
v___x_2357_ = lean_unsigned_to_nat(1u);
v___x_2358_ = lean_nat_dec_eq(v___x_2356_, v___x_2357_);
if (v___x_2358_ == 0)
{
lean_object* v___x_2359_; uint8_t v___x_2360_; 
v___x_2359_ = lean_unsigned_to_nat(2u);
v___x_2360_ = lean_nat_dec_eq(v___x_2356_, v___x_2359_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2361_; uint8_t v___x_2362_; 
v___x_2361_ = lean_unsigned_to_nat(3u);
v___x_2362_ = lean_nat_dec_eq(v___x_2356_, v___x_2361_);
if (v___x_2362_ == 0)
{
lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2369_; 
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec(v_a_2345_);
lean_dec_ref(v_ands_2340_);
v___x_2363_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__0));
v___x_2364_ = l_Nat_reprFast(v___x_2356_);
v___x_2365_ = lean_string_append(v___x_2363_, v___x_2364_);
lean_dec_ref(v___x_2364_);
v___x_2366_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1));
v___x_2367_ = lean_string_append(v___x_2365_, v___x_2366_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2367_);
v___x_2369_ = v___x_2354_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v___x_2367_);
lean_ctor_set(v_reuseFailAlloc_2370_, 1, v_a_2352_);
v___x_2369_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
return v___x_2369_;
}
}
else
{
lean_object* v___x_2371_; lean_object* v___x_2372_; 
v___x_2371_ = lean_array_fget_borrowed(v_a_2345_, v___x_2342_);
lean_inc(v___x_2371_);
v___x_2372_ = lean_string_slice_to_nat(v___x_2371_);
if (lean_obj_tag(v___x_2372_) == 1)
{
lean_object* v_val_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; 
v_val_2373_ = lean_ctor_get(v___x_2372_, 0);
lean_inc(v_val_2373_);
lean_dec_ref_known(v___x_2372_, 1);
v___x_2374_ = lean_array_fget_borrowed(v_a_2345_, v___x_2357_);
lean_inc(v___x_2374_);
v___x_2375_ = lean_string_slice_to_nat(v___x_2374_);
if (lean_obj_tag(v___x_2375_) == 1)
{
lean_object* v_val_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; 
v_val_2376_ = lean_ctor_get(v___x_2375_, 0);
lean_inc(v_val_2376_);
lean_dec_ref_known(v___x_2375_, 1);
v___x_2377_ = lean_array_fget(v_a_2345_, v___x_2359_);
lean_dec(v_a_2345_);
lean_inc(v___x_2377_);
v___x_2378_ = lean_string_slice_to_nat(v___x_2377_);
if (lean_obj_tag(v___x_2378_) == 1)
{
lean_object* v_val_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v_minVer_2384_; 
lean_dec(v___x_2377_);
v_val_2379_ = lean_ctor_get(v___x_2378_, 0);
lean_inc(v_val_2379_);
lean_dec_ref_known(v___x_2378_, 1);
lean_inc(v_val_2376_);
lean_inc(v_val_2373_);
v___x_2380_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2380_, 0, v_val_2373_);
lean_ctor_set(v___x_2380_, 1, v_val_2376_);
lean_ctor_set(v___x_2380_, 2, v_val_2379_);
v___x_2381_ = lean_nat_add(v_val_2376_, v___x_2357_);
lean_dec(v_val_2376_);
v___x_2382_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2382_, 0, v_val_2373_);
lean_ctor_set(v___x_2382_, 1, v___x_2381_);
lean_ctor_set(v___x_2382_, 2, v___x_2342_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 1, v_a_2351_);
lean_ctor_set(v___x_2348_, 0, v___x_2380_);
v_minVer_2384_ = v___x_2348_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v___x_2380_);
lean_ctor_set(v_reuseFailAlloc_2396_, 1, v_a_2351_);
v_minVer_2384_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
lean_object* v___x_2385_; lean_object* v_maxVer_2386_; uint8_t v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; uint8_t v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2394_; 
v___x_2385_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2386_, 0, v___x_2382_);
lean_ctor_set(v_maxVer_2386_, 1, v___x_2385_);
v___x_2387_ = 3;
v___x_2388_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2388_, 0, v_minVer_2384_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*1, v___x_2387_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*1 + 1, v___x_2360_);
v___x_2389_ = lean_array_push(v_ands_2340_, v___x_2388_);
v___x_2390_ = 0;
v___x_2391_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2391_, 0, v_maxVer_2386_);
lean_ctor_set_uint8(v___x_2391_, sizeof(void*)*1, v___x_2390_);
lean_ctor_set_uint8(v___x_2391_, sizeof(void*)*1 + 1, v___x_2362_);
v___x_2392_ = lean_array_push(v___x_2389_, v___x_2391_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2392_);
v___x_2394_ = v___x_2354_;
goto v_reusejp_2393_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v___x_2392_);
lean_ctor_set(v_reuseFailAlloc_2395_, 1, v_a_2352_);
v___x_2394_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2393_;
}
v_reusejp_2393_:
{
return v___x_2394_;
}
}
}
else
{
lean_object* v_str_2397_; lean_object* v_startInclusive_2398_; lean_object* v_endExclusive_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2406_; 
lean_dec(v___x_2378_);
lean_dec(v_val_2376_);
lean_dec(v_val_2373_);
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec_ref(v_ands_2340_);
v_str_2397_ = lean_ctor_get(v___x_2377_, 0);
lean_inc_ref(v_str_2397_);
v_startInclusive_2398_ = lean_ctor_get(v___x_2377_, 1);
lean_inc(v_startInclusive_2398_);
v_endExclusive_2399_ = lean_ctor_get(v___x_2377_, 2);
lean_inc(v_endExclusive_2399_);
lean_dec(v___x_2377_);
v___x_2400_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3));
v___x_2401_ = lean_string_utf8_extract_fast(v_str_2397_, v_startInclusive_2398_, v_endExclusive_2399_);
lean_dec(v_endExclusive_2399_);
lean_dec(v_startInclusive_2398_);
lean_dec_ref(v_str_2397_);
v___x_2402_ = lean_string_append(v___x_2400_, v___x_2401_);
lean_dec_ref(v___x_2401_);
v___x_2403_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2404_ = lean_string_append(v___x_2402_, v___x_2403_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2404_);
v___x_2406_ = v___x_2354_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v___x_2404_);
lean_ctor_set(v_reuseFailAlloc_2407_, 1, v_a_2352_);
v___x_2406_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
return v___x_2406_;
}
}
}
else
{
lean_object* v_str_2408_; lean_object* v_startInclusive_2409_; lean_object* v_endExclusive_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2417_; 
lean_inc(v___x_2374_);
lean_dec(v___x_2375_);
lean_dec(v_val_2373_);
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec(v_a_2345_);
lean_dec_ref(v_ands_2340_);
v_str_2408_ = lean_ctor_get(v___x_2374_, 0);
lean_inc_ref(v_str_2408_);
v_startInclusive_2409_ = lean_ctor_get(v___x_2374_, 1);
lean_inc(v_startInclusive_2409_);
v_endExclusive_2410_ = lean_ctor_get(v___x_2374_, 2);
lean_inc(v_endExclusive_2410_);
lean_dec(v___x_2374_);
v___x_2411_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2412_ = lean_string_utf8_extract_fast(v_str_2408_, v_startInclusive_2409_, v_endExclusive_2410_);
lean_dec(v_endExclusive_2410_);
lean_dec(v_startInclusive_2409_);
lean_dec_ref(v_str_2408_);
v___x_2413_ = lean_string_append(v___x_2411_, v___x_2412_);
lean_dec_ref(v___x_2412_);
v___x_2414_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2415_ = lean_string_append(v___x_2413_, v___x_2414_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2415_);
v___x_2417_ = v___x_2354_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2418_, 1, v_a_2352_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
else
{
lean_object* v_str_2419_; lean_object* v_startInclusive_2420_; lean_object* v_endExclusive_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2428_; 
lean_inc(v___x_2371_);
lean_dec(v___x_2372_);
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec(v_a_2345_);
lean_dec_ref(v_ands_2340_);
v_str_2419_ = lean_ctor_get(v___x_2371_, 0);
lean_inc_ref(v_str_2419_);
v_startInclusive_2420_ = lean_ctor_get(v___x_2371_, 1);
lean_inc(v_startInclusive_2420_);
v_endExclusive_2421_ = lean_ctor_get(v___x_2371_, 2);
lean_inc(v_endExclusive_2421_);
lean_dec(v___x_2371_);
v___x_2422_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2423_ = lean_string_utf8_extract_fast(v_str_2419_, v_startInclusive_2420_, v_endExclusive_2421_);
lean_dec(v_endExclusive_2421_);
lean_dec(v_startInclusive_2420_);
lean_dec_ref(v_str_2419_);
v___x_2424_ = lean_string_append(v___x_2422_, v___x_2423_);
lean_dec_ref(v___x_2423_);
v___x_2425_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2426_ = lean_string_append(v___x_2424_, v___x_2425_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2426_);
v___x_2428_ = v___x_2354_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v_a_2352_);
v___x_2428_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
return v___x_2428_;
}
}
}
}
else
{
lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___x_2430_ = lean_array_fget_borrowed(v_a_2345_, v___x_2342_);
lean_inc(v___x_2430_);
v___x_2431_ = lean_string_slice_to_nat(v___x_2430_);
if (lean_obj_tag(v___x_2431_) == 1)
{
lean_object* v_val_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; 
v_val_2432_ = lean_ctor_get(v___x_2431_, 0);
lean_inc(v_val_2432_);
lean_dec_ref_known(v___x_2431_, 1);
v___x_2433_ = lean_array_fget(v_a_2345_, v___x_2357_);
lean_dec(v_a_2345_);
lean_inc(v___x_2433_);
v___x_2434_ = lean_string_slice_to_nat(v___x_2433_);
if (lean_obj_tag(v___x_2434_) == 1)
{
lean_object* v_val_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v_minVer_2440_; 
lean_dec(v___x_2433_);
v_val_2435_ = lean_ctor_get(v___x_2434_, 0);
lean_inc_n(v_val_2435_, 2);
lean_dec_ref_known(v___x_2434_, 1);
lean_inc(v_val_2432_);
v___x_2436_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2436_, 0, v_val_2432_);
lean_ctor_set(v___x_2436_, 1, v_val_2435_);
lean_ctor_set(v___x_2436_, 2, v___x_2342_);
v___x_2437_ = lean_nat_add(v_val_2435_, v___x_2357_);
lean_dec(v_val_2435_);
v___x_2438_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2438_, 0, v_val_2432_);
lean_ctor_set(v___x_2438_, 1, v___x_2437_);
lean_ctor_set(v___x_2438_, 2, v___x_2342_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 1, v_a_2351_);
lean_ctor_set(v___x_2348_, 0, v___x_2436_);
v_minVer_2440_ = v___x_2348_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2452_; 
v_reuseFailAlloc_2452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2452_, 0, v___x_2436_);
lean_ctor_set(v_reuseFailAlloc_2452_, 1, v_a_2351_);
v_minVer_2440_ = v_reuseFailAlloc_2452_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
lean_object* v___x_2441_; lean_object* v_maxVer_2442_; uint8_t v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; uint8_t v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2450_; 
v___x_2441_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2442_, 0, v___x_2438_);
lean_ctor_set(v_maxVer_2442_, 1, v___x_2441_);
v___x_2443_ = 3;
v___x_2444_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2444_, 0, v_minVer_2440_);
lean_ctor_set_uint8(v___x_2444_, sizeof(void*)*1, v___x_2443_);
lean_ctor_set_uint8(v___x_2444_, sizeof(void*)*1 + 1, v___x_2358_);
v___x_2445_ = lean_array_push(v_ands_2340_, v___x_2444_);
v___x_2446_ = 0;
v___x_2447_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2447_, 0, v_maxVer_2442_);
lean_ctor_set_uint8(v___x_2447_, sizeof(void*)*1, v___x_2446_);
lean_ctor_set_uint8(v___x_2447_, sizeof(void*)*1 + 1, v___x_2360_);
v___x_2448_ = lean_array_push(v___x_2445_, v___x_2447_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2448_);
v___x_2450_ = v___x_2354_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v___x_2448_);
lean_ctor_set(v_reuseFailAlloc_2451_, 1, v_a_2352_);
v___x_2450_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2449_;
}
v_reusejp_2449_:
{
return v___x_2450_;
}
}
}
else
{
lean_object* v_str_2453_; lean_object* v_startInclusive_2454_; lean_object* v_endExclusive_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2462_; 
lean_dec(v___x_2434_);
lean_dec(v_val_2432_);
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec_ref(v_ands_2340_);
v_str_2453_ = lean_ctor_get(v___x_2433_, 0);
lean_inc_ref(v_str_2453_);
v_startInclusive_2454_ = lean_ctor_get(v___x_2433_, 1);
lean_inc(v_startInclusive_2454_);
v_endExclusive_2455_ = lean_ctor_get(v___x_2433_, 2);
lean_inc(v_endExclusive_2455_);
lean_dec(v___x_2433_);
v___x_2456_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2457_ = lean_string_utf8_extract_fast(v_str_2453_, v_startInclusive_2454_, v_endExclusive_2455_);
lean_dec(v_endExclusive_2455_);
lean_dec(v_startInclusive_2454_);
lean_dec_ref(v_str_2453_);
v___x_2458_ = lean_string_append(v___x_2456_, v___x_2457_);
lean_dec_ref(v___x_2457_);
v___x_2459_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2460_ = lean_string_append(v___x_2458_, v___x_2459_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2460_);
v___x_2462_ = v___x_2354_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2463_; 
v_reuseFailAlloc_2463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2463_, 0, v___x_2460_);
lean_ctor_set(v_reuseFailAlloc_2463_, 1, v_a_2352_);
v___x_2462_ = v_reuseFailAlloc_2463_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
return v___x_2462_;
}
}
}
else
{
lean_object* v_str_2464_; lean_object* v_startInclusive_2465_; lean_object* v_endExclusive_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2473_; 
lean_inc(v___x_2430_);
lean_dec(v___x_2431_);
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec(v_a_2345_);
lean_dec_ref(v_ands_2340_);
v_str_2464_ = lean_ctor_get(v___x_2430_, 0);
lean_inc_ref(v_str_2464_);
v_startInclusive_2465_ = lean_ctor_get(v___x_2430_, 1);
lean_inc(v_startInclusive_2465_);
v_endExclusive_2466_ = lean_ctor_get(v___x_2430_, 2);
lean_inc(v_endExclusive_2466_);
lean_dec(v___x_2430_);
v___x_2467_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2468_ = lean_string_utf8_extract_fast(v_str_2464_, v_startInclusive_2465_, v_endExclusive_2466_);
lean_dec(v_endExclusive_2466_);
lean_dec(v_startInclusive_2465_);
lean_dec_ref(v_str_2464_);
v___x_2469_ = lean_string_append(v___x_2467_, v___x_2468_);
lean_dec_ref(v___x_2468_);
v___x_2470_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2471_ = lean_string_append(v___x_2469_, v___x_2470_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2471_);
v___x_2473_ = v___x_2354_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2471_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v_a_2352_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
}
}
else
{
lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2475_ = lean_array_fget(v_a_2345_, v___x_2342_);
lean_dec(v_a_2345_);
lean_inc(v___x_2475_);
v___x_2476_ = lean_string_slice_to_nat(v___x_2475_);
if (lean_obj_tag(v___x_2476_) == 1)
{
lean_object* v_val_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v_minVer_2482_; 
lean_dec(v___x_2475_);
v_val_2477_ = lean_ctor_get(v___x_2476_, 0);
lean_inc_n(v_val_2477_, 2);
lean_dec_ref_known(v___x_2476_, 1);
v___x_2478_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2478_, 0, v_val_2477_);
lean_ctor_set(v___x_2478_, 1, v___x_2342_);
lean_ctor_set(v___x_2478_, 2, v___x_2342_);
v___x_2479_ = lean_nat_add(v_val_2477_, v___x_2357_);
lean_dec(v_val_2477_);
v___x_2480_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2479_);
lean_ctor_set(v___x_2480_, 1, v___x_2342_);
lean_ctor_set(v___x_2480_, 2, v___x_2342_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 1, v_a_2351_);
lean_ctor_set(v___x_2348_, 0, v___x_2478_);
v_minVer_2482_ = v___x_2348_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v___x_2478_);
lean_ctor_set(v_reuseFailAlloc_2495_, 1, v_a_2351_);
v_minVer_2482_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
lean_object* v___x_2483_; lean_object* v_maxVer_2484_; uint8_t v___x_2485_; uint8_t v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; uint8_t v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2493_; 
v___x_2483_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2484_, 0, v___x_2480_);
lean_ctor_set(v_maxVer_2484_, 1, v___x_2483_);
v___x_2485_ = 3;
v___x_2486_ = 0;
v___x_2487_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2487_, 0, v_minVer_2482_);
lean_ctor_set_uint8(v___x_2487_, sizeof(void*)*1, v___x_2485_);
lean_ctor_set_uint8(v___x_2487_, sizeof(void*)*1 + 1, v___x_2486_);
v___x_2488_ = lean_array_push(v_ands_2340_, v___x_2487_);
v___x_2489_ = 0;
v___x_2490_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2490_, 0, v_maxVer_2484_);
lean_ctor_set_uint8(v___x_2490_, sizeof(void*)*1, v___x_2489_);
lean_ctor_set_uint8(v___x_2490_, sizeof(void*)*1 + 1, v___x_2358_);
v___x_2491_ = lean_array_push(v___x_2488_, v___x_2490_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2491_);
v___x_2493_ = v___x_2354_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v___x_2491_);
lean_ctor_set(v_reuseFailAlloc_2494_, 1, v_a_2352_);
v___x_2493_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
return v___x_2493_;
}
}
}
else
{
lean_object* v_str_2496_; lean_object* v_startInclusive_2497_; lean_object* v_endExclusive_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2505_; 
lean_dec(v___x_2476_);
lean_dec(v_a_2351_);
lean_del_object(v___x_2348_);
lean_dec_ref(v_ands_2340_);
v_str_2496_ = lean_ctor_get(v___x_2475_, 0);
lean_inc_ref(v_str_2496_);
v_startInclusive_2497_ = lean_ctor_get(v___x_2475_, 1);
lean_inc(v_startInclusive_2497_);
v_endExclusive_2498_ = lean_ctor_get(v___x_2475_, 2);
lean_inc(v_endExclusive_2498_);
lean_dec(v___x_2475_);
v___x_2499_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2500_ = lean_string_utf8_extract_fast(v_str_2496_, v_startInclusive_2497_, v_endExclusive_2498_);
lean_dec(v_endExclusive_2498_);
lean_dec(v_startInclusive_2497_);
lean_dec_ref(v_str_2496_);
v___x_2501_ = lean_string_append(v___x_2499_, v___x_2500_);
lean_dec_ref(v___x_2500_);
v___x_2502_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2503_ = lean_string_append(v___x_2501_, v___x_2502_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2503_);
v___x_2505_ = v___x_2354_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_a_2352_);
v___x_2505_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
return v___x_2505_;
}
}
}
}
}
else
{
lean_object* v_a_2508_; lean_object* v_a_2509_; lean_object* v___x_2511_; uint8_t v_isShared_2512_; uint8_t v_isSharedCheck_2516_; 
lean_del_object(v___x_2348_);
lean_dec(v_a_2345_);
lean_dec_ref(v_ands_2340_);
v_a_2508_ = lean_ctor_get(v___x_2350_, 0);
v_a_2509_ = lean_ctor_get(v___x_2350_, 1);
v_isSharedCheck_2516_ = !lean_is_exclusive(v___x_2350_);
if (v_isSharedCheck_2516_ == 0)
{
v___x_2511_ = v___x_2350_;
v_isShared_2512_ = v_isSharedCheck_2516_;
goto v_resetjp_2510_;
}
else
{
lean_inc(v_a_2509_);
lean_inc(v_a_2508_);
lean_dec(v___x_2350_);
v___x_2511_ = lean_box(0);
v_isShared_2512_ = v_isSharedCheck_2516_;
goto v_resetjp_2510_;
}
v_resetjp_2510_:
{
lean_object* v___x_2514_; 
if (v_isShared_2512_ == 0)
{
v___x_2514_ = v___x_2511_;
goto v_reusejp_2513_;
}
else
{
lean_object* v_reuseFailAlloc_2515_; 
v_reuseFailAlloc_2515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2515_, 0, v_a_2508_);
lean_ctor_set(v_reuseFailAlloc_2515_, 1, v_a_2509_);
v___x_2514_ = v_reuseFailAlloc_2515_;
goto v_reusejp_2513_;
}
v_reusejp_2513_:
{
return v___x_2514_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret(lean_object* v_s_2520_, lean_object* v_ands_2521_, lean_object* v_a_2522_){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v_a_2526_; lean_object* v_a_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2749_; 
v___x_2523_ = lean_unsigned_to_nat(0u);
v___x_2524_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_2522_);
lean_inc_ref(v_s_2520_);
v___x_2525_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_2520_, v___x_2524_, v_a_2522_, v_a_2522_);
v_a_2526_ = lean_ctor_get(v___x_2525_, 0);
v_a_2527_ = lean_ctor_get(v___x_2525_, 1);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2525_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2529_ = v___x_2525_;
v_isShared_2530_ = v_isSharedCheck_2749_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_a_2527_);
lean_inc(v_a_2526_);
lean_dec(v___x_2525_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2749_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v___x_2531_; 
v___x_2531_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_2520_, v_a_2527_);
lean_dec_ref(v_s_2520_);
if (lean_ptr_tag(v___x_2531_) == 0)
{
lean_object* v_a_2532_; lean_object* v_a_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2739_; 
v_a_2532_ = lean_ctor_get(v___x_2531_, 0);
v_a_2533_ = lean_ctor_get(v___x_2531_, 1);
v_isSharedCheck_2739_ = !lean_is_exclusive(v___x_2531_);
if (v_isSharedCheck_2739_ == 0)
{
v___x_2535_ = v___x_2531_;
v_isShared_2536_ = v_isSharedCheck_2739_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_a_2533_);
lean_inc(v_a_2532_);
lean_dec(v___x_2531_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2739_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; uint8_t v___x_2539_; 
v___x_2537_ = lean_array_get_size(v_a_2526_);
v___x_2538_ = lean_unsigned_to_nat(1u);
v___x_2539_ = lean_nat_dec_eq(v___x_2537_, v___x_2538_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; uint8_t v___x_2541_; 
v___x_2540_ = lean_unsigned_to_nat(2u);
v___x_2541_ = lean_nat_dec_eq(v___x_2537_, v___x_2540_);
if (v___x_2541_ == 0)
{
lean_object* v___x_2542_; uint8_t v___x_2543_; 
v___x_2542_ = lean_unsigned_to_nat(3u);
v___x_2543_ = lean_nat_dec_eq(v___x_2537_, v___x_2542_);
if (v___x_2543_ == 0)
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2550_; 
lean_dec(v_a_2532_);
lean_del_object(v___x_2529_);
lean_dec(v_a_2526_);
lean_dec_ref(v_ands_2521_);
v___x_2544_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__0));
v___x_2545_ = l_Nat_reprFast(v___x_2537_);
v___x_2546_ = lean_string_append(v___x_2544_, v___x_2545_);
lean_dec_ref(v___x_2545_);
v___x_2547_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1));
v___x_2548_ = lean_string_append(v___x_2546_, v___x_2547_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2548_);
v___x_2550_ = v___x_2535_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2551_, 1, v_a_2533_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
else
{
lean_object* v___x_2552_; lean_object* v___x_2553_; 
v___x_2552_ = lean_array_fget_borrowed(v_a_2526_, v___x_2523_);
lean_inc(v___x_2552_);
v___x_2553_ = lean_string_slice_to_nat(v___x_2552_);
if (lean_obj_tag(v___x_2553_) == 1)
{
lean_object* v_val_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v_val_2554_ = lean_ctor_get(v___x_2553_, 0);
lean_inc(v_val_2554_);
lean_dec_ref_known(v___x_2553_, 1);
v___x_2555_ = lean_array_fget_borrowed(v_a_2526_, v___x_2538_);
lean_inc(v___x_2555_);
v___x_2556_ = lean_string_slice_to_nat(v___x_2555_);
if (lean_obj_tag(v___x_2556_) == 1)
{
lean_object* v_val_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; 
v_val_2557_ = lean_ctor_get(v___x_2556_, 0);
lean_inc(v_val_2557_);
lean_dec_ref_known(v___x_2556_, 1);
v___x_2558_ = lean_array_fget(v_a_2526_, v___x_2540_);
lean_dec(v_a_2526_);
lean_inc(v___x_2558_);
v___x_2559_ = lean_string_slice_to_nat(v___x_2558_);
if (lean_obj_tag(v___x_2559_) == 1)
{
lean_object* v_val_2560_; uint8_t v___x_2561_; 
lean_dec(v___x_2558_);
v_val_2560_ = lean_ctor_get(v___x_2559_, 0);
lean_inc(v_val_2560_);
lean_dec_ref_known(v___x_2559_, 1);
v___x_2561_ = lean_nat_dec_eq(v_val_2554_, v___x_2523_);
if (v___x_2561_ == 0)
{
lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v_minVer_2565_; lean_object* v___x_2566_; lean_object* v_maxVer_2567_; uint8_t v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2575_; 
lean_del_object(v___x_2529_);
lean_inc(v_val_2554_);
v___x_2562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2562_, 0, v_val_2554_);
lean_ctor_set(v___x_2562_, 1, v_val_2557_);
lean_ctor_set(v___x_2562_, 2, v_val_2560_);
v___x_2563_ = lean_nat_add(v_val_2554_, v___x_2538_);
lean_dec(v_val_2554_);
v___x_2564_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2563_);
lean_ctor_set(v___x_2564_, 1, v___x_2523_);
lean_ctor_set(v___x_2564_, 2, v___x_2523_);
v_minVer_2565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2565_, 0, v___x_2562_);
lean_ctor_set(v_minVer_2565_, 1, v_a_2532_);
v___x_2566_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2567_, 0, v___x_2564_);
lean_ctor_set(v_maxVer_2567_, 1, v___x_2566_);
v___x_2568_ = 3;
v___x_2569_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2569_, 0, v_minVer_2565_);
lean_ctor_set_uint8(v___x_2569_, sizeof(void*)*1, v___x_2568_);
lean_ctor_set_uint8(v___x_2569_, sizeof(void*)*1 + 1, v___x_2561_);
v___x_2570_ = lean_array_push(v_ands_2521_, v___x_2569_);
v___x_2571_ = 0;
v___x_2572_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2572_, 0, v_maxVer_2567_);
lean_ctor_set_uint8(v___x_2572_, sizeof(void*)*1, v___x_2571_);
lean_ctor_set_uint8(v___x_2572_, sizeof(void*)*1 + 1, v___x_2543_);
v___x_2573_ = lean_array_push(v___x_2570_, v___x_2572_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 0, v___x_2573_);
v___x_2575_ = v___x_2535_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v_a_2533_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
else
{
uint8_t v___x_2577_; uint8_t v___y_2579_; 
v___x_2577_ = lean_nat_dec_eq(v_val_2557_, v___x_2523_);
if (v___x_2577_ == 0)
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v_minVer_2598_; lean_object* v___x_2599_; lean_object* v_maxVer_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; uint8_t v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2608_; 
lean_del_object(v___x_2535_);
lean_inc(v_val_2557_);
lean_inc(v_val_2554_);
v___x_2595_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2595_, 0, v_val_2554_);
lean_ctor_set(v___x_2595_, 1, v_val_2557_);
lean_ctor_set(v___x_2595_, 2, v_val_2560_);
v___x_2596_ = lean_nat_add(v_val_2557_, v___x_2538_);
lean_dec(v_val_2557_);
v___x_2597_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2597_, 0, v_val_2554_);
lean_ctor_set(v___x_2597_, 1, v___x_2596_);
lean_ctor_set(v___x_2597_, 2, v___x_2523_);
v_minVer_2598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2598_, 0, v___x_2595_);
lean_ctor_set(v_minVer_2598_, 1, v_a_2532_);
v___x_2599_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2600_, 0, v___x_2597_);
lean_ctor_set(v_maxVer_2600_, 1, v___x_2599_);
v___x_2601_ = 3;
v___x_2602_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2602_, 0, v_minVer_2598_);
lean_ctor_set_uint8(v___x_2602_, sizeof(void*)*1, v___x_2601_);
lean_ctor_set_uint8(v___x_2602_, sizeof(void*)*1 + 1, v___x_2577_);
v___x_2603_ = lean_array_push(v_ands_2521_, v___x_2602_);
v___x_2604_ = 0;
v___x_2605_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2605_, 0, v_maxVer_2600_);
lean_ctor_set_uint8(v___x_2605_, sizeof(void*)*1, v___x_2604_);
lean_ctor_set_uint8(v___x_2605_, sizeof(void*)*1 + 1, v___x_2561_);
v___x_2606_ = lean_array_push(v___x_2603_, v___x_2605_);
if (v_isShared_2530_ == 0)
{
lean_ctor_set(v___x_2529_, 1, v_a_2533_);
lean_ctor_set(v___x_2529_, 0, v___x_2606_);
v___x_2608_ = v___x_2529_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2606_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_a_2533_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
else
{
uint8_t v___x_2610_; 
v___x_2610_ = lean_nat_dec_eq(v_val_2560_, v___x_2523_);
if (v___x_2610_ == 0)
{
lean_del_object(v___x_2529_);
v___y_2579_ = v___x_2541_;
goto v___jp_2578_;
}
else
{
lean_object* v___x_2611_; uint8_t v___x_2612_; 
v___x_2611_ = lean_string_utf8_byte_size(v_a_2532_);
v___x_2612_ = lean_nat_dec_eq(v___x_2611_, v___x_2523_);
if (v___x_2612_ == 0)
{
lean_del_object(v___x_2529_);
v___y_2579_ = v___x_2612_;
goto v___jp_2578_;
}
else
{
lean_object* v___x_2613_; lean_object* v___x_2615_; 
lean_dec(v_val_2560_);
lean_dec(v_val_2557_);
lean_dec(v_val_2554_);
lean_del_object(v___x_2535_);
lean_dec(v_a_2532_);
lean_dec_ref(v_ands_2521_);
v___x_2613_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__1));
if (v_isShared_2530_ == 0)
{
lean_ctor_set_tag(v___x_2529_, 1);
lean_ctor_set(v___x_2529_, 1, v_a_2533_);
lean_ctor_set(v___x_2529_, 0, v___x_2613_);
v___x_2615_ = v___x_2529_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2613_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_a_2533_);
v___x_2615_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
return v___x_2615_;
}
}
}
}
v___jp_2578_:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v_minVer_2583_; lean_object* v___x_2584_; lean_object* v_maxVer_2585_; uint8_t v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2593_; 
lean_inc(v_val_2560_);
lean_inc(v_val_2557_);
lean_inc(v_val_2554_);
v___x_2580_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2580_, 0, v_val_2554_);
lean_ctor_set(v___x_2580_, 1, v_val_2557_);
lean_ctor_set(v___x_2580_, 2, v_val_2560_);
v___x_2581_ = lean_nat_add(v_val_2560_, v___x_2538_);
lean_dec(v_val_2560_);
v___x_2582_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2582_, 0, v_val_2554_);
lean_ctor_set(v___x_2582_, 1, v_val_2557_);
lean_ctor_set(v___x_2582_, 2, v___x_2581_);
v_minVer_2583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2583_, 0, v___x_2580_);
lean_ctor_set(v_minVer_2583_, 1, v_a_2532_);
v___x_2584_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2585_, 0, v___x_2582_);
lean_ctor_set(v_maxVer_2585_, 1, v___x_2584_);
v___x_2586_ = 3;
v___x_2587_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2587_, 0, v_minVer_2583_);
lean_ctor_set_uint8(v___x_2587_, sizeof(void*)*1, v___x_2586_);
lean_ctor_set_uint8(v___x_2587_, sizeof(void*)*1 + 1, v___y_2579_);
v___x_2588_ = lean_array_push(v_ands_2521_, v___x_2587_);
v___x_2589_ = 0;
v___x_2590_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2590_, 0, v_maxVer_2585_);
lean_ctor_set_uint8(v___x_2590_, sizeof(void*)*1, v___x_2589_);
lean_ctor_set_uint8(v___x_2590_, sizeof(void*)*1 + 1, v___x_2577_);
v___x_2591_ = lean_array_push(v___x_2588_, v___x_2590_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 0, v___x_2591_);
v___x_2593_ = v___x_2535_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v___x_2591_);
lean_ctor_set(v_reuseFailAlloc_2594_, 1, v_a_2533_);
v___x_2593_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
return v___x_2593_;
}
}
}
}
else
{
lean_object* v_str_2617_; lean_object* v_startInclusive_2618_; lean_object* v_endExclusive_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2626_; 
lean_dec(v___x_2559_);
lean_dec(v_val_2557_);
lean_dec(v_val_2554_);
lean_dec(v_a_2532_);
lean_del_object(v___x_2529_);
lean_dec_ref(v_ands_2521_);
v_str_2617_ = lean_ctor_get(v___x_2558_, 0);
lean_inc_ref(v_str_2617_);
v_startInclusive_2618_ = lean_ctor_get(v___x_2558_, 1);
lean_inc(v_startInclusive_2618_);
v_endExclusive_2619_ = lean_ctor_get(v___x_2558_, 2);
lean_inc(v_endExclusive_2619_);
lean_dec(v___x_2558_);
v___x_2620_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3));
v___x_2621_ = lean_string_utf8_extract_fast(v_str_2617_, v_startInclusive_2618_, v_endExclusive_2619_);
lean_dec(v_endExclusive_2619_);
lean_dec(v_startInclusive_2618_);
lean_dec_ref(v_str_2617_);
v___x_2622_ = lean_string_append(v___x_2620_, v___x_2621_);
lean_dec_ref(v___x_2621_);
v___x_2623_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2624_ = lean_string_append(v___x_2622_, v___x_2623_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2624_);
v___x_2626_ = v___x_2535_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2627_; 
v_reuseFailAlloc_2627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2627_, 0, v___x_2624_);
lean_ctor_set(v_reuseFailAlloc_2627_, 1, v_a_2533_);
v___x_2626_ = v_reuseFailAlloc_2627_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
return v___x_2626_;
}
}
}
else
{
lean_object* v_str_2628_; lean_object* v_startInclusive_2629_; lean_object* v_endExclusive_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2637_; 
lean_inc(v___x_2555_);
lean_dec(v___x_2556_);
lean_dec(v_val_2554_);
lean_dec(v_a_2532_);
lean_del_object(v___x_2529_);
lean_dec(v_a_2526_);
lean_dec_ref(v_ands_2521_);
v_str_2628_ = lean_ctor_get(v___x_2555_, 0);
lean_inc_ref(v_str_2628_);
v_startInclusive_2629_ = lean_ctor_get(v___x_2555_, 1);
lean_inc(v_startInclusive_2629_);
v_endExclusive_2630_ = lean_ctor_get(v___x_2555_, 2);
lean_inc(v_endExclusive_2630_);
lean_dec(v___x_2555_);
v___x_2631_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2632_ = lean_string_utf8_extract_fast(v_str_2628_, v_startInclusive_2629_, v_endExclusive_2630_);
lean_dec(v_endExclusive_2630_);
lean_dec(v_startInclusive_2629_);
lean_dec_ref(v_str_2628_);
v___x_2633_ = lean_string_append(v___x_2631_, v___x_2632_);
lean_dec_ref(v___x_2632_);
v___x_2634_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2635_ = lean_string_append(v___x_2633_, v___x_2634_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2635_);
v___x_2637_ = v___x_2535_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v___x_2635_);
lean_ctor_set(v_reuseFailAlloc_2638_, 1, v_a_2533_);
v___x_2637_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
return v___x_2637_;
}
}
}
else
{
lean_object* v_str_2639_; lean_object* v_startInclusive_2640_; lean_object* v_endExclusive_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2648_; 
lean_inc(v___x_2552_);
lean_dec(v___x_2553_);
lean_dec(v_a_2532_);
lean_del_object(v___x_2529_);
lean_dec(v_a_2526_);
lean_dec_ref(v_ands_2521_);
v_str_2639_ = lean_ctor_get(v___x_2552_, 0);
lean_inc_ref(v_str_2639_);
v_startInclusive_2640_ = lean_ctor_get(v___x_2552_, 1);
lean_inc(v_startInclusive_2640_);
v_endExclusive_2641_ = lean_ctor_get(v___x_2552_, 2);
lean_inc(v_endExclusive_2641_);
lean_dec(v___x_2552_);
v___x_2642_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2643_ = lean_string_utf8_extract_fast(v_str_2639_, v_startInclusive_2640_, v_endExclusive_2641_);
lean_dec(v_endExclusive_2641_);
lean_dec(v_startInclusive_2640_);
lean_dec_ref(v_str_2639_);
v___x_2644_ = lean_string_append(v___x_2642_, v___x_2643_);
lean_dec_ref(v___x_2643_);
v___x_2645_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2646_ = lean_string_append(v___x_2644_, v___x_2645_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2646_);
v___x_2648_ = v___x_2535_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2649_; 
v_reuseFailAlloc_2649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2649_, 0, v___x_2646_);
lean_ctor_set(v_reuseFailAlloc_2649_, 1, v_a_2533_);
v___x_2648_ = v_reuseFailAlloc_2649_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
return v___x_2648_;
}
}
}
}
else
{
lean_object* v___x_2650_; lean_object* v___x_2651_; 
lean_del_object(v___x_2529_);
v___x_2650_ = lean_array_fget_borrowed(v_a_2526_, v___x_2523_);
lean_inc(v___x_2650_);
v___x_2651_ = lean_string_slice_to_nat(v___x_2650_);
if (lean_obj_tag(v___x_2651_) == 1)
{
lean_object* v_val_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; 
v_val_2652_ = lean_ctor_get(v___x_2651_, 0);
lean_inc(v_val_2652_);
lean_dec_ref_known(v___x_2651_, 1);
v___x_2653_ = lean_array_fget(v_a_2526_, v___x_2538_);
lean_dec(v_a_2526_);
lean_inc(v___x_2653_);
v___x_2654_ = lean_string_slice_to_nat(v___x_2653_);
if (lean_obj_tag(v___x_2654_) == 1)
{
lean_object* v_val_2655_; uint8_t v___x_2656_; 
lean_dec(v___x_2653_);
v_val_2655_ = lean_ctor_get(v___x_2654_, 0);
lean_inc(v_val_2655_);
lean_dec_ref_known(v___x_2654_, 1);
v___x_2656_ = lean_nat_dec_eq(v_val_2652_, v___x_2523_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v_minVer_2660_; lean_object* v___x_2661_; lean_object* v_maxVer_2662_; uint8_t v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; uint8_t v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2670_; 
lean_inc(v_val_2652_);
v___x_2657_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2657_, 0, v_val_2652_);
lean_ctor_set(v___x_2657_, 1, v_val_2655_);
lean_ctor_set(v___x_2657_, 2, v___x_2523_);
v___x_2658_ = lean_nat_add(v_val_2652_, v___x_2538_);
lean_dec(v_val_2652_);
v___x_2659_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2658_);
lean_ctor_set(v___x_2659_, 1, v___x_2523_);
lean_ctor_set(v___x_2659_, 2, v___x_2523_);
v_minVer_2660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2660_, 0, v___x_2657_);
lean_ctor_set(v_minVer_2660_, 1, v_a_2532_);
v___x_2661_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2662_, 0, v___x_2659_);
lean_ctor_set(v_maxVer_2662_, 1, v___x_2661_);
v___x_2663_ = 3;
v___x_2664_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2664_, 0, v_minVer_2660_);
lean_ctor_set_uint8(v___x_2664_, sizeof(void*)*1, v___x_2663_);
lean_ctor_set_uint8(v___x_2664_, sizeof(void*)*1 + 1, v___x_2656_);
v___x_2665_ = lean_array_push(v_ands_2521_, v___x_2664_);
v___x_2666_ = 0;
v___x_2667_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2667_, 0, v_maxVer_2662_);
lean_ctor_set_uint8(v___x_2667_, sizeof(void*)*1, v___x_2666_);
lean_ctor_set_uint8(v___x_2667_, sizeof(void*)*1 + 1, v___x_2541_);
v___x_2668_ = lean_array_push(v___x_2665_, v___x_2667_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 0, v___x_2668_);
v___x_2670_ = v___x_2535_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2668_);
lean_ctor_set(v_reuseFailAlloc_2671_, 1, v_a_2533_);
v___x_2670_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
return v___x_2670_;
}
}
else
{
lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v_minVer_2675_; lean_object* v___x_2676_; lean_object* v_maxVer_2677_; uint8_t v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; uint8_t v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2685_; 
lean_inc(v_val_2655_);
lean_inc(v_val_2652_);
v___x_2672_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2672_, 0, v_val_2652_);
lean_ctor_set(v___x_2672_, 1, v_val_2655_);
lean_ctor_set(v___x_2672_, 2, v___x_2523_);
v___x_2673_ = lean_nat_add(v_val_2655_, v___x_2538_);
lean_dec(v_val_2655_);
v___x_2674_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2674_, 0, v_val_2652_);
lean_ctor_set(v___x_2674_, 1, v___x_2673_);
lean_ctor_set(v___x_2674_, 2, v___x_2523_);
v_minVer_2675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2675_, 0, v___x_2672_);
lean_ctor_set(v_minVer_2675_, 1, v_a_2532_);
v___x_2676_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2677_, 0, v___x_2674_);
lean_ctor_set(v_maxVer_2677_, 1, v___x_2676_);
v___x_2678_ = 3;
v___x_2679_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2679_, 0, v_minVer_2675_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*1, v___x_2678_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*1 + 1, v___x_2539_);
v___x_2680_ = lean_array_push(v_ands_2521_, v___x_2679_);
v___x_2681_ = 0;
v___x_2682_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2682_, 0, v_maxVer_2677_);
lean_ctor_set_uint8(v___x_2682_, sizeof(void*)*1, v___x_2681_);
lean_ctor_set_uint8(v___x_2682_, sizeof(void*)*1 + 1, v___x_2656_);
v___x_2683_ = lean_array_push(v___x_2680_, v___x_2682_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 0, v___x_2683_);
v___x_2685_ = v___x_2535_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v___x_2683_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v_a_2533_);
v___x_2685_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
return v___x_2685_;
}
}
}
else
{
lean_object* v_str_2687_; lean_object* v_startInclusive_2688_; lean_object* v_endExclusive_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2696_; 
lean_dec(v___x_2654_);
lean_dec(v_val_2652_);
lean_dec(v_a_2532_);
lean_dec_ref(v_ands_2521_);
v_str_2687_ = lean_ctor_get(v___x_2653_, 0);
lean_inc_ref(v_str_2687_);
v_startInclusive_2688_ = lean_ctor_get(v___x_2653_, 1);
lean_inc(v_startInclusive_2688_);
v_endExclusive_2689_ = lean_ctor_get(v___x_2653_, 2);
lean_inc(v_endExclusive_2689_);
lean_dec(v___x_2653_);
v___x_2690_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2691_ = lean_string_utf8_extract_fast(v_str_2687_, v_startInclusive_2688_, v_endExclusive_2689_);
lean_dec(v_endExclusive_2689_);
lean_dec(v_startInclusive_2688_);
lean_dec_ref(v_str_2687_);
v___x_2692_ = lean_string_append(v___x_2690_, v___x_2691_);
lean_dec_ref(v___x_2691_);
v___x_2693_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2694_ = lean_string_append(v___x_2692_, v___x_2693_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2694_);
v___x_2696_ = v___x_2535_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2697_, 1, v_a_2533_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
return v___x_2696_;
}
}
}
else
{
lean_object* v_str_2698_; lean_object* v_startInclusive_2699_; lean_object* v_endExclusive_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2707_; 
lean_inc(v___x_2650_);
lean_dec(v___x_2651_);
lean_dec(v_a_2532_);
lean_dec(v_a_2526_);
lean_dec_ref(v_ands_2521_);
v_str_2698_ = lean_ctor_get(v___x_2650_, 0);
lean_inc_ref(v_str_2698_);
v_startInclusive_2699_ = lean_ctor_get(v___x_2650_, 1);
lean_inc(v_startInclusive_2699_);
v_endExclusive_2700_ = lean_ctor_get(v___x_2650_, 2);
lean_inc(v_endExclusive_2700_);
lean_dec(v___x_2650_);
v___x_2701_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2702_ = lean_string_utf8_extract_fast(v_str_2698_, v_startInclusive_2699_, v_endExclusive_2700_);
lean_dec(v_endExclusive_2700_);
lean_dec(v_startInclusive_2699_);
lean_dec_ref(v_str_2698_);
v___x_2703_ = lean_string_append(v___x_2701_, v___x_2702_);
lean_dec_ref(v___x_2702_);
v___x_2704_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2705_ = lean_string_append(v___x_2703_, v___x_2704_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2705_);
v___x_2707_ = v___x_2535_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v___x_2705_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v_a_2533_);
v___x_2707_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
return v___x_2707_;
}
}
}
}
else
{
lean_object* v___x_2709_; lean_object* v___x_2710_; 
lean_del_object(v___x_2529_);
v___x_2709_ = lean_array_fget(v_a_2526_, v___x_2523_);
lean_dec(v_a_2526_);
lean_inc(v___x_2709_);
v___x_2710_ = lean_string_slice_to_nat(v___x_2709_);
if (lean_obj_tag(v___x_2710_) == 1)
{
lean_object* v_val_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v_minVer_2715_; lean_object* v___x_2716_; lean_object* v_maxVer_2717_; uint8_t v___x_2718_; uint8_t v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; uint8_t v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2726_; 
lean_dec(v___x_2709_);
v_val_2711_ = lean_ctor_get(v___x_2710_, 0);
lean_inc_n(v_val_2711_, 2);
lean_dec_ref_known(v___x_2710_, 1);
v___x_2712_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2712_, 0, v_val_2711_);
lean_ctor_set(v___x_2712_, 1, v___x_2523_);
lean_ctor_set(v___x_2712_, 2, v___x_2523_);
v___x_2713_ = lean_nat_add(v_val_2711_, v___x_2538_);
lean_dec(v_val_2711_);
v___x_2714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2714_, 0, v___x_2713_);
lean_ctor_set(v___x_2714_, 1, v___x_2523_);
lean_ctor_set(v___x_2714_, 2, v___x_2523_);
v_minVer_2715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2715_, 0, v___x_2712_);
lean_ctor_set(v_minVer_2715_, 1, v_a_2532_);
v___x_2716_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2717_, 0, v___x_2714_);
lean_ctor_set(v_maxVer_2717_, 1, v___x_2716_);
v___x_2718_ = 3;
v___x_2719_ = 0;
v___x_2720_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2720_, 0, v_minVer_2715_);
lean_ctor_set_uint8(v___x_2720_, sizeof(void*)*1, v___x_2718_);
lean_ctor_set_uint8(v___x_2720_, sizeof(void*)*1 + 1, v___x_2719_);
v___x_2721_ = lean_array_push(v_ands_2521_, v___x_2720_);
v___x_2722_ = 0;
v___x_2723_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2723_, 0, v_maxVer_2717_);
lean_ctor_set_uint8(v___x_2723_, sizeof(void*)*1, v___x_2722_);
lean_ctor_set_uint8(v___x_2723_, sizeof(void*)*1 + 1, v___x_2539_);
v___x_2724_ = lean_array_push(v___x_2721_, v___x_2723_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 0, v___x_2724_);
v___x_2726_ = v___x_2535_;
goto v_reusejp_2725_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v___x_2724_);
lean_ctor_set(v_reuseFailAlloc_2727_, 1, v_a_2533_);
v___x_2726_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2725_;
}
v_reusejp_2725_:
{
return v___x_2726_;
}
}
else
{
lean_object* v_str_2728_; lean_object* v_startInclusive_2729_; lean_object* v_endExclusive_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2737_; 
lean_dec(v___x_2710_);
lean_dec(v_a_2532_);
lean_dec_ref(v_ands_2521_);
v_str_2728_ = lean_ctor_get(v___x_2709_, 0);
lean_inc_ref(v_str_2728_);
v_startInclusive_2729_ = lean_ctor_get(v___x_2709_, 1);
lean_inc(v_startInclusive_2729_);
v_endExclusive_2730_ = lean_ctor_get(v___x_2709_, 2);
lean_inc(v_endExclusive_2730_);
lean_dec(v___x_2709_);
v___x_2731_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2732_ = lean_string_utf8_extract_fast(v_str_2728_, v_startInclusive_2729_, v_endExclusive_2730_);
lean_dec(v_endExclusive_2730_);
lean_dec(v_startInclusive_2729_);
lean_dec_ref(v_str_2728_);
v___x_2733_ = lean_string_append(v___x_2731_, v___x_2732_);
lean_dec_ref(v___x_2732_);
v___x_2734_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2735_ = lean_string_append(v___x_2733_, v___x_2734_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2735_);
v___x_2737_ = v___x_2535_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_a_2533_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
}
else
{
lean_object* v_a_2740_; lean_object* v_a_2741_; lean_object* v___x_2743_; uint8_t v_isShared_2744_; uint8_t v_isSharedCheck_2748_; 
lean_del_object(v___x_2529_);
lean_dec(v_a_2526_);
lean_dec_ref(v_ands_2521_);
v_a_2740_ = lean_ctor_get(v___x_2531_, 0);
v_a_2741_ = lean_ctor_get(v___x_2531_, 1);
v_isSharedCheck_2748_ = !lean_is_exclusive(v___x_2531_);
if (v_isSharedCheck_2748_ == 0)
{
v___x_2743_ = v___x_2531_;
v_isShared_2744_ = v_isSharedCheck_2748_;
goto v_resetjp_2742_;
}
else
{
lean_inc(v_a_2741_);
lean_inc(v_a_2740_);
lean_dec(v___x_2531_);
v___x_2743_ = lean_box(0);
v_isShared_2744_ = v_isSharedCheck_2748_;
goto v_resetjp_2742_;
}
v_resetjp_2742_:
{
lean_object* v___x_2746_; 
if (v_isShared_2744_ == 0)
{
v___x_2746_ = v___x_2743_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v_a_2740_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_a_2741_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild(lean_object* v_s_2755_, lean_object* v_ands_2756_, lean_object* v_a_2757_){
_start:
{
lean_object* v___y_2759_; lean_object* v___y_2763_; lean_object* v___y_2768_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v_a_2774_; lean_object* v_a_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2919_; 
v___x_2771_ = lean_unsigned_to_nat(0u);
v___x_2772_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_2757_);
lean_inc_ref(v_s_2755_);
v___x_2773_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_2755_, v___x_2772_, v_a_2757_, v_a_2757_);
v_a_2774_ = lean_ctor_get(v___x_2773_, 0);
v_a_2775_ = lean_ctor_get(v___x_2773_, 1);
v_isSharedCheck_2919_ = !lean_is_exclusive(v___x_2773_);
if (v_isSharedCheck_2919_ == 0)
{
v___x_2777_ = v___x_2773_;
v_isShared_2778_ = v_isSharedCheck_2919_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_a_2775_);
lean_inc(v_a_2774_);
lean_dec(v___x_2773_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2919_;
goto v_resetjp_2776_;
}
v___jp_2758_:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2760_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0));
v___x_2761_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2761_, 0, v___x_2760_);
lean_ctor_set(v___x_2761_, 1, v___y_2759_);
return v___x_2761_;
}
v___jp_2762_:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; 
v___x_2764_ = ((lean_object*)(l_Lake_VerComparator_wild));
v___x_2765_ = lean_array_push(v_ands_2756_, v___x_2764_);
v___x_2766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
lean_ctor_set(v___x_2766_, 1, v___y_2763_);
return v___x_2766_;
}
v___jp_2767_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2769_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__1));
v___x_2770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
lean_ctor_set(v___x_2770_, 1, v___y_2768_);
return v___x_2770_;
}
v_resetjp_2776_:
{
lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___x_2892_; lean_object* v___y_2894_; lean_object* v___x_2914_; uint8_t v___x_2915_; 
v___x_2892_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__1));
v___x_2914_ = lean_array_get_size(v_a_2774_);
v___x_2915_ = lean_nat_dec_lt(v___x_2771_, v___x_2914_);
if (v___x_2915_ == 0)
{
lean_object* v___x_2916_; 
v___x_2916_ = lean_box(0);
v___y_2894_ = v___x_2916_;
goto v___jp_2893_;
}
else
{
lean_object* v___x_2917_; lean_object* v___x_2918_; 
v___x_2917_ = lean_array_fget_borrowed(v_a_2774_, v___x_2771_);
lean_inc(v___x_2917_);
v___x_2918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2918_, 0, v___x_2917_);
v___y_2894_ = v___x_2918_;
goto v___jp_2893_;
}
v___jp_2779_:
{
lean_object* v___x_2785_; lean_object* v___x_2786_; uint8_t v___x_2787_; 
v___x_2785_ = lean_unsigned_to_nat(3u);
v___x_2786_ = lean_array_get_size(v_a_2774_);
lean_dec(v_a_2774_);
v___x_2787_ = lean_nat_dec_lt(v___x_2785_, v___x_2786_);
if (v___x_2787_ == 0)
{
switch(lean_obj_tag(v___y_2784_))
{
case 2:
{
switch(lean_obj_tag(v___y_2782_))
{
case 2:
{
if (lean_obj_tag(v___y_2783_) == 1)
{
lean_object* v_n_2788_; lean_object* v_n_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v_minVer_2794_; lean_object* v_maxVer_2795_; uint8_t v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; uint8_t v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2804_; 
v_n_2788_ = lean_ctor_get(v___y_2784_, 0);
lean_inc_n(v_n_2788_, 2);
lean_dec_ref_known(v___y_2784_, 1);
v_n_2789_ = lean_ctor_get(v___y_2782_, 0);
lean_inc_n(v_n_2789_, 2);
lean_dec_ref_known(v___y_2782_, 1);
v___x_2790_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2790_, 0, v_n_2788_);
lean_ctor_set(v___x_2790_, 1, v_n_2789_);
lean_ctor_set(v___x_2790_, 2, v___x_2771_);
v___x_2791_ = lean_nat_add(v_n_2789_, v___y_2781_);
lean_dec(v_n_2789_);
v___x_2792_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2792_, 0, v_n_2788_);
lean_ctor_set(v___x_2792_, 1, v___x_2791_);
lean_ctor_set(v___x_2792_, 2, v___x_2771_);
v___x_2793_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_minVer_2794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2794_, 0, v___x_2790_);
lean_ctor_set(v_minVer_2794_, 1, v___x_2793_);
v_maxVer_2795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2795_, 0, v___x_2792_);
lean_ctor_set(v_maxVer_2795_, 1, v___x_2793_);
v___x_2796_ = 3;
v___x_2797_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2797_, 0, v_minVer_2794_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*1, v___x_2796_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*1 + 1, v___x_2787_);
v___x_2798_ = lean_array_push(v_ands_2756_, v___x_2797_);
v___x_2799_ = 0;
v___x_2800_ = 1;
v___x_2801_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2801_, 0, v_maxVer_2795_);
lean_ctor_set_uint8(v___x_2801_, sizeof(void*)*1, v___x_2799_);
lean_ctor_set_uint8(v___x_2801_, sizeof(void*)*1 + 1, v___x_2800_);
v___x_2802_ = lean_array_push(v___x_2798_, v___x_2801_);
if (v_isShared_2778_ == 0)
{
lean_ctor_set(v___x_2777_, 1, v___y_2780_);
lean_ctor_set(v___x_2777_, 0, v___x_2802_);
v___x_2804_ = v___x_2777_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2805_, 1, v___y_2780_);
v___x_2804_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
return v___x_2804_;
}
}
else
{
lean_dec_ref_known(v___y_2782_, 1);
lean_dec_ref_known(v___y_2784_, 1);
lean_dec(v___y_2783_);
lean_del_object(v___x_2777_);
lean_dec_ref(v_ands_2756_);
v___y_2759_ = v___y_2780_;
goto v___jp_2758_;
}
}
case 1:
{
if (lean_obj_tag(v___y_2783_) == 2)
{
lean_dec_ref_known(v___y_2783_, 1);
lean_dec_ref_known(v___y_2784_, 1);
lean_del_object(v___x_2777_);
lean_dec_ref(v_ands_2756_);
v___y_2768_ = v___y_2780_;
goto v___jp_2767_;
}
else
{
lean_object* v_n_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v_minVer_2811_; lean_object* v_maxVer_2812_; uint8_t v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; uint8_t v___x_2816_; uint8_t v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2821_; 
lean_dec(v___y_2783_);
v_n_2806_ = lean_ctor_get(v___y_2784_, 0);
lean_inc_n(v_n_2806_, 2);
lean_dec_ref_known(v___y_2784_, 1);
v___x_2807_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2807_, 0, v_n_2806_);
lean_ctor_set(v___x_2807_, 1, v___x_2771_);
lean_ctor_set(v___x_2807_, 2, v___x_2771_);
v___x_2808_ = lean_nat_add(v_n_2806_, v___y_2781_);
lean_dec(v_n_2806_);
v___x_2809_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v___x_2771_);
lean_ctor_set(v___x_2809_, 2, v___x_2771_);
v___x_2810_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_minVer_2811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2811_, 0, v___x_2807_);
lean_ctor_set(v_minVer_2811_, 1, v___x_2810_);
v_maxVer_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2812_, 0, v___x_2809_);
lean_ctor_set(v_maxVer_2812_, 1, v___x_2810_);
v___x_2813_ = 3;
v___x_2814_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2814_, 0, v_minVer_2811_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*1, v___x_2813_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*1 + 1, v___x_2787_);
v___x_2815_ = lean_array_push(v_ands_2756_, v___x_2814_);
v___x_2816_ = 0;
v___x_2817_ = 1;
v___x_2818_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2818_, 0, v_maxVer_2812_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*1, v___x_2816_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*1 + 1, v___x_2817_);
v___x_2819_ = lean_array_push(v___x_2815_, v___x_2818_);
if (v_isShared_2778_ == 0)
{
lean_ctor_set(v___x_2777_, 1, v___y_2780_);
lean_ctor_set(v___x_2777_, 0, v___x_2819_);
v___x_2821_ = v___x_2777_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v___y_2780_);
v___x_2821_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
return v___x_2821_;
}
}
}
default: 
{
lean_dec_ref_known(v___y_2784_, 1);
lean_dec(v___y_2783_);
lean_dec(v___y_2782_);
lean_del_object(v___x_2777_);
lean_dec_ref(v_ands_2756_);
v___y_2759_ = v___y_2780_;
goto v___jp_2758_;
}
}
}
case 1:
{
if (lean_obj_tag(v___y_2783_) == 2)
{
lean_dec_ref_known(v___y_2783_, 1);
lean_dec(v___y_2782_);
lean_del_object(v___x_2777_);
lean_dec_ref(v_ands_2756_);
v___y_2768_ = v___y_2780_;
goto v___jp_2767_;
}
else
{
lean_dec(v___y_2783_);
if (lean_obj_tag(v___y_2782_) == 2)
{
lean_object* v___x_2823_; lean_object* v___x_2825_; 
lean_dec_ref_known(v___y_2782_, 1);
lean_dec_ref(v_ands_2756_);
v___x_2823_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__2));
if (v_isShared_2778_ == 0)
{
lean_ctor_set_tag(v___x_2777_, 1);
lean_ctor_set(v___x_2777_, 1, v___y_2780_);
lean_ctor_set(v___x_2777_, 0, v___x_2823_);
v___x_2825_ = v___x_2777_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2826_; 
v_reuseFailAlloc_2826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2826_, 0, v___x_2823_);
lean_ctor_set(v_reuseFailAlloc_2826_, 1, v___y_2780_);
v___x_2825_ = v_reuseFailAlloc_2826_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
return v___x_2825_;
}
}
else
{
lean_dec(v___y_2782_);
lean_del_object(v___x_2777_);
v___y_2763_ = v___y_2780_;
goto v___jp_2762_;
}
}
}
default: 
{
lean_dec(v___y_2784_);
lean_del_object(v___x_2777_);
if (lean_obj_tag(v___y_2782_) == 1)
{
if (lean_obj_tag(v___y_2783_) == 2)
{
lean_dec_ref_known(v___y_2783_, 1);
lean_dec_ref(v_ands_2756_);
v___y_2768_ = v___y_2780_;
goto v___jp_2767_;
}
else
{
lean_dec(v___y_2783_);
v___y_2763_ = v___y_2780_;
goto v___jp_2762_;
}
}
else
{
lean_dec(v___y_2783_);
lean_dec(v___y_2782_);
v___y_2763_ = v___y_2780_;
goto v___jp_2762_;
}
}
}
}
else
{
lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2833_; 
lean_dec(v___y_2784_);
lean_dec(v___y_2783_);
lean_dec(v___y_2782_);
lean_dec_ref(v_ands_2756_);
v___x_2827_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__3));
v___x_2828_ = l_Nat_reprFast(v___x_2786_);
v___x_2829_ = lean_string_append(v___x_2827_, v___x_2828_);
lean_dec_ref(v___x_2828_);
v___x_2830_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1));
v___x_2831_ = lean_string_append(v___x_2829_, v___x_2830_);
if (v_isShared_2778_ == 0)
{
lean_ctor_set_tag(v___x_2777_, 1);
lean_ctor_set(v___x_2777_, 1, v___y_2780_);
lean_ctor_set(v___x_2777_, 0, v___x_2831_);
v___x_2833_ = v___x_2777_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v___x_2831_);
lean_ctor_set(v_reuseFailAlloc_2834_, 1, v___y_2780_);
v___x_2833_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
return v___x_2833_;
}
}
}
v___jp_2835_:
{
lean_object* v___x_2842_; 
v___x_2842_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v___y_2839_, v___y_2841_, v___y_2840_);
if (lean_ptr_tag(v___x_2842_) == 0)
{
lean_object* v_a_2843_; lean_object* v_a_2844_; lean_object* v___x_2846_; uint8_t v_isShared_2847_; uint8_t v_isSharedCheck_2857_; 
v_a_2843_ = lean_ctor_get(v___x_2842_, 0);
v_a_2844_ = lean_ctor_get(v___x_2842_, 1);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2842_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2846_ = v___x_2842_;
v_isShared_2847_ = v_isSharedCheck_2857_;
goto v_resetjp_2845_;
}
else
{
lean_inc(v_a_2844_);
lean_inc(v_a_2843_);
lean_dec(v___x_2842_);
v___x_2846_ = lean_box(0);
v_isShared_2847_ = v_isSharedCheck_2857_;
goto v_resetjp_2845_;
}
v_resetjp_2845_:
{
lean_object* v___x_2848_; uint8_t v_decide_2849_; 
v___x_2848_ = lean_string_utf8_byte_size(v_s_2755_);
v_decide_2849_ = lean_nat_dec_eq(v_a_2844_, v___x_2848_);
if (v_decide_2849_ == 0)
{
uint32_t v___x_2850_; uint32_t v___x_2851_; uint8_t v___x_2852_; 
v___x_2850_ = lean_string_utf8_get_fast(v_s_2755_, v_a_2844_);
lean_dec_ref(v_s_2755_);
v___x_2851_ = 45;
v___x_2852_ = lean_uint32_dec_eq(v___x_2850_, v___x_2851_);
if (v___x_2852_ == 0)
{
lean_del_object(v___x_2846_);
v___y_2780_ = v_a_2844_;
v___y_2781_ = v___y_2837_;
v___y_2782_ = v___y_2836_;
v___y_2783_ = v_a_2843_;
v___y_2784_ = v___y_2838_;
goto v___jp_2779_;
}
else
{
lean_object* v___x_2853_; lean_object* v___x_2855_; 
lean_dec(v_a_2843_);
lean_dec(v___y_2838_);
lean_dec(v___y_2836_);
lean_del_object(v___x_2777_);
lean_dec(v_a_2774_);
lean_dec_ref(v_ands_2756_);
v___x_2853_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__4));
if (v_isShared_2847_ == 0)
{
lean_ctor_set_tag(v___x_2846_, 1);
lean_ctor_set(v___x_2846_, 0, v___x_2853_);
v___x_2855_ = v___x_2846_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_a_2844_);
v___x_2855_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
return v___x_2855_;
}
}
}
else
{
lean_del_object(v___x_2846_);
lean_dec_ref(v_s_2755_);
v___y_2780_ = v_a_2844_;
v___y_2781_ = v___y_2837_;
v___y_2782_ = v___y_2836_;
v___y_2783_ = v_a_2843_;
v___y_2784_ = v___y_2838_;
goto v___jp_2779_;
}
}
}
else
{
lean_object* v_a_2858_; lean_object* v_a_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2866_; 
lean_dec(v___y_2838_);
lean_dec(v___y_2836_);
lean_del_object(v___x_2777_);
lean_dec(v_a_2774_);
lean_dec_ref(v_ands_2756_);
lean_dec_ref(v_s_2755_);
v_a_2858_ = lean_ctor_get(v___x_2842_, 0);
v_a_2859_ = lean_ctor_get(v___x_2842_, 1);
v_isSharedCheck_2866_ = !lean_is_exclusive(v___x_2842_);
if (v_isSharedCheck_2866_ == 0)
{
v___x_2861_ = v___x_2842_;
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_a_2859_);
lean_inc(v_a_2858_);
lean_dec(v___x_2842_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2864_; 
if (v_isShared_2862_ == 0)
{
v___x_2864_ = v___x_2861_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v_a_2858_);
lean_ctor_set(v_reuseFailAlloc_2865_, 1, v_a_2859_);
v___x_2864_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
return v___x_2864_;
}
}
}
}
v___jp_2867_:
{
lean_object* v___x_2873_; 
v___x_2873_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v___y_2871_, v___y_2872_, v___y_2869_);
if (lean_ptr_tag(v___x_2873_) == 0)
{
lean_object* v_a_2874_; lean_object* v_a_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; 
v_a_2874_ = lean_ctor_get(v___x_2873_, 0);
lean_inc(v_a_2874_);
v_a_2875_ = lean_ctor_get(v___x_2873_, 1);
lean_inc(v_a_2875_);
lean_dec_ref_known(v___x_2873_, 2);
v___x_2876_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__12));
v___x_2877_ = lean_unsigned_to_nat(2u);
v___x_2878_ = lean_array_get_size(v_a_2774_);
v___x_2879_ = lean_nat_dec_lt(v___x_2877_, v___x_2878_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; 
v___x_2880_ = lean_box(0);
v___y_2836_ = v_a_2874_;
v___y_2837_ = v___y_2868_;
v___y_2838_ = v___y_2870_;
v___y_2839_ = v___x_2876_;
v___y_2840_ = v_a_2875_;
v___y_2841_ = v___x_2880_;
goto v___jp_2835_;
}
else
{
lean_object* v___x_2881_; lean_object* v___x_2882_; 
v___x_2881_ = lean_array_fget_borrowed(v_a_2774_, v___x_2877_);
lean_inc(v___x_2881_);
v___x_2882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2882_, 0, v___x_2881_);
v___y_2836_ = v_a_2874_;
v___y_2837_ = v___y_2868_;
v___y_2838_ = v___y_2870_;
v___y_2839_ = v___x_2876_;
v___y_2840_ = v_a_2875_;
v___y_2841_ = v___x_2882_;
goto v___jp_2835_;
}
}
else
{
lean_object* v_a_2883_; lean_object* v_a_2884_; lean_object* v___x_2886_; uint8_t v_isShared_2887_; uint8_t v_isSharedCheck_2891_; 
lean_dec(v___y_2870_);
lean_del_object(v___x_2777_);
lean_dec(v_a_2774_);
lean_dec_ref(v_ands_2756_);
lean_dec_ref(v_s_2755_);
v_a_2883_ = lean_ctor_get(v___x_2873_, 0);
v_a_2884_ = lean_ctor_get(v___x_2873_, 1);
v_isSharedCheck_2891_ = !lean_is_exclusive(v___x_2873_);
if (v_isSharedCheck_2891_ == 0)
{
v___x_2886_ = v___x_2873_;
v_isShared_2887_ = v_isSharedCheck_2891_;
goto v_resetjp_2885_;
}
else
{
lean_inc(v_a_2884_);
lean_inc(v_a_2883_);
lean_dec(v___x_2873_);
v___x_2886_ = lean_box(0);
v_isShared_2887_ = v_isSharedCheck_2891_;
goto v_resetjp_2885_;
}
v_resetjp_2885_:
{
lean_object* v___x_2889_; 
if (v_isShared_2887_ == 0)
{
v___x_2889_ = v___x_2886_;
goto v_reusejp_2888_;
}
else
{
lean_object* v_reuseFailAlloc_2890_; 
v_reuseFailAlloc_2890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2890_, 0, v_a_2883_);
lean_ctor_set(v_reuseFailAlloc_2890_, 1, v_a_2884_);
v___x_2889_ = v_reuseFailAlloc_2890_;
goto v_reusejp_2888_;
}
v_reusejp_2888_:
{
return v___x_2889_;
}
}
}
}
v___jp_2893_:
{
lean_object* v___x_2895_; 
v___x_2895_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v___x_2892_, v___y_2894_, v_a_2775_);
if (lean_ptr_tag(v___x_2895_) == 0)
{
lean_object* v_a_2896_; lean_object* v_a_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v___x_2901_; 
v_a_2896_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_a_2896_);
v_a_2897_ = lean_ctor_get(v___x_2895_, 1);
lean_inc(v_a_2897_);
lean_dec_ref_known(v___x_2895_, 2);
v___x_2898_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__10));
v___x_2899_ = lean_unsigned_to_nat(1u);
v___x_2900_ = lean_array_get_size(v_a_2774_);
v___x_2901_ = lean_nat_dec_lt(v___x_2899_, v___x_2900_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2902_; 
v___x_2902_ = lean_box(0);
v___y_2868_ = v___x_2899_;
v___y_2869_ = v_a_2897_;
v___y_2870_ = v_a_2896_;
v___y_2871_ = v___x_2898_;
v___y_2872_ = v___x_2902_;
goto v___jp_2867_;
}
else
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2903_ = lean_array_fget_borrowed(v_a_2774_, v___x_2899_);
lean_inc(v___x_2903_);
v___x_2904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
v___y_2868_ = v___x_2899_;
v___y_2869_ = v_a_2897_;
v___y_2870_ = v_a_2896_;
v___y_2871_ = v___x_2898_;
v___y_2872_ = v___x_2904_;
goto v___jp_2867_;
}
}
else
{
lean_object* v_a_2905_; lean_object* v_a_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2913_; 
lean_del_object(v___x_2777_);
lean_dec(v_a_2774_);
lean_dec_ref(v_ands_2756_);
lean_dec_ref(v_s_2755_);
v_a_2905_ = lean_ctor_get(v___x_2895_, 0);
v_a_2906_ = lean_ctor_get(v___x_2895_, 1);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2895_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2908_ = v___x_2895_;
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_a_2906_);
lean_inc(v_a_2905_);
lean_dec(v___x_2895_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___x_2911_; 
if (v_isShared_2909_ == 0)
{
v___x_2911_ = v___x_2908_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_a_2905_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v_a_2906_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(lean_object* v_s_2926_, uint8_t v_needsRange_2927_, lean_object* v_ors_2928_, lean_object* v_ands_2929_, lean_object* v_p_2930_){
_start:
{
lean_object* v___x_2937_; uint8_t v_decide_2938_; 
v___x_2937_ = lean_string_utf8_byte_size(v_s_2926_);
v_decide_2938_ = lean_nat_dec_eq(v_p_2930_, v___x_2937_);
if (v_decide_2938_ == 0)
{
uint32_t v_c_2953_; uint32_t v___x_3053_; uint8_t v___x_3054_; 
v_c_2953_ = lean_string_utf8_get_fast(v_s_2926_, v_p_2930_);
v___x_3053_ = 65;
v___x_3054_ = lean_uint32_dec_le(v___x_3053_, v_c_2953_);
if (v___x_3054_ == 0)
{
goto v___jp_3048_;
}
else
{
uint32_t v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = 90;
v___x_3056_ = lean_uint32_dec_le(v_c_2953_, v___x_3055_);
if (v___x_3056_ == 0)
{
goto v___jp_3048_;
}
else
{
goto v___jp_2939_;
}
}
v___jp_2954_:
{
uint32_t v___x_2955_; uint8_t v___x_2956_; 
v___x_2955_ = 42;
v___x_2956_ = lean_uint32_dec_eq(v_c_2953_, v___x_2955_);
if (v___x_2956_ == 0)
{
uint32_t v___x_2957_; uint8_t v___x_2958_; 
v___x_2957_ = 94;
v___x_2958_ = lean_uint32_dec_eq(v_c_2953_, v___x_2957_);
if (v___x_2958_ == 0)
{
uint32_t v___x_2959_; uint8_t v___x_2960_; 
v___x_2959_ = 126;
v___x_2960_ = lean_uint32_dec_eq(v_c_2953_, v___x_2959_);
if (v___x_2960_ == 0)
{
uint32_t v___x_2961_; uint8_t v___x_2962_; 
v___x_2961_ = 32;
v___x_2962_ = lean_uint32_dec_eq(v_c_2953_, v___x_2961_);
if (v___x_2962_ == 0)
{
uint32_t v___x_2963_; uint8_t v___x_2964_; 
v___x_2963_ = 9;
v___x_2964_ = lean_uint32_dec_eq(v_c_2953_, v___x_2963_);
if (v___x_2964_ == 0)
{
uint32_t v___x_2965_; uint8_t v___x_2966_; 
v___x_2965_ = 13;
v___x_2966_ = lean_uint32_dec_eq(v_c_2953_, v___x_2965_);
if (v___x_2966_ == 0)
{
uint32_t v___x_2967_; uint8_t v___x_2968_; 
v___x_2967_ = 10;
v___x_2968_ = lean_uint32_dec_eq(v_c_2953_, v___x_2967_);
if (v___x_2968_ == 0)
{
uint8_t v___x_2969_; uint32_t v___x_2970_; uint8_t v___x_2971_; 
v___x_2969_ = 1;
v___x_2970_ = 44;
v___x_2971_ = lean_uint32_dec_eq(v_c_2953_, v___x_2970_);
if (v___x_2971_ == 0)
{
uint32_t v___x_2972_; uint8_t v___x_2973_; 
v___x_2972_ = 124;
v___x_2973_ = lean_uint32_dec_eq(v_c_2953_, v___x_2972_);
if (v___x_2973_ == 0)
{
lean_object* v___x_2974_; 
lean_inc_ref(v_s_2926_);
v___x_2974_ = l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(v_s_2926_, v_p_2930_);
if (lean_ptr_tag(v___x_2974_) == 0)
{
lean_object* v_a_2975_; lean_object* v_a_2976_; lean_object* v___x_2977_; 
v_a_2975_ = lean_ctor_get(v___x_2974_, 0);
lean_inc(v_a_2975_);
v_a_2976_ = lean_ctor_get(v___x_2974_, 1);
lean_inc(v_a_2976_);
lean_dec_ref_known(v___x_2974_, 2);
v___x_2977_ = lean_array_push(v_ands_2929_, v_a_2975_);
v_needsRange_2927_ = v___x_2973_;
v_ands_2929_ = v___x_2977_;
v_p_2930_ = v_a_2976_;
goto _start;
}
else
{
lean_object* v_a_2979_; lean_object* v_a_2980_; lean_object* v___x_2982_; uint8_t v_isShared_2983_; uint8_t v_isSharedCheck_2987_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v_a_2979_ = lean_ctor_get(v___x_2974_, 0);
v_a_2980_ = lean_ctor_get(v___x_2974_, 1);
v_isSharedCheck_2987_ = !lean_is_exclusive(v___x_2974_);
if (v_isSharedCheck_2987_ == 0)
{
v___x_2982_ = v___x_2974_;
v_isShared_2983_ = v_isSharedCheck_2987_;
goto v_resetjp_2981_;
}
else
{
lean_inc(v_a_2980_);
lean_inc(v_a_2979_);
lean_dec(v___x_2974_);
v___x_2982_ = lean_box(0);
v_isShared_2983_ = v_isSharedCheck_2987_;
goto v_resetjp_2981_;
}
v_resetjp_2981_:
{
lean_object* v___x_2985_; 
if (v_isShared_2983_ == 0)
{
v___x_2985_ = v___x_2982_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v_a_2979_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_a_2980_);
v___x_2985_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
return v___x_2985_;
}
}
}
}
else
{
lean_object* v_p_2988_; uint8_t v_decide_2989_; 
v_p_2988_ = lean_string_utf8_next_fast(v_s_2926_, v_p_2930_);
lean_dec(v_p_2930_);
v_decide_2989_ = lean_nat_dec_eq(v_p_2988_, v___x_2937_);
if (v_decide_2989_ == 0)
{
uint32_t v___x_2990_; uint8_t v___x_2991_; 
v___x_2990_ = lean_string_utf8_get_fast(v_s_2926_, v_p_2988_);
v___x_2991_ = lean_uint32_dec_eq(v___x_2990_, v___x_2972_);
if (v___x_2991_ == 0)
{
lean_object* v___x_2992_; lean_object* v___x_2993_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v___x_2992_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1));
v___x_2993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2993_, 0, v___x_2992_);
lean_ctor_set(v___x_2993_, 1, v_p_2988_);
return v___x_2993_;
}
else
{
lean_object* v___x_2994_; lean_object* v___x_2995_; uint8_t v___x_2996_; 
v___x_2994_ = lean_array_get_size(v_ands_2929_);
v___x_2995_ = lean_unsigned_to_nat(0u);
v___x_2996_ = lean_nat_dec_eq(v___x_2994_, v___x_2995_);
if (v___x_2996_ == 0)
{
lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
v___x_2997_ = lean_array_push(v_ors_2928_, v_ands_2929_);
v___x_2998_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__2));
v___x_2999_ = lean_string_utf8_next_fast(v_s_2926_, v_p_2988_);
v_needsRange_2927_ = v___x_2969_;
v_ors_2928_ = v___x_2997_;
v_ands_2929_ = v___x_2998_;
v_p_2930_ = v___x_2999_;
goto _start;
}
else
{
lean_object* v___x_3001_; lean_object* v___x_3002_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v___x_3001_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0));
v___x_3002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3001_);
lean_ctor_set(v___x_3002_, 1, v_p_2988_);
return v___x_3002_;
}
}
}
else
{
lean_object* v___x_3003_; lean_object* v___x_3004_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v___x_3003_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1));
v___x_3004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_3003_);
lean_ctor_set(v___x_3004_, 1, v_p_2988_);
return v___x_3004_;
}
}
}
else
{
if (v_needsRange_2927_ == 0)
{
lean_object* v___x_3005_; 
v___x_3005_ = lean_string_utf8_next_fast(v_s_2926_, v_p_2930_);
lean_dec(v_p_2930_);
v_needsRange_2927_ = v___x_2969_;
v_p_2930_ = v___x_3005_;
goto _start;
}
else
{
lean_object* v___x_3007_; lean_object* v___x_3008_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v___x_3007_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0));
v___x_3008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3007_);
lean_ctor_set(v___x_3008_, 1, v_p_2930_);
return v___x_3008_;
}
}
}
else
{
goto v___jp_2934_;
}
}
else
{
goto v___jp_2934_;
}
}
else
{
goto v___jp_2934_;
}
}
else
{
goto v___jp_2934_;
}
}
else
{
lean_object* v_p_3009_; uint8_t v_decide_3010_; 
v_p_3009_ = lean_string_utf8_next_fast(v_s_2926_, v_p_2930_);
lean_dec(v_p_2930_);
v_decide_3010_ = lean_nat_dec_eq(v_p_3009_, v___x_2937_);
if (v_decide_3010_ == 0)
{
lean_object* v___x_3011_; 
lean_inc_ref(v_s_2926_);
v___x_3011_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde(v_s_2926_, v_ands_2929_, v_p_3009_);
if (lean_ptr_tag(v___x_3011_) == 0)
{
lean_object* v_a_3012_; lean_object* v_a_3013_; 
v_a_3012_ = lean_ctor_get(v___x_3011_, 0);
lean_inc(v_a_3012_);
v_a_3013_ = lean_ctor_get(v___x_3011_, 1);
lean_inc(v_a_3013_);
lean_dec_ref_known(v___x_3011_, 2);
v_needsRange_2927_ = v_decide_3010_;
v_ands_2929_ = v_a_3012_;
v_p_2930_ = v_a_3013_;
goto _start;
}
else
{
lean_object* v_a_3015_; lean_object* v_a_3016_; lean_object* v___x_3018_; uint8_t v_isShared_3019_; uint8_t v_isSharedCheck_3023_; 
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v_a_3015_ = lean_ctor_get(v___x_3011_, 0);
v_a_3016_ = lean_ctor_get(v___x_3011_, 1);
v_isSharedCheck_3023_ = !lean_is_exclusive(v___x_3011_);
if (v_isSharedCheck_3023_ == 0)
{
v___x_3018_ = v___x_3011_;
v_isShared_3019_ = v_isSharedCheck_3023_;
goto v_resetjp_3017_;
}
else
{
lean_inc(v_a_3016_);
lean_inc(v_a_3015_);
lean_dec(v___x_3011_);
v___x_3018_ = lean_box(0);
v_isShared_3019_ = v_isSharedCheck_3023_;
goto v_resetjp_3017_;
}
v_resetjp_3017_:
{
lean_object* v___x_3021_; 
if (v_isShared_3019_ == 0)
{
v___x_3021_ = v___x_3018_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_a_3015_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v_a_3016_);
v___x_3021_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
return v___x_3021_;
}
}
}
}
else
{
lean_object* v___x_3024_; lean_object* v___x_3025_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v___x_3024_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__3));
v___x_3025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3025_, 0, v___x_3024_);
lean_ctor_set(v___x_3025_, 1, v_p_3009_);
return v___x_3025_;
}
}
}
else
{
lean_object* v_p_3026_; uint8_t v_decide_3027_; 
v_p_3026_ = lean_string_utf8_next_fast(v_s_2926_, v_p_2930_);
lean_dec(v_p_2930_);
v_decide_3027_ = lean_nat_dec_eq(v_p_3026_, v___x_2937_);
if (v_decide_3027_ == 0)
{
lean_object* v___x_3028_; 
lean_inc_ref(v_s_2926_);
v___x_3028_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret(v_s_2926_, v_ands_2929_, v_p_3026_);
if (lean_ptr_tag(v___x_3028_) == 0)
{
lean_object* v_a_3029_; lean_object* v_a_3030_; 
v_a_3029_ = lean_ctor_get(v___x_3028_, 0);
lean_inc(v_a_3029_);
v_a_3030_ = lean_ctor_get(v___x_3028_, 1);
lean_inc(v_a_3030_);
lean_dec_ref_known(v___x_3028_, 2);
v_needsRange_2927_ = v_decide_3027_;
v_ands_2929_ = v_a_3029_;
v_p_2930_ = v_a_3030_;
goto _start;
}
else
{
lean_object* v_a_3032_; lean_object* v_a_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3040_; 
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v_a_3032_ = lean_ctor_get(v___x_3028_, 0);
v_a_3033_ = lean_ctor_get(v___x_3028_, 1);
v_isSharedCheck_3040_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_3035_ = v___x_3028_;
v_isShared_3036_ = v_isSharedCheck_3040_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_a_3033_);
lean_inc(v_a_3032_);
lean_dec(v___x_3028_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3040_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v___x_3038_; 
if (v_isShared_3036_ == 0)
{
v___x_3038_ = v___x_3035_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3039_; 
v_reuseFailAlloc_3039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3039_, 0, v_a_3032_);
lean_ctor_set(v_reuseFailAlloc_3039_, 1, v_a_3033_);
v___x_3038_ = v_reuseFailAlloc_3039_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
return v___x_3038_;
}
}
}
}
else
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v___x_3041_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__4));
v___x_3042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3041_);
lean_ctor_set(v___x_3042_, 1, v_p_3026_);
return v___x_3042_;
}
}
}
else
{
goto v___jp_2939_;
}
}
v___jp_3043_:
{
uint32_t v___x_3044_; uint8_t v___x_3045_; 
v___x_3044_ = 48;
v___x_3045_ = lean_uint32_dec_le(v___x_3044_, v_c_2953_);
if (v___x_3045_ == 0)
{
goto v___jp_2954_;
}
else
{
uint32_t v___x_3046_; uint8_t v___x_3047_; 
v___x_3046_ = 57;
v___x_3047_ = lean_uint32_dec_le(v_c_2953_, v___x_3046_);
if (v___x_3047_ == 0)
{
goto v___jp_2954_;
}
else
{
goto v___jp_2939_;
}
}
}
v___jp_3048_:
{
uint32_t v___x_3049_; uint8_t v___x_3050_; 
v___x_3049_ = 97;
v___x_3050_ = lean_uint32_dec_le(v___x_3049_, v_c_2953_);
if (v___x_3050_ == 0)
{
goto v___jp_3043_;
}
else
{
uint32_t v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = 122;
v___x_3052_ = lean_uint32_dec_le(v_c_2953_, v___x_3051_);
if (v___x_3052_ == 0)
{
goto v___jp_3043_;
}
else
{
goto v___jp_2939_;
}
}
}
}
else
{
lean_dec_ref(v_s_2926_);
if (v_needsRange_2927_ == 0)
{
lean_object* v___x_3057_; lean_object* v___x_3058_; uint8_t v___x_3059_; 
v___x_3057_ = lean_array_get_size(v_ands_2929_);
v___x_3058_ = lean_unsigned_to_nat(0u);
v___x_3059_ = lean_nat_dec_eq(v___x_3057_, v___x_3058_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3060_ = lean_array_push(v_ors_2928_, v_ands_2929_);
v___x_3061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3061_, 0, v___x_3060_);
lean_ctor_set(v___x_3061_, 1, v_p_2930_);
return v___x_3061_;
}
else
{
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
goto v___jp_2931_;
}
}
else
{
lean_dec_ref(v_ands_2929_);
lean_dec_ref(v_ors_2928_);
goto v___jp_2931_;
}
}
v___jp_2931_:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0));
v___x_2933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
lean_ctor_set(v___x_2933_, 1, v_p_2930_);
return v___x_2933_;
}
v___jp_2934_:
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_string_utf8_next_fast(v_s_2926_, v_p_2930_);
lean_dec(v_p_2930_);
v_p_2930_ = v___x_2935_;
goto _start;
}
v___jp_2939_:
{
lean_object* v___x_2940_; 
lean_inc_ref(v_s_2926_);
v___x_2940_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild(v_s_2926_, v_ands_2929_, v_p_2930_);
if (lean_ptr_tag(v___x_2940_) == 0)
{
lean_object* v_a_2941_; lean_object* v_a_2942_; 
v_a_2941_ = lean_ctor_get(v___x_2940_, 0);
lean_inc(v_a_2941_);
v_a_2942_ = lean_ctor_get(v___x_2940_, 1);
lean_inc(v_a_2942_);
lean_dec_ref_known(v___x_2940_, 2);
v_needsRange_2927_ = v_decide_2938_;
v_ands_2929_ = v_a_2941_;
v_p_2930_ = v_a_2942_;
goto _start;
}
else
{
lean_object* v_a_2944_; lean_object* v_a_2945_; lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_2952_; 
lean_dec_ref(v_ors_2928_);
lean_dec_ref(v_s_2926_);
v_a_2944_ = lean_ctor_get(v___x_2940_, 0);
v_a_2945_ = lean_ctor_get(v___x_2940_, 1);
v_isSharedCheck_2952_ = !lean_is_exclusive(v___x_2940_);
if (v_isSharedCheck_2952_ == 0)
{
v___x_2947_ = v___x_2940_;
v_isShared_2948_ = v_isSharedCheck_2952_;
goto v_resetjp_2946_;
}
else
{
lean_inc(v_a_2945_);
lean_inc(v_a_2944_);
lean_dec(v___x_2940_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_2952_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
lean_object* v___x_2950_; 
if (v_isShared_2948_ == 0)
{
v___x_2950_ = v___x_2947_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v_a_2944_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v_a_2945_);
v___x_2950_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
return v___x_2950_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___boxed(lean_object* v_s_3062_, lean_object* v_needsRange_3063_, lean_object* v_ors_3064_, lean_object* v_ands_3065_, lean_object* v_p_3066_){
_start:
{
uint8_t v_needsRange_boxed_3067_; lean_object* v_res_3068_; 
v_needsRange_boxed_3067_ = lean_unbox(v_needsRange_3063_);
v_res_3068_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(v_s_3062_, v_needsRange_boxed_3067_, v_ors_3064_, v_ands_3065_, v_p_3066_);
return v_res_3068_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM(lean_object* v_s_3071_, lean_object* v_a_3072_){
_start:
{
uint8_t v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; 
v___x_3073_ = 1;
v___x_3074_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0));
lean_inc_ref(v_s_3071_);
v___x_3075_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(v_s_3071_, v___x_3073_, v___x_3074_, v___x_3074_, v_a_3072_);
if (lean_ptr_tag(v___x_3075_) == 0)
{
lean_object* v_a_3076_; lean_object* v_a_3077_; lean_object* v___x_3079_; uint8_t v_isShared_3080_; uint8_t v_isSharedCheck_3085_; 
v_a_3076_ = lean_ctor_get(v___x_3075_, 0);
v_a_3077_ = lean_ctor_get(v___x_3075_, 1);
v_isSharedCheck_3085_ = !lean_is_exclusive(v___x_3075_);
if (v_isSharedCheck_3085_ == 0)
{
v___x_3079_ = v___x_3075_;
v_isShared_3080_ = v_isSharedCheck_3085_;
goto v_resetjp_3078_;
}
else
{
lean_inc(v_a_3077_);
lean_inc(v_a_3076_);
lean_dec(v___x_3075_);
v___x_3079_ = lean_box(0);
v_isShared_3080_ = v_isSharedCheck_3085_;
goto v_resetjp_3078_;
}
v_resetjp_3078_:
{
lean_object* v___x_3081_; lean_object* v___x_3083_; 
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v_s_3071_);
lean_ctor_set(v___x_3081_, 1, v_a_3076_);
if (v_isShared_3080_ == 0)
{
lean_ctor_set(v___x_3079_, 0, v___x_3081_);
v___x_3083_ = v___x_3079_;
goto v_reusejp_3082_;
}
else
{
lean_object* v_reuseFailAlloc_3084_; 
v_reuseFailAlloc_3084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3084_, 0, v___x_3081_);
lean_ctor_set(v_reuseFailAlloc_3084_, 1, v_a_3077_);
v___x_3083_ = v_reuseFailAlloc_3084_;
goto v_reusejp_3082_;
}
v_reusejp_3082_:
{
return v___x_3083_;
}
}
}
else
{
lean_object* v_a_3086_; lean_object* v_a_3087_; lean_object* v___x_3089_; uint8_t v_isShared_3090_; uint8_t v_isSharedCheck_3094_; 
lean_dec_ref(v_s_3071_);
v_a_3086_ = lean_ctor_get(v___x_3075_, 0);
v_a_3087_ = lean_ctor_get(v___x_3075_, 1);
v_isSharedCheck_3094_ = !lean_is_exclusive(v___x_3075_);
if (v_isSharedCheck_3094_ == 0)
{
v___x_3089_ = v___x_3075_;
v_isShared_3090_ = v_isSharedCheck_3094_;
goto v_resetjp_3088_;
}
else
{
lean_inc(v_a_3087_);
lean_inc(v_a_3086_);
lean_dec(v___x_3075_);
v___x_3089_ = lean_box(0);
v_isShared_3090_ = v_isSharedCheck_3094_;
goto v_resetjp_3088_;
}
v_resetjp_3088_:
{
lean_object* v___x_3092_; 
if (v_isShared_3090_ == 0)
{
v___x_3092_ = v___x_3089_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v_a_3086_);
lean_ctor_set(v_reuseFailAlloc_3093_, 1, v_a_3087_);
v___x_3092_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
return v___x_3092_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_VerRange_parse(lean_object* v_s_3095_){
_start:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; uint8_t v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3096_ = lean_unsigned_to_nat(0u);
v___x_3097_ = lean_string_utf8_byte_size(v_s_3095_);
v___x_3098_ = 1;
v___x_3099_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0));
lean_inc_ref(v_s_3095_);
v___x_3100_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(v_s_3095_, v___x_3098_, v___x_3099_, v___x_3099_, v___x_3096_);
if (lean_ptr_tag(v___x_3100_) == 0)
{
lean_object* v_a_3101_; lean_object* v_a_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3115_; 
v_a_3101_ = lean_ctor_get(v___x_3100_, 0);
v_a_3102_ = lean_ctor_get(v___x_3100_, 1);
v_isSharedCheck_3115_ = !lean_is_exclusive(v___x_3100_);
if (v_isSharedCheck_3115_ == 0)
{
v___x_3104_ = v___x_3100_;
v_isShared_3105_ = v_isSharedCheck_3115_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_a_3102_);
lean_inc(v_a_3101_);
lean_dec(v___x_3100_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3115_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
uint8_t v_decide_3106_; 
v_decide_3106_ = lean_nat_dec_eq(v_a_3102_, v___x_3097_);
if (v_decide_3106_ == 0)
{
lean_object* v_tail_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; uint8_t v_tag_3110_; 
lean_del_object(v___x_3104_);
lean_dec(v_a_3101_);
v_tail_3107_ = lean_string_utf8_extract(v_s_3095_, v_a_3102_, v___x_3097_);
lean_dec(v_a_3102_);
lean_dec_ref(v_s_3095_);
v___x_3108_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_3109_ = lean_string_append(v___x_3108_, v_tail_3107_);
lean_dec_ref(v_tail_3107_);
v_tag_3110_ = 0;
struct lean_results_1 _res = {v___x_3109_, v_tag_3110_};
return _res;
}
else
{
lean_object* v___x_3112_; 
lean_dec(v_a_3102_);
if (v_isShared_3105_ == 0)
{
lean_ctor_set(v___x_3104_, 1, v_a_3101_);
lean_ctor_set(v___x_3104_, 0, v_s_3095_);
v___x_3112_ = v___x_3104_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v_s_3095_);
lean_ctor_set(v_reuseFailAlloc_3114_, 1, v_a_3101_);
v___x_3112_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
uint8_t v_tag_3113_; 
v_tag_3113_ = 1;
struct lean_results_1 _res = {v___x_3112_, v_tag_3113_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3116_; uint8_t v_tag_3117_; 
lean_dec_ref(v_s_3095_);
v_a_3116_ = lean_ctor_get(v___x_3100_, 0);
lean_inc(v_a_3116_);
lean_dec_ref_known(v___x_3100_, 2);
v_tag_3117_ = 0;
struct lean_results_1 _res = {v_a_3116_, v_tag_3117_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_parse___boxed(lean_object* v_s_3118_){
_start:
{
lean_object* v_res_3119_; 
{
struct lean_results_1 _res = l_Lake_VerRange_parse(v_s_3118_);
v_res_3119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3119_, 0, _res.v0);
}
return v_res_3119_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(lean_object* v_ver_3122_, lean_object* v_as_3123_, size_t v_i_3124_, size_t v_stop_3125_){
_start:
{
uint8_t v___x_3126_; 
v___x_3126_ = lean_usize_dec_eq(v_i_3124_, v_stop_3125_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; uint8_t v___x_3128_; 
v___x_3127_ = lean_array_uget_borrowed(v_as_3123_, v_i_3124_);
v___x_3128_ = l_Lake_VerComparator_test(v___x_3127_, v_ver_3122_);
if (v___x_3128_ == 0)
{
uint8_t v___x_3129_; 
v___x_3129_ = 1;
return v___x_3129_;
}
else
{
size_t v___x_3130_; size_t v___x_3131_; 
v___x_3130_ = ((size_t)1ULL);
v___x_3131_ = lean_usize_add(v_i_3124_, v___x_3130_);
v_i_3124_ = v___x_3131_;
goto _start;
}
}
else
{
uint8_t v___x_3133_; 
v___x_3133_ = 0;
return v___x_3133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0___boxed(lean_object* v_ver_3134_, lean_object* v_as_3135_, lean_object* v_i_3136_, lean_object* v_stop_3137_){
_start:
{
size_t v_i_boxed_3138_; size_t v_stop_boxed_3139_; uint8_t v_res_3140_; lean_object* v_r_3141_; 
v_i_boxed_3138_ = lean_unbox_usize(v_i_3136_);
lean_dec(v_i_3136_);
v_stop_boxed_3139_ = lean_unbox_usize(v_stop_3137_);
lean_dec(v_stop_3137_);
v_res_3140_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(v_ver_3134_, v_as_3135_, v_i_boxed_3138_, v_stop_boxed_3139_);
lean_dec_ref(v_as_3135_);
lean_dec_ref(v_ver_3134_);
v_r_3141_ = lean_box(v_res_3140_);
return v_r_3141_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(lean_object* v_ver_3142_, lean_object* v_as_3143_, size_t v_i_3144_, size_t v_stop_3145_){
_start:
{
uint8_t v___x_3146_; 
v___x_3146_ = lean_usize_dec_eq(v_i_3144_, v_stop_3145_);
if (v___x_3146_ == 0)
{
uint8_t v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; uint8_t v___x_3151_; 
v___x_3147_ = 1;
v___x_3148_ = lean_array_uget_borrowed(v_as_3143_, v_i_3144_);
v___x_3149_ = lean_unsigned_to_nat(0u);
v___x_3150_ = lean_array_get_size(v___x_3148_);
v___x_3151_ = lean_nat_dec_lt(v___x_3149_, v___x_3150_);
if (v___x_3151_ == 0)
{
return v___x_3147_;
}
else
{
if (v___x_3151_ == 0)
{
return v___x_3147_;
}
else
{
size_t v___x_3152_; size_t v___x_3153_; uint8_t v___x_3154_; 
v___x_3152_ = ((size_t)0ULL);
v___x_3153_ = lean_usize_of_nat(v___x_3150_);
v___x_3154_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(v_ver_3142_, v___x_3148_, v___x_3152_, v___x_3153_);
if (v___x_3154_ == 0)
{
return v___x_3147_;
}
else
{
size_t v___x_3155_; size_t v___x_3156_; 
v___x_3155_ = ((size_t)1ULL);
v___x_3156_ = lean_usize_add(v_i_3144_, v___x_3155_);
v_i_3144_ = v___x_3156_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3158_; 
v___x_3158_ = 0;
return v___x_3158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1___boxed(lean_object* v_ver_3159_, lean_object* v_as_3160_, lean_object* v_i_3161_, lean_object* v_stop_3162_){
_start:
{
size_t v_i_boxed_3163_; size_t v_stop_boxed_3164_; uint8_t v_res_3165_; lean_object* v_r_3166_; 
v_i_boxed_3163_ = lean_unbox_usize(v_i_3161_);
lean_dec(v_i_3161_);
v_stop_boxed_3164_ = lean_unbox_usize(v_stop_3162_);
lean_dec(v_stop_3162_);
v_res_3165_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(v_ver_3159_, v_as_3160_, v_i_boxed_3163_, v_stop_boxed_3164_);
lean_dec_ref(v_as_3160_);
lean_dec_ref(v_ver_3159_);
v_r_3166_ = lean_box(v_res_3165_);
return v_r_3166_;
}
}
LEAN_EXPORT uint8_t l_Lake_VerRange_test(lean_object* v_self_3167_, lean_object* v_ver_3168_){
_start:
{
lean_object* v_clauses_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; uint8_t v___x_3172_; 
v_clauses_3169_ = lean_ctor_get(v_self_3167_, 1);
v___x_3170_ = lean_unsigned_to_nat(0u);
v___x_3171_ = lean_array_get_size(v_clauses_3169_);
v___x_3172_ = lean_nat_dec_lt(v___x_3170_, v___x_3171_);
if (v___x_3172_ == 0)
{
return v___x_3172_;
}
else
{
if (v___x_3172_ == 0)
{
return v___x_3172_;
}
else
{
size_t v___x_3173_; size_t v___x_3174_; uint8_t v___x_3175_; 
v___x_3173_ = ((size_t)0ULL);
v___x_3174_ = lean_usize_of_nat(v___x_3171_);
v___x_3175_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(v_ver_3168_, v_clauses_3169_, v___x_3173_, v___x_3174_);
return v___x_3175_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_test___boxed(lean_object* v_self_3176_, lean_object* v_ver_3177_){
_start:
{
uint8_t v_res_3178_; lean_object* v_r_3179_; 
v_res_3178_ = l_Lake_VerRange_test(v_self_3176_, v_ver_3177_);
lean_dec_ref(v_ver_3177_);
lean_dec_ref(v_self_3176_);
v_r_3179_ = lean_box(v_res_3178_);
return v_r_3179_;
}
}
lean_object* runtime_initialize_Lean_Data_Json(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Date(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Trie(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Version(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Date(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Trie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_SemVerCore_instLT = _init_l_Lake_SemVerCore_instLT();
lean_mark_persistent(l_Lake_SemVerCore_instLT);
l_Lake_SemVerCore_instLE = _init_l_Lake_SemVerCore_instLE();
lean_mark_persistent(l_Lake_SemVerCore_instLE);
l_Lake_StdVer_instLT = _init_l_Lake_StdVer_instLT();
lean_mark_persistent(l_Lake_StdVer_instLT);
l_Lake_StdVer_instLE = _init_l_Lake_StdVer_instLE();
lean_mark_persistent(l_Lake_StdVer_instLE);
l_Lake_ToolchainVer_instLT = _init_l_Lake_ToolchainVer_instLT();
lean_mark_persistent(l_Lake_ToolchainVer_instLT);
l_Lake_ToolchainVer_instLE = _init_l_Lake_ToolchainVer_instLE();
lean_mark_persistent(l_Lake_ToolchainVer_instLE);
l_Lake_instInhabitedComparatorOp_default = _init_l_Lake_instInhabitedComparatorOp_default();
l_Lake_instInhabitedComparatorOp = _init_l_Lake_instInhabitedComparatorOp();
l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie = _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie();
lean_mark_persistent(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Version(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json(uint8_t builtin);
lean_object* initialize_Lake_Util_Date(uint8_t builtin);
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Lean_Data_Trie(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Version(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Date(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Trie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Version(builtin);
}
#ifdef __cplusplus
}
#endif
