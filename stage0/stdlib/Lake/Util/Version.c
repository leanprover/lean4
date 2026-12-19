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
lean_object* l_IO_FS_readFile(lean_object*);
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
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lake_instReprDate_repr___redArg(lean_object*);
uint8_t l_Lake_instDecidableEqDate_decEq(lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t l_String_decLE(lean_object*, lean_object*);
uint8_t l_Lake_instOrdDate_ord(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lake_SemVerCore_parse(lean_object*);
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
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instFromJson___lam__0(lean_object*);
static const lean_closure_object l_Lake_SemVerCore_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_instFromJson___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lake_StdVer_parse(lean_object*);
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
LEAN_EXPORT lean_object* l_Lake_StdVer_instFromJson___lam__0(lean_object*);
static const lean_closure_object l_Lake_StdVer_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_instFromJson___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofFile_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofFile_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofDir_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofDir_x3f___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_toString___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ToolchainVer_instToString___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_instToString = (const lean_object*)&l_Lake_ToolchainVer_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_instToJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ToolchainVer_instToJson___closed__0 = (const lean_object*)&l_Lake_ToolchainVer_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ToolchainVer_instToJson = (const lean_object*)&l_Lake_ToolchainVer_instToJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instFromJson___lam__0(lean_object*);
static const lean_closure_object l_Lake_ToolchainVer_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ToolchainVer_instFromJson___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
static const lean_closure_object l_Lake_instDecodeVersionSemVerCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_SemVerCore_parse, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instDecodeVersionSemVerCore___closed__0 = (const lean_object*)&l_Lake_instDecodeVersionSemVerCore___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instDecodeVersionSemVerCore = (const lean_object*)&l_Lake_instDecodeVersionSemVerCore___closed__0_value;
static const lean_closure_object l_Lake_instDecodeVersionStdVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_StdVer_parse, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instDecodeVersionStdVer___closed__0 = (const lean_object*)&l_Lake_instDecodeVersionStdVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instDecodeVersionStdVer = (const lean_object*)&l_Lake_instDecodeVersionStdVer___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instDecodeVersionToolchainVer___lam__0(lean_object*);
static const lean_closure_object l_Lake_instDecodeVersionToolchainVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instDecodeVersionToolchainVer___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lake_VerComparator_parse(lean_object*);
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
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "invalid patch version: components after a wildcard must be wildcards"};
static const lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0 = (const lean_object*)&l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0_value;
static const lean_string_object l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 183, .m_capacity = 183, .m_length = 180, .m_data = "invalid version range: bare versions are not supported; if you want to pin a specific version, use '=' before the full version; otherwise, use '≥' to support it and future versions"};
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
LEAN_EXPORT lean_object* l_Lake_VerRange_parse(lean_object*);
static const lean_closure_object l_Lake_VerRange_instDecodeVersion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_VerRange_parse, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg(lean_object* v_s_286_, lean_object* v_x_287_, lean_object* v_startPos_288_, lean_object* v_endPos_289_){
_start:
{
lean_object* v___x_290_; 
lean_inc_ref(v_s_286_);
v___x_290_ = lean_apply_2(v_x_287_, v_s_286_, v_startPos_288_);
if (lean_obj_tag(v___x_290_) == 0)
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
lean_object* v_tail_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
lean_dec(v_a_291_);
v_tail_294_ = lean_string_utf8_extract(v_s_286_, v_a_292_, v_endPos_289_);
lean_dec(v_a_292_);
lean_dec_ref(v_s_286_);
v___x_295_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_296_ = lean_string_append(v___x_295_, v_tail_294_);
lean_dec_ref(v_tail_294_);
v___x_297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
return v___x_297_;
}
else
{
lean_object* v___x_298_; 
lean_dec(v_a_292_);
lean_dec_ref(v_s_286_);
v___x_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_298_, 0, v_a_291_);
return v___x_298_;
}
}
else
{
lean_object* v_a_299_; lean_object* v___x_300_; 
lean_dec_ref(v_s_286_);
v_a_299_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_a_299_);
lean_dec_ref_known(v___x_290_, 2);
v___x_300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_300_, 0, v_a_299_);
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___boxed(lean_object* v_s_301_, lean_object* v_x_302_, lean_object* v_startPos_303_, lean_object* v_endPos_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l___private_Lake_Util_Version_0__Lake_runVerParse___redArg(v_s_301_, v_x_302_, v_startPos_303_, v_endPos_304_);
lean_dec(v_endPos_304_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse(lean_object* v_00_u03b1_306_, lean_object* v_s_307_, lean_object* v_x_308_, lean_object* v_startPos_309_, lean_object* v_endPos_310_){
_start:
{
lean_object* v___x_311_; 
lean_inc_ref(v_s_307_);
v___x_311_ = lean_apply_2(v_x_308_, v_s_307_, v_startPos_309_);
if (lean_obj_tag(v___x_311_) == 0)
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
lean_object* v_tail_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
lean_dec(v_a_312_);
v_tail_315_ = lean_string_utf8_extract(v_s_307_, v_a_313_, v_endPos_310_);
lean_dec(v_a_313_);
lean_dec_ref(v_s_307_);
v___x_316_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_317_ = lean_string_append(v___x_316_, v_tail_315_);
lean_dec_ref(v_tail_315_);
v___x_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
else
{
lean_object* v___x_319_; 
lean_dec(v_a_313_);
lean_dec_ref(v_s_307_);
v___x_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_319_, 0, v_a_312_);
return v___x_319_;
}
}
else
{
lean_object* v_a_320_; lean_object* v___x_321_; 
lean_dec_ref(v_s_307_);
v_a_320_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_311_, 2);
v___x_321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_321_, 0, v_a_320_);
return v___x_321_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_runVerParse___boxed(lean_object* v_00_u03b1_322_, lean_object* v_s_323_, lean_object* v_x_324_, lean_object* v_startPos_325_, lean_object* v_endPos_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l___private_Lake_Util_Version_0__Lake_runVerParse(v_00_u03b1_322_, v_s_323_, v_x_324_, v_startPos_325_, v_endPos_326_);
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
LEAN_EXPORT lean_object* l_Lake_SemVerCore_parse(lean_object* v_s_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = lean_unsigned_to_nat(0u);
v___x_558_ = lean_string_utf8_byte_size(v_s_556_);
lean_inc_ref(v_s_556_);
v___x_559_ = l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(v_s_556_, v___x_557_);
if (lean_obj_tag(v___x_559_) == 0)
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
lean_object* v_tail_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
lean_dec(v_a_560_);
v_tail_563_ = lean_string_utf8_extract(v_s_556_, v_a_561_, v___x_558_);
lean_dec(v_a_561_);
lean_dec_ref(v_s_556_);
v___x_564_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_565_ = lean_string_append(v___x_564_, v_tail_563_);
lean_dec_ref(v_tail_563_);
v___x_566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
return v___x_566_;
}
else
{
lean_object* v___x_567_; 
lean_dec(v_a_561_);
lean_dec_ref(v_s_556_);
v___x_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_567_, 0, v_a_560_);
return v___x_567_;
}
}
else
{
lean_object* v_a_568_; lean_object* v___x_569_; 
lean_dec_ref(v_s_556_);
v_a_568_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_a_568_);
lean_dec_ref_known(v___x_559_, 2);
v___x_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_569_, 0, v_a_568_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_toString(lean_object* v_ver_571_){
_start:
{
lean_object* v_major_572_; lean_object* v_minor_573_; lean_object* v_patch_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v_major_572_ = lean_ctor_get(v_ver_571_, 0);
v_minor_573_ = lean_ctor_get(v_ver_571_, 1);
v_patch_574_ = lean_ctor_get(v_ver_571_, 2);
v___x_575_ = l_Nat_reprFast(v_major_572_);
v___x_576_ = ((lean_object*)(l_Lake_SemVerCore_toString___closed__0));
v___x_577_ = lean_string_append(v___x_575_, v___x_576_);
v___x_578_ = l_Nat_reprFast(v_minor_573_);
v___x_579_ = lean_string_append(v___x_577_, v___x_578_);
lean_dec_ref(v___x_578_);
v___x_580_ = lean_string_append(v___x_579_, v___x_576_);
v___x_581_ = l_Nat_reprFast(v_patch_574_);
v___x_582_ = lean_string_append(v___x_580_, v___x_581_);
lean_dec_ref(v___x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_toString___boxed(lean_object* v_ver_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Lake_SemVerCore_toString(v_ver_583_);
lean_dec_ref(v_ver_583_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instToJson___lam__0(lean_object* v_x_587_){
_start:
{
lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_588_ = l_Lake_SemVerCore_toString(v_x_587_);
v___x_589_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_589_, 0, v___x_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instToJson___lam__0___boxed(lean_object* v_x_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lake_SemVerCore_instToJson___lam__0(v_x_590_);
lean_dec_ref(v_x_590_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lake_SemVerCore_instFromJson___lam__0(lean_object* v_x_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_Json_getStr_x3f(v_x_594_);
if (lean_obj_tag(v___x_595_) == 0)
{
lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_603_; 
v_a_596_ = lean_ctor_get(v___x_595_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_595_);
if (v_isSharedCheck_603_ == 0)
{
v___x_598_ = v___x_595_;
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_dec(v___x_595_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_596_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
else
{
lean_object* v_a_604_; lean_object* v___x_605_; 
v_a_604_ = lean_ctor_get(v___x_595_, 0);
lean_inc(v_a_604_);
lean_dec_ref_known(v___x_595_, 1);
v___x_605_ = l_Lake_SemVerCore_parse(v_a_604_);
return v___x_605_;
}
}
}
static lean_object* _init_l_Lake_instReprStdVer_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_622_ = lean_unsigned_to_nat(16u);
v___x_623_ = lean_nat_to_int(v___x_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr___redArg(lean_object* v_x_627_){
_start:
{
lean_object* v_toSemVerCore_628_; lean_object* v_specialDescr_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_662_; 
v_toSemVerCore_628_ = lean_ctor_get(v_x_627_, 0);
v_specialDescr_629_ = lean_ctor_get(v_x_627_, 1);
v_isSharedCheck_662_ = !lean_is_exclusive(v_x_627_);
if (v_isSharedCheck_662_ == 0)
{
v___x_631_ = v_x_627_;
v_isShared_632_ = v_isSharedCheck_662_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_specialDescr_629_);
lean_inc(v_toSemVerCore_628_);
lean_dec(v_x_627_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_662_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_638_; 
v___x_633_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_634_ = ((lean_object*)(l_Lake_instReprStdVer_repr___redArg___closed__3));
v___x_635_ = lean_obj_once(&l_Lake_instReprStdVer_repr___redArg___closed__4, &l_Lake_instReprStdVer_repr___redArg___closed__4_once, _init_l_Lake_instReprStdVer_repr___redArg___closed__4);
v___x_636_ = l_Lake_instReprSemVerCore_repr___redArg(v_toSemVerCore_628_);
lean_dec_ref(v_toSemVerCore_628_);
if (v_isShared_632_ == 0)
{
lean_ctor_set_tag(v___x_631_, 4);
lean_ctor_set(v___x_631_, 1, v___x_636_);
lean_ctor_set(v___x_631_, 0, v___x_635_);
v___x_638_ = v___x_631_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v___x_636_);
v___x_638_ = v_reuseFailAlloc_661_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
uint8_t v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_639_ = 0;
v___x_640_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_640_, 0, v___x_638_);
lean_ctor_set_uint8(v___x_640_, sizeof(void*)*1, v___x_639_);
v___x_641_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_634_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v___x_642_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_643_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_641_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
v___x_644_ = lean_box(1);
v___x_645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_643_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = ((lean_object*)(l_Lake_instReprStdVer_repr___redArg___closed__6));
v___x_647_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_645_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
lean_ctor_set(v___x_648_, 1, v___x_633_);
v___x_649_ = l_String_quote(v_specialDescr_629_);
v___x_650_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
v___x_651_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_651_, 0, v___x_635_);
lean_ctor_set(v___x_651_, 1, v___x_650_);
v___x_652_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_652_, 0, v___x_651_);
lean_ctor_set_uint8(v___x_652_, sizeof(void*)*1, v___x_639_);
v___x_653_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_653_, 0, v___x_648_);
lean_ctor_set(v___x_653_, 1, v___x_652_);
v___x_654_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_655_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_656_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_656_, 0, v___x_655_);
lean_ctor_set(v___x_656_, 1, v___x_653_);
v___x_657_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_658_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_658_, 0, v___x_656_);
lean_ctor_set(v___x_658_, 1, v___x_657_);
v___x_659_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_659_, 0, v___x_654_);
lean_ctor_set(v___x_659_, 1, v___x_658_);
v___x_660_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_660_, 0, v___x_659_);
lean_ctor_set_uint8(v___x_660_, sizeof(void*)*1, v___x_639_);
return v___x_660_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr(lean_object* v_x_663_, lean_object* v_prec_664_){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l_Lake_instReprStdVer_repr___redArg(v_x_663_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprStdVer_repr___boxed(lean_object* v_x_666_, lean_object* v_prec_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Lake_instReprStdVer_repr(v_x_666_, v_prec_667_);
lean_dec(v_prec_667_);
return v_res_668_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqStdVer_decEq(lean_object* v_x_671_, lean_object* v_x_672_){
_start:
{
lean_object* v_toSemVerCore_673_; lean_object* v_specialDescr_674_; lean_object* v_toSemVerCore_675_; lean_object* v_specialDescr_676_; uint8_t v___x_677_; 
v_toSemVerCore_673_ = lean_ctor_get(v_x_671_, 0);
v_specialDescr_674_ = lean_ctor_get(v_x_671_, 1);
v_toSemVerCore_675_ = lean_ctor_get(v_x_672_, 0);
v_specialDescr_676_ = lean_ctor_get(v_x_672_, 1);
v___x_677_ = l_Lake_instDecidableEqSemVerCore_decEq(v_toSemVerCore_673_, v_toSemVerCore_675_);
if (v___x_677_ == 0)
{
return v___x_677_;
}
else
{
uint8_t v___x_678_; 
v___x_678_ = lean_string_dec_eq(v_specialDescr_674_, v_specialDescr_676_);
return v___x_678_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqStdVer_decEq___boxed(lean_object* v_x_679_, lean_object* v_x_680_){
_start:
{
uint8_t v_res_681_; lean_object* v_r_682_; 
v_res_681_ = l_Lake_instDecidableEqStdVer_decEq(v_x_679_, v_x_680_);
lean_dec_ref(v_x_680_);
lean_dec_ref(v_x_679_);
v_r_682_ = lean_box(v_res_681_);
return v_r_682_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqStdVer(lean_object* v_x_683_, lean_object* v_x_684_){
_start:
{
uint8_t v___x_685_; 
v___x_685_ = l_Lake_instDecidableEqStdVer_decEq(v_x_683_, v_x_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqStdVer___boxed(lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
uint8_t v_res_688_; lean_object* v_r_689_; 
v_res_688_ = l_Lake_instDecidableEqStdVer(v_x_686_, v_x_687_);
lean_dec_ref(v_x_687_);
lean_dec_ref(v_x_686_);
v_r_689_ = lean_box(v_res_688_);
return v_r_689_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instCoeSemVerCore___lam__0(lean_object* v_self_690_){
_start:
{
lean_object* v_toSemVerCore_691_; 
v_toSemVerCore_691_ = lean_ctor_get(v_self_690_, 0);
lean_inc_ref(v_toSemVerCore_691_);
return v_toSemVerCore_691_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instCoeSemVerCore___lam__0___boxed(lean_object* v_self_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Lake_StdVer_instCoeSemVerCore___lam__0(v_self_692_);
lean_dec_ref(v_self_692_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_ofSemVerCore(lean_object* v_ver_696_){
_start:
{
lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_697_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v_ver_696_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
return v___x_698_;
}
}
LEAN_EXPORT uint8_t l_Lake_StdVer_compare(lean_object* v_a_701_, lean_object* v_b_702_){
_start:
{
lean_object* v_toSemVerCore_703_; lean_object* v_specialDescr_704_; lean_object* v_toSemVerCore_705_; lean_object* v_specialDescr_706_; uint8_t v___x_707_; 
v_toSemVerCore_703_ = lean_ctor_get(v_a_701_, 0);
v_specialDescr_704_ = lean_ctor_get(v_a_701_, 1);
v_toSemVerCore_705_ = lean_ctor_get(v_b_702_, 0);
v_specialDescr_706_ = lean_ctor_get(v_b_702_, 1);
v___x_707_ = l_Lake_instOrdSemVerCore_ord(v_toSemVerCore_703_, v_toSemVerCore_705_);
if (v___x_707_ == 1)
{
lean_object* v___x_708_; uint8_t v___x_709_; 
v___x_708_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_709_ = lean_string_dec_eq(v_specialDescr_704_, v___x_708_);
if (v___x_709_ == 0)
{
uint8_t v___x_710_; 
v___x_710_ = lean_string_dec_eq(v_specialDescr_706_, v___x_708_);
if (v___x_710_ == 0)
{
uint8_t v___x_711_; 
v___x_711_ = lean_string_compare(v_specialDescr_704_, v_specialDescr_706_);
return v___x_711_;
}
else
{
uint8_t v___x_712_; 
v___x_712_ = 0;
return v___x_712_;
}
}
else
{
uint8_t v___x_713_; 
v___x_713_ = lean_string_dec_eq(v_specialDescr_706_, v___x_708_);
if (v___x_713_ == 0)
{
uint8_t v___x_714_; 
v___x_714_ = 2;
return v___x_714_;
}
else
{
return v___x_707_;
}
}
}
else
{
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_compare___boxed(lean_object* v_a_715_, lean_object* v_b_716_){
_start:
{
uint8_t v_res_717_; lean_object* v_r_718_; 
v_res_717_ = l_Lake_StdVer_compare(v_a_715_, v_b_716_);
lean_dec_ref(v_b_716_);
lean_dec_ref(v_a_715_);
v_r_718_ = lean_box(v_res_717_);
return v_r_718_;
}
}
static lean_object* _init_l_Lake_StdVer_instLT(void){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = lean_box(0);
return v___x_721_;
}
}
static lean_object* _init_l_Lake_StdVer_instLE(void){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = lean_box(0);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMin___lam__0(lean_object* v_x_723_, lean_object* v_y_724_){
_start:
{
uint8_t v___x_725_; 
v___x_725_ = l_Lake_StdVer_compare(v_x_723_, v_y_724_);
if (v___x_725_ == 2)
{
lean_inc_ref(v_y_724_);
return v_y_724_;
}
else
{
lean_inc_ref(v_x_723_);
return v_x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMin___lam__0___boxed(lean_object* v_x_726_, lean_object* v_y_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Lake_StdVer_instMin___lam__0(v_x_726_, v_y_727_);
lean_dec_ref(v_y_727_);
lean_dec_ref(v_x_726_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMax___lam__0(lean_object* v_x_731_, lean_object* v_y_732_){
_start:
{
uint8_t v___x_733_; 
v___x_733_ = l_Lake_StdVer_compare(v_x_731_, v_y_732_);
if (v___x_733_ == 2)
{
lean_inc_ref(v_x_731_);
return v_x_731_;
}
else
{
lean_inc_ref(v_y_732_);
return v_y_732_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_instMax___lam__0___boxed(lean_object* v_x_734_, lean_object* v_y_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Lake_StdVer_instMax___lam__0(v_x_734_, v_y_735_);
lean_dec_ref(v_y_735_);
lean_dec_ref(v_x_734_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_parseM(lean_object* v_s_739_, lean_object* v_a_740_){
_start:
{
lean_object* v___x_741_; 
lean_inc_ref(v_s_739_);
v___x_741_ = l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(v_s_739_, v_a_740_);
if (lean_obj_tag(v___x_741_) == 0)
{
lean_object* v_a_742_; lean_object* v_a_743_; lean_object* v___x_744_; 
v_a_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_a_742_);
v_a_743_ = lean_ctor_get(v___x_741_, 1);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_741_, 2);
v___x_744_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_739_, v_a_743_);
lean_dec_ref(v_s_739_);
if (lean_obj_tag(v___x_744_) == 0)
{
lean_object* v_a_745_; lean_object* v_a_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_754_; 
v_a_745_ = lean_ctor_get(v___x_744_, 0);
v_a_746_ = lean_ctor_get(v___x_744_, 1);
v_isSharedCheck_754_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_754_ == 0)
{
v___x_748_ = v___x_744_;
v_isShared_749_ = v_isSharedCheck_754_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_a_746_);
lean_inc(v_a_745_);
lean_dec(v___x_744_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_754_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v___x_750_; lean_object* v___x_752_; 
v___x_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_750_, 0, v_a_742_);
lean_ctor_set(v___x_750_, 1, v_a_745_);
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 0, v___x_750_);
v___x_752_ = v___x_748_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_a_746_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
}
else
{
lean_object* v_a_755_; lean_object* v_a_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
lean_dec(v_a_742_);
v_a_755_ = lean_ctor_get(v___x_744_, 0);
v_a_756_ = lean_ctor_get(v___x_744_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v___x_744_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_a_756_);
lean_inc(v_a_755_);
lean_dec(v___x_744_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_755_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_a_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
else
{
lean_object* v_a_764_; lean_object* v_a_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_772_; 
lean_dec_ref(v_s_739_);
v_a_764_ = lean_ctor_get(v___x_741_, 0);
v_a_765_ = lean_ctor_get(v___x_741_, 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_741_);
if (v_isSharedCheck_772_ == 0)
{
v___x_767_ = v___x_741_;
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_a_765_);
lean_inc(v_a_764_);
lean_dec(v___x_741_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_770_; 
if (v_isShared_768_ == 0)
{
v___x_770_ = v___x_767_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_764_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_a_765_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_StdVer_parse(lean_object* v_s_773_){
_start:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_774_ = lean_unsigned_to_nat(0u);
v___x_775_ = lean_string_utf8_byte_size(v_s_773_);
lean_inc_ref(v_s_773_);
v___x_776_ = l_Lake_StdVer_parseM(v_s_773_, v___x_774_);
if (lean_obj_tag(v___x_776_) == 0)
{
lean_object* v_a_777_; lean_object* v_a_778_; uint8_t v_decide_779_; 
v_a_777_ = lean_ctor_get(v___x_776_, 0);
lean_inc(v_a_777_);
v_a_778_ = lean_ctor_get(v___x_776_, 1);
lean_inc(v_a_778_);
lean_dec_ref_known(v___x_776_, 2);
v_decide_779_ = lean_nat_dec_eq(v_a_778_, v___x_775_);
if (v_decide_779_ == 0)
{
lean_object* v_tail_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
lean_dec(v_a_777_);
v_tail_780_ = lean_string_utf8_extract(v_s_773_, v_a_778_, v___x_775_);
lean_dec(v_a_778_);
lean_dec_ref(v_s_773_);
v___x_781_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_782_ = lean_string_append(v___x_781_, v_tail_780_);
lean_dec_ref(v_tail_780_);
v___x_783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
return v___x_783_;
}
else
{
lean_object* v___x_784_; 
lean_dec(v_a_778_);
lean_dec_ref(v_s_773_);
v___x_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_784_, 0, v_a_777_);
return v___x_784_;
}
}
else
{
lean_object* v_a_785_; lean_object* v___x_786_; 
lean_dec_ref(v_s_773_);
v_a_785_ = lean_ctor_get(v___x_776_, 0);
lean_inc(v_a_785_);
lean_dec_ref_known(v___x_776_, 2);
v___x_786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_786_, 0, v_a_785_);
return v___x_786_;
}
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
LEAN_EXPORT lean_object* l_Lake_StdVer_instFromJson___lam__0(lean_object* v_x_810_){
_start:
{
lean_object* v___x_811_; 
v___x_811_ = l_Lean_Json_getStr_x3f(v_x_810_);
if (lean_obj_tag(v___x_811_) == 0)
{
lean_object* v_a_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_819_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_819_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_819_ == 0)
{
v___x_814_ = v___x_811_;
v_isShared_815_ = v_isSharedCheck_819_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_a_812_);
lean_dec(v___x_811_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_819_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_817_; 
if (v_isShared_815_ == 0)
{
v___x_817_ = v___x_814_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v_a_812_);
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
lean_object* v_a_820_; lean_object* v___x_821_; 
v_a_820_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_a_820_);
lean_dec_ref_known(v___x_811_, 1);
v___x_821_ = l_Lake_StdVer_parse(v_a_820_);
return v___x_821_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorIdx___impl(lean_object* v_x_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = lean_obj_tag_nat(v_x_830_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorIdx___impl___boxed(lean_object* v_x_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Lake_ToolchainVer_ctorIdx___impl(v_x_832_);
lean_dec_ref(v_x_832_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim___redArg(lean_object* v_t_834_, lean_object* v_k_835_){
_start:
{
switch(lean_obj_tag(v_t_834_))
{
case 1:
{
lean_object* v_date_836_; lean_object* v_rev_837_; lean_object* v___x_838_; 
v_date_836_ = lean_ctor_get(v_t_834_, 0);
lean_inc_ref(v_date_836_);
v_rev_837_ = lean_ctor_get(v_t_834_, 1);
lean_inc(v_rev_837_);
lean_dec_ref_known(v_t_834_, 2);
v___x_838_ = lean_apply_2(v_k_835_, v_date_836_, v_rev_837_);
return v___x_838_;
}
case 2:
{
lean_object* v_n_839_; lean_object* v___x_840_; 
v_n_839_ = lean_ctor_get(v_t_834_, 0);
lean_inc(v_n_839_);
lean_dec_ref_known(v_t_834_, 1);
v___x_840_ = lean_apply_1(v_k_835_, v_n_839_);
return v___x_840_;
}
default: 
{
lean_object* v_ver_841_; lean_object* v___x_842_; 
v_ver_841_ = lean_ctor_get(v_t_834_, 0);
lean_inc_ref(v_ver_841_);
lean_dec_ref(v_t_834_);
v___x_842_ = lean_apply_1(v_k_835_, v_ver_841_);
return v___x_842_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim(lean_object* v_motive_843_, lean_object* v_ctorIdx_844_, lean_object* v_t_845_, lean_object* v_h_846_, lean_object* v_k_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_845_, v_k_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ctorElim___boxed(lean_object* v_motive_849_, lean_object* v_ctorIdx_850_, lean_object* v_t_851_, lean_object* v_h_852_, lean_object* v_k_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_Lake_ToolchainVer_ctorElim(v_motive_849_, v_ctorIdx_850_, v_t_851_, v_h_852_, v_k_853_);
lean_dec(v_ctorIdx_850_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release_elim___redArg(lean_object* v_t_855_, lean_object* v_release_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_855_, v_release_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release_elim(lean_object* v_motive_858_, lean_object* v_t_859_, lean_object* v_h_860_, lean_object* v_release_861_){
_start:
{
lean_object* v___x_862_; 
v___x_862_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_859_, v_release_861_);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly_elim___redArg(lean_object* v_t_863_, lean_object* v_nightly_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_863_, v_nightly_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly_elim(lean_object* v_motive_866_, lean_object* v_t_867_, lean_object* v_h_868_, lean_object* v_nightly_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_867_, v_nightly_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr_elim___redArg(lean_object* v_t_871_, lean_object* v_pr_872_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_871_, v_pr_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr_elim(lean_object* v_motive_874_, lean_object* v_t_875_, lean_object* v_h_876_, lean_object* v_pr_877_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_875_, v_pr_877_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other_elim___redArg(lean_object* v_t_879_, lean_object* v_other_880_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_879_, v_other_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other_elim(lean_object* v_motive_882_, lean_object* v_t_883_, lean_object* v_h_884_, lean_object* v_other_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lake_ToolchainVer_ctorElim___redArg(v_t_883_, v_other_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_casesOn___override___redArg(lean_object* v_t_887_, lean_object* v_release_888_, lean_object* v_nightly_889_, lean_object* v_pr_890_, lean_object* v_other_891_){
_start:
{
switch(lean_obj_tag(v_t_887_))
{
case 0:
{
lean_object* v_ver_892_; lean_object* v___x_893_; 
lean_dec(v_other_891_);
lean_dec(v_pr_890_);
lean_dec(v_nightly_889_);
v_ver_892_ = lean_ctor_get(v_t_887_, 1);
lean_inc_ref(v_ver_892_);
lean_dec_ref_known(v_t_887_, 2);
v___x_893_ = lean_apply_1(v_release_888_, v_ver_892_);
return v___x_893_;
}
case 1:
{
lean_object* v_date_894_; lean_object* v_rev_895_; lean_object* v___x_896_; 
lean_dec(v_other_891_);
lean_dec(v_pr_890_);
lean_dec(v_release_888_);
v_date_894_ = lean_ctor_get(v_t_887_, 1);
lean_inc_ref(v_date_894_);
v_rev_895_ = lean_ctor_get(v_t_887_, 2);
lean_inc(v_rev_895_);
lean_dec_ref_known(v_t_887_, 3);
v___x_896_ = lean_apply_2(v_nightly_889_, v_date_894_, v_rev_895_);
return v___x_896_;
}
case 2:
{
lean_object* v_n_897_; lean_object* v___x_898_; 
lean_dec(v_other_891_);
lean_dec(v_nightly_889_);
lean_dec(v_release_888_);
v_n_897_ = lean_ctor_get(v_t_887_, 1);
lean_inc(v_n_897_);
lean_dec_ref_known(v_t_887_, 2);
v___x_898_ = lean_apply_1(v_pr_890_, v_n_897_);
return v___x_898_;
}
default: 
{
lean_object* v_v_899_; lean_object* v___x_900_; 
lean_dec(v_pr_890_);
lean_dec(v_nightly_889_);
lean_dec(v_release_888_);
v_v_899_ = lean_ctor_get(v_t_887_, 1);
lean_inc_ref(v_v_899_);
lean_dec_ref_known(v_t_887_, 2);
v___x_900_ = lean_apply_1(v_other_891_, v_v_899_);
return v___x_900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_casesOn___override(lean_object* v_motive_901_, lean_object* v_t_902_, lean_object* v_release_903_, lean_object* v_nightly_904_, lean_object* v_pr_905_, lean_object* v_other_906_){
_start:
{
switch(lean_obj_tag(v_t_902_))
{
case 0:
{
lean_object* v_ver_907_; lean_object* v___x_908_; 
lean_dec(v_other_906_);
lean_dec(v_pr_905_);
lean_dec(v_nightly_904_);
v_ver_907_ = lean_ctor_get(v_t_902_, 1);
lean_inc_ref(v_ver_907_);
lean_dec_ref_known(v_t_902_, 2);
v___x_908_ = lean_apply_1(v_release_903_, v_ver_907_);
return v___x_908_;
}
case 1:
{
lean_object* v_date_909_; lean_object* v_rev_910_; lean_object* v___x_911_; 
lean_dec(v_other_906_);
lean_dec(v_pr_905_);
lean_dec(v_release_903_);
v_date_909_ = lean_ctor_get(v_t_902_, 1);
lean_inc_ref(v_date_909_);
v_rev_910_ = lean_ctor_get(v_t_902_, 2);
lean_inc(v_rev_910_);
lean_dec_ref_known(v_t_902_, 3);
v___x_911_ = lean_apply_2(v_nightly_904_, v_date_909_, v_rev_910_);
return v___x_911_;
}
case 2:
{
lean_object* v_n_912_; lean_object* v___x_913_; 
lean_dec(v_other_906_);
lean_dec(v_nightly_904_);
lean_dec(v_release_903_);
v_n_912_ = lean_ctor_get(v_t_902_, 1);
lean_inc(v_n_912_);
lean_dec_ref_known(v_t_902_, 2);
v___x_913_ = lean_apply_1(v_pr_905_, v_n_912_);
return v___x_913_;
}
default: 
{
lean_object* v_v_914_; lean_object* v___x_915_; 
lean_dec(v_pr_905_);
lean_dec(v_nightly_904_);
lean_dec(v_release_903_);
v_v_914_ = lean_ctor_get(v_t_902_, 1);
lean_inc_ref(v_v_914_);
lean_dec_ref_known(v_t_902_, 2);
v___x_915_ = lean_apply_1(v_other_906_, v_v_914_);
return v___x_915_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_release___override(lean_object* v_ver_917_){
_start:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_918_ = ((lean_object*)(l_Lake_ToolchainVer_release___override___closed__0));
v___x_919_ = l_Lake_StdVer_toString(v_ver_917_);
v___x_920_ = lean_string_append(v___x_918_, v___x_919_);
lean_dec_ref(v___x_919_);
v___x_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
lean_ctor_set(v___x_921_, 1, v_ver_917_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_nightly___override(lean_object* v_date_924_, lean_object* v_rev_925_){
_start:
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___y_930_; 
v___x_926_ = ((lean_object*)(l_Lake_ToolchainVer_nightly___override___closed__0));
v___x_927_ = l_Lake_Date_toString(v_date_924_);
v___x_928_ = lean_string_append(v___x_926_, v___x_927_);
lean_dec_ref(v___x_927_);
if (lean_obj_tag(v_rev_925_) == 0)
{
lean_object* v___x_933_; 
v___x_933_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___y_930_ = v___x_933_;
goto v___jp_929_;
}
else
{
lean_object* v_val_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v_val_934_ = lean_ctor_get(v_rev_925_, 0);
v___x_935_ = ((lean_object*)(l_Lake_ToolchainVer_nightly___override___closed__1));
v___x_936_ = l_Nat_reprFast(v_val_934_);
v___x_937_ = lean_string_append(v___x_935_, v___x_936_);
lean_dec_ref(v___x_936_);
v___y_930_ = v___x_937_;
goto v___jp_929_;
}
v___jp_929_:
{
lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_931_ = lean_string_append(v___x_928_, v___y_930_);
lean_dec_ref(v___y_930_);
v___x_932_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v_date_924_);
lean_ctor_set(v___x_932_, 2, v_rev_925_);
return v___x_932_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_pr___override(lean_object* v_n_939_){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_940_ = ((lean_object*)(l_Lake_ToolchainVer_pr___override___closed__0));
v___x_941_ = l_Nat_reprFast(v_n_939_);
v___x_942_ = lean_string_append(v___x_940_, v___x_941_);
lean_dec_ref(v___x_941_);
v___x_943_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
lean_ctor_set(v___x_943_, 1, v_n_939_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_other___override(lean_object* v_v_944_){
_start:
{
lean_object* v___x_945_; 
lean_inc_ref(v_v_944_);
v___x_945_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_945_, 0, v_v_944_);
lean_ctor_set(v___x_945_, 1, v_v_944_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_toString___override(lean_object* v_x_946_){
_start:
{
lean_object* v_toString_947_; 
v_toString_947_ = lean_ctor_get(v_x_946_, 0);
lean_inc_ref(v_toString_947_);
return v_toString_947_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_toString___override___boxed(lean_object* v_x_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_Lake_ToolchainVer_toString___override(v_x_948_);
lean_dec_ref(v_x_948_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(lean_object* v_x_956_, lean_object* v_x_957_){
_start:
{
if (lean_obj_tag(v_x_956_) == 0)
{
lean_object* v___x_958_; 
v___x_958_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__1));
return v___x_958_;
}
else
{
lean_object* v_val_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_970_; 
v_val_959_ = lean_ctor_get(v_x_956_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v_x_956_);
if (v_isSharedCheck_970_ == 0)
{
v___x_961_ = v_x_956_;
v_isShared_962_ = v_isSharedCheck_970_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_val_959_);
lean_dec(v_x_956_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_970_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_966_; 
v___x_963_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___closed__3));
v___x_964_ = l_Nat_reprFast(v_val_959_);
lean_dec(v_val_959_);
if (v_isShared_962_ == 0)
{
lean_ctor_set_tag(v___x_961_, 3);
lean_ctor_set(v___x_961_, 0, v___x_964_);
v___x_966_ = v___x_961_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_964_);
v___x_966_ = v_reuseFailAlloc_969_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_963_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
v___x_968_ = l_Repr_addAppParen(v___x_967_, v_x_957_);
return v___x_968_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0___boxed(lean_object* v_x_971_, lean_object* v_x_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(v_x_971_, v_x_972_);
lean_dec(v_x_972_);
return v_res_973_;
}
}
static lean_object* _init_l_Lake_instReprToolchainVer_repr___closed__3(void){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_980_ = lean_unsigned_to_nat(2u);
v___x_981_ = lean_nat_to_int(v___x_980_);
return v___x_981_;
}
}
static lean_object* _init_l_Lake_instReprToolchainVer_repr___closed__4(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_unsigned_to_nat(1u);
v___x_983_ = lean_nat_to_int(v___x_982_);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprToolchainVer_repr(lean_object* v_x_1002_, lean_object* v_prec_1003_){
_start:
{
switch(lean_obj_tag(v_x_1002_))
{
case 0:
{
lean_object* v_ver_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1023_; 
v_ver_1004_ = lean_ctor_get(v_x_1002_, 1);
v_isSharedCheck_1023_ = !lean_is_exclusive(v_x_1002_);
if (v_isSharedCheck_1023_ == 0)
{
lean_object* v_unused_1024_; 
v_unused_1024_ = lean_ctor_get(v_x_1002_, 0);
lean_dec(v_unused_1024_);
v___x_1006_ = v_x_1002_;
v_isShared_1007_ = v_isSharedCheck_1023_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_ver_1004_);
lean_dec(v_x_1002_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1023_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___y_1009_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1019_ = lean_unsigned_to_nat(1024u);
v___x_1020_ = lean_nat_dec_le(v___x_1019_, v_prec_1003_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1009_ = v___x_1021_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1009_ = v___x_1022_;
goto v___jp_1008_;
}
v___jp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1010_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__2));
v___x_1011_ = l_Lake_instReprStdVer_repr___redArg(v_ver_1004_);
if (v_isShared_1007_ == 0)
{
lean_ctor_set_tag(v___x_1006_, 5);
lean_ctor_set(v___x_1006_, 1, v___x_1011_);
lean_ctor_set(v___x_1006_, 0, v___x_1010_);
v___x_1013_ = v___x_1006_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1010_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1014_; uint8_t v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_inc(v___y_1009_);
v___x_1014_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___y_1009_);
lean_ctor_set(v___x_1014_, 1, v___x_1013_);
v___x_1015_ = 0;
v___x_1016_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1016_, 0, v___x_1014_);
lean_ctor_set_uint8(v___x_1016_, sizeof(void*)*1, v___x_1015_);
v___x_1017_ = l_Repr_addAppParen(v___x_1016_, v_prec_1003_);
return v___x_1017_;
}
}
}
}
case 1:
{
lean_object* v_date_1025_; lean_object* v_rev_1026_; lean_object* v___y_1028_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v_date_1025_ = lean_ctor_get(v_x_1002_, 1);
lean_inc_ref(v_date_1025_);
v_rev_1026_ = lean_ctor_get(v_x_1002_, 2);
lean_inc(v_rev_1026_);
lean_dec_ref_known(v_x_1002_, 3);
v___x_1041_ = lean_unsigned_to_nat(1024u);
v___x_1042_ = lean_nat_dec_le(v___x_1041_, v_prec_1003_);
if (v___x_1042_ == 0)
{
lean_object* v___x_1043_; 
v___x_1043_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1028_ = v___x_1043_;
goto v___jp_1027_;
}
else
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1028_ = v___x_1044_;
goto v___jp_1027_;
}
v___jp_1027_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1029_ = lean_box(1);
v___x_1030_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__7));
v___x_1031_ = lean_unsigned_to_nat(1024u);
v___x_1032_ = l_Lake_instReprDate_repr___redArg(v_date_1025_);
lean_dec_ref(v_date_1025_);
v___x_1033_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1030_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
v___x_1034_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
lean_ctor_set(v___x_1034_, 1, v___x_1029_);
v___x_1035_ = l_Option_repr___at___00Lake_instReprToolchainVer_repr_spec__0(v_rev_1026_, v___x_1031_);
v___x_1036_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1034_);
lean_ctor_set(v___x_1036_, 1, v___x_1035_);
lean_inc(v___y_1028_);
v___x_1037_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___y_1028_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
v___x_1038_ = 0;
v___x_1039_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1039_, 0, v___x_1037_);
lean_ctor_set_uint8(v___x_1039_, sizeof(void*)*1, v___x_1038_);
v___x_1040_ = l_Repr_addAppParen(v___x_1039_, v_prec_1003_);
return v___x_1040_;
}
}
case 2:
{
lean_object* v_n_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1065_; 
v_n_1045_ = lean_ctor_get(v_x_1002_, 1);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_x_1002_);
if (v_isSharedCheck_1065_ == 0)
{
lean_object* v_unused_1066_; 
v_unused_1066_ = lean_ctor_get(v_x_1002_, 0);
lean_dec(v_unused_1066_);
v___x_1047_ = v_x_1002_;
v_isShared_1048_ = v_isSharedCheck_1065_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_n_1045_);
lean_dec(v_x_1002_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1065_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___y_1050_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = lean_unsigned_to_nat(1024u);
v___x_1062_ = lean_nat_dec_le(v___x_1061_, v_prec_1003_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; 
v___x_1063_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1050_ = v___x_1063_;
goto v___jp_1049_;
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1050_ = v___x_1064_;
goto v___jp_1049_;
}
v___jp_1049_:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1055_; 
v___x_1051_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__10));
v___x_1052_ = l_Nat_reprFast(v_n_1045_);
lean_dec(v_n_1045_);
v___x_1053_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
if (v_isShared_1048_ == 0)
{
lean_ctor_set_tag(v___x_1047_, 5);
lean_ctor_set(v___x_1047_, 1, v___x_1053_);
lean_ctor_set(v___x_1047_, 0, v___x_1051_);
v___x_1055_ = v___x_1047_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1051_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v___x_1056_; uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
lean_inc(v___y_1050_);
v___x_1056_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___y_1050_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = 0;
v___x_1058_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*1, v___x_1057_);
v___x_1059_ = l_Repr_addAppParen(v___x_1058_, v_prec_1003_);
return v___x_1059_;
}
}
}
}
default: 
{
lean_object* v_v_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1087_; 
v_v_1067_ = lean_ctor_get(v_x_1002_, 1);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_x_1002_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; 
v_unused_1088_ = lean_ctor_get(v_x_1002_, 0);
lean_dec(v_unused_1088_);
v___x_1069_ = v_x_1002_;
v_isShared_1070_ = v_isSharedCheck_1087_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_v_1067_);
lean_dec(v_x_1002_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1087_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___y_1072_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = lean_unsigned_to_nat(1024u);
v___x_1084_ = lean_nat_dec_le(v___x_1083_, v_prec_1003_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; 
v___x_1085_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1072_ = v___x_1085_;
goto v___jp_1071_;
}
else
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1072_ = v___x_1086_;
goto v___jp_1071_;
}
v___jp_1071_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1077_; 
v___x_1073_ = ((lean_object*)(l_Lake_instReprToolchainVer_repr___closed__13));
v___x_1074_ = l_String_quote(v_v_1067_);
v___x_1075_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1074_);
if (v_isShared_1070_ == 0)
{
lean_ctor_set_tag(v___x_1069_, 5);
lean_ctor_set(v___x_1069_, 1, v___x_1075_);
lean_ctor_set(v___x_1069_, 0, v___x_1073_);
v___x_1077_ = v___x_1069_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v___x_1075_);
v___x_1077_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
lean_object* v___x_1078_; uint8_t v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
lean_inc(v___y_1072_);
v___x_1078_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1078_, 0, v___y_1072_);
lean_ctor_set(v___x_1078_, 1, v___x_1077_);
v___x_1079_ = 0;
v___x_1080_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1080_, 0, v___x_1078_);
lean_ctor_set_uint8(v___x_1080_, sizeof(void*)*1, v___x_1079_);
v___x_1081_ = l_Repr_addAppParen(v___x_1080_, v_prec_1003_);
return v___x_1081_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprToolchainVer_repr___boxed(lean_object* v_x_1089_, lean_object* v_prec_1090_){
_start:
{
lean_object* v_res_1091_; 
v_res_1091_ = l_Lake_instReprToolchainVer_repr(v_x_1089_, v_prec_1090_);
lean_dec(v_prec_1090_);
return v_res_1091_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqToolchainVer_decEq(lean_object* v_x_1094_, lean_object* v_x_1095_){
_start:
{
switch(lean_obj_tag(v_x_1094_))
{
case 0:
{
if (lean_obj_tag(v_x_1095_) == 0)
{
lean_object* v_ver_1096_; lean_object* v_ver_1097_; uint8_t v___x_1098_; 
v_ver_1096_ = lean_ctor_get(v_x_1094_, 1);
lean_inc_ref(v_ver_1096_);
lean_dec_ref_known(v_x_1094_, 2);
v_ver_1097_ = lean_ctor_get(v_x_1095_, 1);
lean_inc_ref(v_ver_1097_);
lean_dec_ref_known(v_x_1095_, 2);
v___x_1098_ = l_Lake_instDecidableEqStdVer_decEq(v_ver_1096_, v_ver_1097_);
lean_dec_ref(v_ver_1097_);
lean_dec_ref(v_ver_1096_);
return v___x_1098_;
}
else
{
uint8_t v___x_1099_; 
lean_dec_ref_known(v_x_1094_, 2);
lean_dec_ref(v_x_1095_);
v___x_1099_ = 0;
return v___x_1099_;
}
}
case 1:
{
if (lean_obj_tag(v_x_1095_) == 1)
{
lean_object* v_date_1100_; lean_object* v_rev_1101_; lean_object* v_date_1102_; lean_object* v_rev_1103_; uint8_t v___x_1104_; 
v_date_1100_ = lean_ctor_get(v_x_1094_, 1);
lean_inc_ref(v_date_1100_);
v_rev_1101_ = lean_ctor_get(v_x_1094_, 2);
lean_inc(v_rev_1101_);
lean_dec_ref_known(v_x_1094_, 3);
v_date_1102_ = lean_ctor_get(v_x_1095_, 1);
lean_inc_ref(v_date_1102_);
v_rev_1103_ = lean_ctor_get(v_x_1095_, 2);
lean_inc(v_rev_1103_);
lean_dec_ref_known(v_x_1095_, 3);
v___x_1104_ = l_Lake_instDecidableEqDate_decEq(v_date_1100_, v_date_1102_);
lean_dec_ref(v_date_1102_);
lean_dec_ref(v_date_1100_);
if (v___x_1104_ == 0)
{
lean_dec(v_rev_1103_);
lean_dec(v_rev_1101_);
return v___x_1104_;
}
else
{
lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1105_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_1106_ = l_Option_instDecidableEq___redArg(v___x_1105_, v_rev_1101_, v_rev_1103_);
return v___x_1106_;
}
}
else
{
uint8_t v___x_1107_; 
lean_dec_ref_known(v_x_1094_, 3);
lean_dec_ref(v_x_1095_);
v___x_1107_ = 0;
return v___x_1107_;
}
}
case 2:
{
if (lean_obj_tag(v_x_1095_) == 2)
{
lean_object* v_n_1108_; lean_object* v_n_1109_; uint8_t v___x_1110_; 
v_n_1108_ = lean_ctor_get(v_x_1094_, 1);
lean_inc(v_n_1108_);
lean_dec_ref_known(v_x_1094_, 2);
v_n_1109_ = lean_ctor_get(v_x_1095_, 1);
lean_inc(v_n_1109_);
lean_dec_ref_known(v_x_1095_, 2);
v___x_1110_ = lean_nat_dec_eq(v_n_1108_, v_n_1109_);
lean_dec(v_n_1109_);
lean_dec(v_n_1108_);
return v___x_1110_;
}
else
{
uint8_t v___x_1111_; 
lean_dec_ref_known(v_x_1094_, 2);
lean_dec_ref(v_x_1095_);
v___x_1111_ = 0;
return v___x_1111_;
}
}
default: 
{
if (lean_obj_tag(v_x_1095_) == 3)
{
lean_object* v_v_1112_; lean_object* v_v_1113_; uint8_t v___x_1114_; 
v_v_1112_ = lean_ctor_get(v_x_1094_, 1);
lean_inc_ref(v_v_1112_);
lean_dec_ref_known(v_x_1094_, 2);
v_v_1113_ = lean_ctor_get(v_x_1095_, 1);
lean_inc_ref(v_v_1113_);
lean_dec_ref_known(v_x_1095_, 2);
v___x_1114_ = lean_string_dec_eq(v_v_1112_, v_v_1113_);
lean_dec_ref(v_v_1113_);
lean_dec_ref(v_v_1112_);
return v___x_1114_;
}
else
{
uint8_t v___x_1115_; 
lean_dec_ref_known(v_x_1094_, 2);
lean_dec_ref(v_x_1095_);
v___x_1115_ = 0;
return v___x_1115_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqToolchainVer_decEq___boxed(lean_object* v_x_1116_, lean_object* v_x_1117_){
_start:
{
uint8_t v_res_1118_; lean_object* v_r_1119_; 
v_res_1118_ = l_Lake_instDecidableEqToolchainVer_decEq(v_x_1116_, v_x_1117_);
v_r_1119_ = lean_box(v_res_1118_);
return v_r_1119_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqToolchainVer(lean_object* v_x_1120_, lean_object* v_x_1121_){
_start:
{
uint8_t v___x_1122_; 
v___x_1122_ = l_Lake_instDecidableEqToolchainVer_decEq(v_x_1120_, v_x_1121_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqToolchainVer___boxed(lean_object* v_x_1123_, lean_object* v_x_1124_){
_start:
{
uint8_t v_res_1125_; lean_object* v_r_1126_; 
v_res_1125_ = l_Lake_instDecidableEqToolchainVer(v_x_1123_, v_x_1124_);
v_r_1126_ = lean_box(v_res_1125_);
return v_r_1126_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(lean_object* v_s_1130_){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; 
v___x_1131_ = lean_string_utf8_byte_size(v_s_1130_);
v___x_1132_ = lean_unsigned_to_nat(8u);
v___x_1133_ = lean_nat_dec_le(v___x_1132_, v___x_1131_);
if (v___x_1133_ == 0)
{
lean_object* v___x_1134_; 
lean_dec_ref(v_s_1130_);
v___x_1134_ = lean_box(0);
return v___x_1134_;
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1136_; uint8_t v___x_1137_; 
v___x_1135_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg___closed__0));
v___x_1136_ = lean_unsigned_to_nat(0u);
v___x_1137_ = lean_string_memcmp(v_s_1130_, v___x_1135_, v___x_1136_, v___x_1136_, v___x_1132_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; 
lean_dec_ref(v_s_1130_);
v___x_1138_ = lean_box(0);
return v___x_1138_;
}
else
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
lean_inc_ref(v_s_1130_);
v___x_1139_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1139_, 0, v_s_1130_);
lean_ctor_set(v___x_1139_, 1, v___x_1136_);
lean_ctor_set(v___x_1139_, 2, v___x_1131_);
v___x_1140_ = l_String_Slice_pos_x21(v___x_1139_, v___x_1132_);
lean_dec_ref_known(v___x_1139_, 3);
v___x_1141_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1141_, 0, v_s_1130_);
lean_ctor_set(v___x_1141_, 1, v___x_1140_);
lean_ctor_set(v___x_1141_, 2, v___x_1131_);
v___x_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
return v___x_1142_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0(lean_object* v_s_1143_, lean_object* v_pat_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(v_s_1143_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___boxed(lean_object* v_s_1146_, lean_object* v_pat_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0(v_s_1146_, v_pat_1147_);
lean_dec_ref(v_pat_1147_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(lean_object* v_s_1149_){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v___x_1150_ = lean_string_utf8_byte_size(v_s_1149_);
v___x_1151_ = lean_unsigned_to_nat(16u);
v___x_1152_ = lean_nat_dec_le(v___x_1151_, v___x_1150_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
lean_dec_ref(v_s_1149_);
v___x_1153_ = lean_box(0);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v___x_1154_ = ((lean_object*)(l_Lake_ToolchainVer_defaultOrigin___closed__0));
v___x_1155_ = lean_unsigned_to_nat(0u);
v___x_1156_ = lean_string_memcmp(v_s_1149_, v___x_1154_, v___x_1155_, v___x_1155_, v___x_1151_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; 
lean_dec_ref(v_s_1149_);
v___x_1157_ = lean_box(0);
return v___x_1157_;
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
lean_inc_ref(v_s_1149_);
v___x_1158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1158_, 0, v_s_1149_);
lean_ctor_set(v___x_1158_, 1, v___x_1155_);
lean_ctor_set(v___x_1158_, 2, v___x_1150_);
v___x_1159_ = l_String_Slice_pos_x21(v___x_1158_, v___x_1151_);
lean_dec_ref_known(v___x_1158_, 3);
v___x_1160_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1160_, 0, v_s_1149_);
lean_ctor_set(v___x_1160_, 1, v___x_1159_);
lean_ctor_set(v___x_1160_, 2, v___x_1150_);
v___x_1161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
return v___x_1161_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1(lean_object* v_s_1162_, lean_object* v_pat_1163_){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(v_s_1162_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___boxed(lean_object* v_s_1165_, lean_object* v_pat_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1(v_s_1165_, v_pat_1166_);
lean_dec_ref(v_pat_1166_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(lean_object* v_s_1169_){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; 
v___x_1170_ = lean_string_utf8_byte_size(v_s_1169_);
v___x_1171_ = lean_unsigned_to_nat(11u);
v___x_1172_ = lean_nat_dec_le(v___x_1171_, v___x_1170_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; 
lean_dec_ref(v_s_1169_);
v___x_1173_ = lean_box(0);
return v___x_1173_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1174_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg___closed__0));
v___x_1175_ = lean_unsigned_to_nat(0u);
v___x_1176_ = lean_string_memcmp(v_s_1169_, v___x_1174_, v___x_1175_, v___x_1175_, v___x_1171_);
if (v___x_1176_ == 0)
{
lean_object* v___x_1177_; 
lean_dec_ref(v_s_1169_);
v___x_1177_ = lean_box(0);
return v___x_1177_;
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
lean_inc_ref(v_s_1169_);
v___x_1178_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1178_, 0, v_s_1169_);
lean_ctor_set(v___x_1178_, 1, v___x_1175_);
lean_ctor_set(v___x_1178_, 2, v___x_1170_);
v___x_1179_ = l_String_Slice_pos_x21(v___x_1178_, v___x_1171_);
lean_dec_ref_known(v___x_1178_, 3);
v___x_1180_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1180_, 0, v_s_1169_);
lean_ctor_set(v___x_1180_, 1, v___x_1179_);
lean_ctor_set(v___x_1180_, 2, v___x_1170_);
v___x_1181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
return v___x_1181_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3(lean_object* v_s_1182_, lean_object* v_pat_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(v_s_1182_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___boxed(lean_object* v_s_1185_, lean_object* v_pat_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3(v_s_1185_, v_pat_1186_);
lean_dec_ref(v_pat_1186_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(lean_object* v___x_1188_, lean_object* v_ver_1189_, lean_object* v_a_1190_, lean_object* v_b_1191_){
_start:
{
uint8_t v_decide_1192_; 
v_decide_1192_ = lean_nat_dec_eq(v_a_1190_, v___x_1188_);
if (v_decide_1192_ == 0)
{
uint32_t v___x_1193_; uint32_t v___x_1194_; uint8_t v___x_1195_; 
v___x_1193_ = lean_string_utf8_get_fast(v_ver_1189_, v_a_1190_);
v___x_1194_ = 58;
v___x_1195_ = lean_uint32_dec_eq(v___x_1193_, v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1196_ = lean_box(0);
v___x_1197_ = lean_string_utf8_next_fast(v_ver_1189_, v_a_1190_);
lean_dec(v_a_1190_);
v_a_1190_ = v___x_1197_;
v_b_1191_ = v___x_1196_;
goto _start;
}
else
{
lean_object* v___x_1199_; 
v___x_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1199_, 0, v_a_1190_);
return v___x_1199_;
}
}
else
{
lean_dec(v_a_1190_);
lean_inc(v_b_1191_);
return v_b_1191_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg___boxed(lean_object* v___x_1200_, lean_object* v_ver_1201_, lean_object* v_a_1202_, lean_object* v_b_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(v___x_1200_, v_ver_1201_, v_a_1202_, v_b_1203_);
lean_dec(v_b_1203_);
lean_dec_ref(v_ver_1201_);
lean_dec(v___x_1200_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(lean_object* v___x_1205_, lean_object* v_rest_1206_, lean_object* v_a_1207_, lean_object* v_b_1208_){
_start:
{
uint8_t v_decide_1209_; 
v_decide_1209_ = lean_nat_dec_eq(v_a_1207_, v___x_1205_);
if (v_decide_1209_ == 0)
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1210_ = lean_string_utf8_next_fast(v_rest_1206_, v_a_1207_);
lean_dec(v_a_1207_);
v___x_1211_ = lean_unsigned_to_nat(1u);
v___x_1212_ = lean_nat_add(v_b_1208_, v___x_1211_);
lean_dec(v_b_1208_);
v_a_1207_ = v___x_1210_;
v_b_1208_ = v___x_1212_;
goto _start;
}
else
{
lean_dec(v_a_1207_);
return v_b_1208_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg___boxed(lean_object* v___x_1214_, lean_object* v_rest_1215_, lean_object* v_a_1216_, lean_object* v_b_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(v___x_1214_, v_rest_1215_, v_a_1216_, v_b_1217_);
lean_dec_ref(v_rest_1215_);
lean_dec(v___x_1214_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofString(lean_object* v_ver_1221_){
_start:
{
lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; uint8_t v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; uint8_t v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; uint8_t v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1268_; lean_object* v___y_1269_; uint8_t v___y_1270_; lean_object* v___y_1271_; lean_object* v_fst_1318_; lean_object* v_snd_1319_; lean_object* v___y_1341_; lean_object* v_searcher_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v_searcher_1349_ = lean_unsigned_to_nat(0u);
v___x_1350_ = lean_string_utf8_byte_size(v_ver_1221_);
v___x_1351_ = lean_box(0);
v___x_1352_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(v___x_1350_, v_ver_1221_, v_searcher_1349_, v___x_1351_);
if (lean_obj_tag(v___x_1352_) == 0)
{
v___y_1341_ = v___x_1350_;
goto v___jp_1340_;
}
else
{
lean_object* v_val_1353_; 
v_val_1353_ = lean_ctor_get(v___x_1352_, 0);
lean_inc(v_val_1353_);
lean_dec_ref_known(v___x_1352_, 1);
v___y_1341_ = v_val_1353_;
goto v___jp_1340_;
}
v___jp_1222_:
{
if (v___y_1226_ == 0)
{
lean_object* v___x_1228_; 
v___x_1228_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__1___redArg(v___y_1227_);
if (lean_obj_tag(v___x_1228_) == 1)
{
lean_object* v_val_1229_; lean_object* v_startInclusive_1230_; lean_object* v_endExclusive_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v_val_1229_ = lean_ctor_get(v___x_1228_, 0);
lean_inc(v_val_1229_);
lean_dec_ref_known(v___x_1228_, 1);
v_startInclusive_1230_ = lean_ctor_get(v_val_1229_, 1);
v_endExclusive_1231_ = lean_ctor_get(v_val_1229_, 2);
v___x_1232_ = lean_nat_sub(v_endExclusive_1231_, v_startInclusive_1230_);
v___x_1233_ = lean_nat_dec_eq(v___x_1232_, v___y_1225_);
lean_dec(v___x_1232_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; 
v___x_1234_ = ((lean_object*)(l_Lake_ToolchainVer_ofString___closed__0));
v___x_1235_ = lean_unsigned_to_nat(8u);
v___x_1236_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1234_);
lean_ctor_set(v___x_1236_, 1, v___y_1225_);
lean_ctor_set(v___x_1236_, 2, v___x_1235_);
v___x_1237_ = l_String_Slice_beq(v_val_1229_, v___x_1236_);
lean_dec_ref_known(v___x_1236_, 3);
lean_dec(v_val_1229_);
if (v___x_1237_ == 0)
{
lean_object* v___x_1238_; 
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_inc_ref(v_ver_1221_);
v___x_1238_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_ver_1221_);
lean_ctor_set(v___x_1238_, 1, v_ver_1221_);
return v___x_1238_;
}
else
{
lean_object* v___x_1239_; 
lean_dec_ref(v_ver_1221_);
v___x_1239_ = l_Lake_ToolchainVer_nightly___override(v___y_1224_, v___y_1223_);
return v___x_1239_;
}
}
else
{
lean_object* v___x_1240_; 
lean_dec(v_val_1229_);
lean_dec(v___y_1225_);
lean_dec_ref(v_ver_1221_);
v___x_1240_ = l_Lake_ToolchainVer_nightly___override(v___y_1224_, v___y_1223_);
return v___x_1240_;
}
}
else
{
lean_object* v___x_1241_; 
lean_dec(v___x_1228_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_inc_ref(v_ver_1221_);
v___x_1241_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1241_, 0, v_ver_1221_);
lean_ctor_set(v___x_1241_, 1, v_ver_1221_);
return v___x_1241_;
}
}
else
{
lean_object* v___x_1242_; 
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1225_);
lean_dec_ref(v_ver_1221_);
v___x_1242_ = l_Lake_ToolchainVer_nightly___override(v___y_1224_, v___y_1223_);
return v___x_1242_;
}
}
v___jp_1243_:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; uint8_t v___x_1255_; 
lean_dec_ref(v___y_1247_);
v___x_1253_ = lean_unsigned_to_nat(0u);
lean_inc(v___y_1249_);
v___x_1254_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(v___y_1244_, v___y_1248_, v___x_1253_, v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1244_);
v___x_1255_ = lean_nat_dec_le(v___x_1254_, v___y_1246_);
lean_dec(v___y_1246_);
lean_dec(v___x_1254_);
if (v___x_1255_ == 0)
{
if (lean_obj_tag(v___y_1252_) == 0)
{
lean_object* v___x_1256_; 
lean_dec_ref(v___y_1251_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1245_);
lean_inc_ref(v_ver_1221_);
v___x_1256_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1256_, 0, v_ver_1221_);
lean_ctor_set(v___x_1256_, 1, v_ver_1221_);
return v___x_1256_;
}
else
{
v___y_1223_ = v___y_1252_;
v___y_1224_ = v___y_1245_;
v___y_1225_ = v___y_1249_;
v___y_1226_ = v___y_1250_;
v___y_1227_ = v___y_1251_;
goto v___jp_1222_;
}
}
else
{
v___y_1223_ = v___y_1252_;
v___y_1224_ = v___y_1245_;
v___y_1225_ = v___y_1249_;
v___y_1226_ = v___y_1250_;
v___y_1227_ = v___y_1251_;
goto v___jp_1222_;
}
}
v___jp_1257_:
{
lean_object* v___x_1266_; 
v___x_1266_ = lean_box(0);
v___y_1244_ = v___y_1258_;
v___y_1245_ = v___y_1259_;
v___y_1246_ = v___y_1261_;
v___y_1247_ = v___y_1260_;
v___y_1248_ = v___y_1262_;
v___y_1249_ = v___y_1263_;
v___y_1250_ = v___y_1264_;
v___y_1251_ = v___y_1265_;
v___y_1252_ = v___x_1266_;
goto v___jp_1243_;
}
v___jp_1267_:
{
lean_object* v___x_1272_; 
lean_inc_ref(v___y_1268_);
v___x_1272_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__0___redArg(v___y_1268_);
if (lean_obj_tag(v___x_1272_) == 1)
{
lean_object* v_val_1273_; lean_object* v_rest_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
lean_dec_ref(v___y_1268_);
v_val_1273_ = lean_ctor_get(v___x_1272_, 0);
lean_inc(v_val_1273_);
lean_dec_ref_known(v___x_1272_, 1);
v_rest_1274_ = l_String_Slice_toString(v_val_1273_);
lean_dec(v_val_1273_);
v___x_1275_ = lean_unsigned_to_nat(10u);
v___x_1276_ = lean_string_utf8_byte_size(v_rest_1274_);
lean_inc_n(v___y_1269_, 3);
lean_inc_ref_n(v_rest_1274_, 2);
v___x_1277_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1277_, 0, v_rest_1274_);
lean_ctor_set(v___x_1277_, 1, v___y_1269_);
lean_ctor_set(v___x_1277_, 2, v___x_1276_);
v___x_1278_ = l_String_Slice_Pos_nextn(v___x_1277_, v___y_1269_, v___x_1275_);
lean_inc(v___x_1278_);
v___x_1279_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1279_, 0, v_rest_1274_);
lean_ctor_set(v___x_1279_, 1, v___y_1269_);
lean_ctor_set(v___x_1279_, 2, v___x_1278_);
v___x_1280_ = l_String_Slice_toString(v___x_1279_);
lean_dec_ref_known(v___x_1279_, 3);
v___x_1281_ = l_Lake_Date_ofString_x3f(v___x_1280_);
if (lean_obj_tag(v___x_1281_) == 1)
{
lean_object* v_val_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; uint8_t v___x_1285_; 
v_val_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_val_1282_);
lean_dec_ref_known(v___x_1281_, 1);
v___x_1283_ = lean_unsigned_to_nat(4u);
v___x_1284_ = lean_nat_sub(v___x_1276_, v___x_1278_);
v___x_1285_ = lean_nat_dec_le(v___x_1283_, v___x_1284_);
lean_dec(v___x_1284_);
if (v___x_1285_ == 0)
{
lean_dec(v___x_1278_);
v___y_1258_ = v___x_1276_;
v___y_1259_ = v_val_1282_;
v___y_1260_ = v___x_1277_;
v___y_1261_ = v___x_1275_;
v___y_1262_ = v_rest_1274_;
v___y_1263_ = v___y_1269_;
v___y_1264_ = v___y_1270_;
v___y_1265_ = v___y_1271_;
goto v___jp_1257_;
}
else
{
lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1286_ = ((lean_object*)(l_Lake_ToolchainVer_nightly___override___closed__1));
v___x_1287_ = lean_string_memcmp(v_rest_1274_, v___x_1286_, v___x_1278_, v___y_1269_, v___x_1283_);
if (v___x_1287_ == 0)
{
lean_dec(v___x_1278_);
v___y_1258_ = v___x_1276_;
v___y_1259_ = v_val_1282_;
v___y_1260_ = v___x_1277_;
v___y_1261_ = v___x_1275_;
v___y_1262_ = v_rest_1274_;
v___y_1263_ = v___y_1269_;
v___y_1264_ = v___y_1270_;
v___y_1265_ = v___y_1271_;
goto v___jp_1257_;
}
else
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
lean_inc(v___x_1278_);
lean_inc_ref_n(v_rest_1274_, 2);
v___x_1288_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1288_, 0, v_rest_1274_);
lean_ctor_set(v___x_1288_, 1, v___x_1278_);
lean_ctor_set(v___x_1288_, 2, v___x_1276_);
v___x_1289_ = l_String_Slice_pos_x21(v___x_1288_, v___x_1283_);
lean_dec_ref_known(v___x_1288_, 3);
v___x_1290_ = lean_nat_add(v___x_1278_, v___x_1289_);
lean_dec(v___x_1289_);
lean_dec(v___x_1278_);
v___x_1291_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1291_, 0, v_rest_1274_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
lean_ctor_set(v___x_1291_, 2, v___x_1276_);
v___x_1292_ = l_String_Slice_toString(v___x_1291_);
lean_dec_ref_known(v___x_1291_, 3);
v___x_1293_ = lean_string_utf8_byte_size(v___x_1292_);
lean_inc(v___y_1269_);
v___x_1294_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1292_);
lean_ctor_set(v___x_1294_, 1, v___y_1269_);
lean_ctor_set(v___x_1294_, 2, v___x_1293_);
v___x_1295_ = lean_string_slice_to_nat(v___x_1294_);
v___y_1244_ = v___x_1276_;
v___y_1245_ = v_val_1282_;
v___y_1246_ = v___x_1275_;
v___y_1247_ = v___x_1277_;
v___y_1248_ = v_rest_1274_;
v___y_1249_ = v___y_1269_;
v___y_1250_ = v___y_1270_;
v___y_1251_ = v___y_1271_;
v___y_1252_ = v___x_1295_;
goto v___jp_1243_;
}
}
}
else
{
lean_object* v___x_1296_; 
lean_dec(v___x_1281_);
lean_dec(v___x_1278_);
lean_dec_ref_known(v___x_1277_, 3);
lean_dec_ref(v_rest_1274_);
lean_dec_ref(v___y_1271_);
lean_dec(v___y_1269_);
lean_inc_ref(v_ver_1221_);
v___x_1296_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1296_, 0, v_ver_1221_);
lean_ctor_set(v___x_1296_, 1, v_ver_1221_);
return v___x_1296_;
}
}
else
{
lean_object* v___x_1297_; 
lean_dec(v___x_1272_);
lean_dec(v___y_1269_);
v___x_1297_ = l_String_dropPrefix_x3f___at___00Lake_ToolchainVer_ofString_spec__3___redArg(v___y_1268_);
if (lean_obj_tag(v___x_1297_) == 1)
{
lean_object* v_val_1298_; lean_object* v___x_1299_; 
v_val_1298_ = lean_ctor_get(v___x_1297_, 0);
lean_inc(v_val_1298_);
lean_dec_ref_known(v___x_1297_, 1);
v___x_1299_ = lean_string_slice_to_nat(v_val_1298_);
if (lean_obj_tag(v___x_1299_) == 1)
{
if (v___y_1270_ == 0)
{
lean_object* v_val_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; 
v_val_1300_ = lean_ctor_get(v___x_1299_, 0);
lean_inc(v_val_1300_);
lean_dec_ref_known(v___x_1299_, 1);
v___x_1301_ = ((lean_object*)(l_Lake_ToolchainVer_prOrigin___closed__0));
v___x_1302_ = lean_string_dec_eq(v___y_1271_, v___x_1301_);
lean_dec_ref(v___y_1271_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; 
lean_dec(v_val_1300_);
lean_inc_ref(v_ver_1221_);
v___x_1303_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1303_, 0, v_ver_1221_);
lean_ctor_set(v___x_1303_, 1, v_ver_1221_);
return v___x_1303_;
}
else
{
lean_object* v___x_1304_; 
lean_dec_ref(v_ver_1221_);
v___x_1304_ = l_Lake_ToolchainVer_pr___override(v_val_1300_);
return v___x_1304_;
}
}
else
{
lean_object* v_val_1305_; lean_object* v___x_1306_; 
lean_dec_ref(v___y_1271_);
lean_dec_ref(v_ver_1221_);
v_val_1305_ = lean_ctor_get(v___x_1299_, 0);
lean_inc(v_val_1305_);
lean_dec_ref_known(v___x_1299_, 1);
v___x_1306_ = l_Lake_ToolchainVer_pr___override(v_val_1305_);
return v___x_1306_;
}
}
else
{
lean_object* v___x_1307_; 
lean_dec(v___x_1299_);
lean_dec_ref(v___y_1271_);
lean_inc_ref(v_ver_1221_);
v___x_1307_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1307_, 0, v_ver_1221_);
lean_ctor_set(v___x_1307_, 1, v_ver_1221_);
return v___x_1307_;
}
}
else
{
lean_object* v___x_1308_; 
lean_dec(v___x_1297_);
lean_inc_ref(v_ver_1221_);
v___x_1308_ = l_Lake_StdVer_parse(v_ver_1221_);
if (lean_obj_tag(v___x_1308_) == 1)
{
if (v___y_1270_ == 0)
{
lean_object* v_a_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v_a_1309_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_a_1309_);
lean_dec_ref_known(v___x_1308_, 1);
v___x_1310_ = ((lean_object*)(l_Lake_ToolchainVer_defaultOrigin___closed__0));
v___x_1311_ = lean_string_dec_eq(v___y_1271_, v___x_1310_);
lean_dec_ref(v___y_1271_);
if (v___x_1311_ == 0)
{
lean_object* v___x_1312_; 
lean_dec(v_a_1309_);
lean_inc_ref(v_ver_1221_);
v___x_1312_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1312_, 0, v_ver_1221_);
lean_ctor_set(v___x_1312_, 1, v_ver_1221_);
return v___x_1312_;
}
else
{
lean_object* v___x_1313_; 
lean_dec_ref(v_ver_1221_);
v___x_1313_ = l_Lake_ToolchainVer_release___override(v_a_1309_);
return v___x_1313_;
}
}
else
{
lean_object* v_a_1314_; lean_object* v___x_1315_; 
lean_dec_ref(v___y_1271_);
lean_dec_ref(v_ver_1221_);
v_a_1314_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_a_1314_);
lean_dec_ref_known(v___x_1308_, 1);
v___x_1315_ = l_Lake_ToolchainVer_release___override(v_a_1314_);
return v___x_1315_;
}
}
else
{
lean_object* v___x_1316_; 
lean_dec_ref(v___x_1308_);
lean_dec_ref(v___y_1271_);
lean_inc_ref(v_ver_1221_);
v___x_1316_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1316_, 0, v_ver_1221_);
lean_ctor_set(v___x_1316_, 1, v_ver_1221_);
return v___x_1316_;
}
}
}
}
v___jp_1317_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; uint8_t v_noOrigin_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v___x_1325_; 
v___x_1320_ = lean_string_utf8_byte_size(v_fst_1318_);
v___x_1321_ = lean_unsigned_to_nat(0u);
v_noOrigin_1322_ = lean_nat_dec_eq(v___x_1320_, v___x_1321_);
v___x_1323_ = lean_string_utf8_byte_size(v_snd_1319_);
v___x_1324_ = lean_unsigned_to_nat(1u);
v___x_1325_ = lean_nat_dec_le(v___x_1324_, v___x_1323_);
if (v___x_1325_ == 0)
{
v___y_1268_ = v_snd_1319_;
v___y_1269_ = v___x_1321_;
v___y_1270_ = v_noOrigin_1322_;
v___y_1271_ = v_fst_1318_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1326_; uint8_t v___x_1327_; 
v___x_1326_ = ((lean_object*)(l_Lake_ToolchainVer_ofString___closed__1));
v___x_1327_ = lean_string_memcmp(v_snd_1319_, v___x_1326_, v___x_1321_, v___x_1321_, v___x_1324_);
if (v___x_1327_ == 0)
{
v___y_1268_ = v_snd_1319_;
v___y_1269_ = v___x_1321_;
v___y_1270_ = v_noOrigin_1322_;
v___y_1271_ = v_fst_1318_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
lean_inc_ref(v_snd_1319_);
v___x_1328_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1328_, 0, v_snd_1319_);
lean_ctor_set(v___x_1328_, 1, v___x_1321_);
lean_ctor_set(v___x_1328_, 2, v___x_1323_);
v___x_1329_ = l_String_Slice_Pos_nextn(v___x_1328_, v___x_1321_, v___x_1324_);
lean_dec_ref_known(v___x_1328_, 3);
v___x_1330_ = lean_string_utf8_extract_fast(v_snd_1319_, v___x_1329_, v___x_1323_);
lean_dec(v___x_1329_);
lean_dec_ref(v_snd_1319_);
v___x_1331_ = l_Lake_StdVer_parse(v___x_1330_);
if (lean_obj_tag(v___x_1331_) == 1)
{
if (v_noOrigin_1322_ == 0)
{
lean_object* v_a_1332_; lean_object* v___x_1333_; uint8_t v___x_1334_; 
v_a_1332_ = lean_ctor_get(v___x_1331_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v___x_1331_, 1);
v___x_1333_ = ((lean_object*)(l_Lake_ToolchainVer_defaultOrigin___closed__0));
v___x_1334_ = lean_string_dec_eq(v_fst_1318_, v___x_1333_);
lean_dec_ref(v_fst_1318_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; 
lean_dec(v_a_1332_);
lean_inc_ref(v_ver_1221_);
v___x_1335_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1335_, 0, v_ver_1221_);
lean_ctor_set(v___x_1335_, 1, v_ver_1221_);
return v___x_1335_;
}
else
{
lean_object* v___x_1336_; 
lean_dec_ref(v_ver_1221_);
v___x_1336_ = l_Lake_ToolchainVer_release___override(v_a_1332_);
return v___x_1336_;
}
}
else
{
lean_object* v_a_1337_; lean_object* v___x_1338_; 
lean_dec_ref(v_fst_1318_);
lean_dec_ref(v_ver_1221_);
v_a_1337_ = lean_ctor_get(v___x_1331_, 0);
lean_inc(v_a_1337_);
lean_dec_ref_known(v___x_1331_, 1);
v___x_1338_ = l_Lake_ToolchainVer_release___override(v_a_1337_);
return v___x_1338_;
}
}
else
{
lean_object* v___x_1339_; 
lean_dec_ref(v___x_1331_);
lean_dec_ref(v_fst_1318_);
lean_inc_ref(v_ver_1221_);
v___x_1339_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1339_, 0, v_ver_1221_);
lean_ctor_set(v___x_1339_, 1, v_ver_1221_);
return v___x_1339_;
}
}
}
}
v___jp_1340_:
{
lean_object* v___x_1342_; uint8_t v_decide_1343_; 
v___x_1342_ = lean_string_utf8_byte_size(v_ver_1221_);
v_decide_1343_ = lean_nat_dec_eq(v___y_1341_, v___x_1342_);
if (v_decide_1343_ == 0)
{
lean_object* v_pos_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v_pos_1344_ = lean_string_utf8_next_fast(v_ver_1221_, v___y_1341_);
v___x_1345_ = lean_unsigned_to_nat(0u);
v___x_1346_ = lean_string_utf8_extract_fast(v_ver_1221_, v___x_1345_, v___y_1341_);
lean_dec(v___y_1341_);
v___x_1347_ = lean_string_utf8_extract_fast(v_ver_1221_, v_pos_1344_, v___x_1342_);
v_fst_1318_ = v___x_1346_;
v_snd_1319_ = v___x_1347_;
goto v___jp_1317_;
}
else
{
lean_object* v___x_1348_; 
lean_dec(v___y_1341_);
v___x_1348_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
lean_inc_ref(v_ver_1221_);
v_fst_1318_ = v___x_1348_;
v_snd_1319_ = v_ver_1221_;
goto v___jp_1317_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2(lean_object* v___x_1354_, lean_object* v___x_1355_, lean_object* v_rest_1356_, lean_object* v_inst_1357_, lean_object* v_R_1358_, lean_object* v_a_1359_, lean_object* v_b_1360_, lean_object* v_c_1361_){
_start:
{
lean_object* v___x_1362_; 
v___x_1362_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___redArg(v___x_1354_, v_rest_1356_, v_a_1359_, v_b_1360_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2___boxed(lean_object* v___x_1363_, lean_object* v___x_1364_, lean_object* v_rest_1365_, lean_object* v_inst_1366_, lean_object* v_R_1367_, lean_object* v_a_1368_, lean_object* v_b_1369_, lean_object* v_c_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__2(v___x_1363_, v___x_1364_, v_rest_1365_, v_inst_1366_, v_R_1367_, v_a_1368_, v_b_1369_, v_c_1370_);
lean_dec_ref(v_rest_1365_);
lean_dec_ref(v___x_1364_);
lean_dec(v___x_1363_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4(lean_object* v___x_1372_, lean_object* v___x_1373_, lean_object* v_ver_1374_, lean_object* v_inst_1375_, lean_object* v_R_1376_, lean_object* v_a_1377_, lean_object* v_b_1378_, lean_object* v_c_1379_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___redArg(v___x_1372_, v_ver_1374_, v_a_1377_, v_b_1378_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4___boxed(lean_object* v___x_1381_, lean_object* v___x_1382_, lean_object* v_ver_1383_, lean_object* v_inst_1384_, lean_object* v_R_1385_, lean_object* v_a_1386_, lean_object* v_b_1387_, lean_object* v_c_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ToolchainVer_ofString_spec__4(v___x_1381_, v___x_1382_, v_ver_1383_, v_inst_1384_, v_R_1385_, v_a_1386_, v_b_1387_, v_c_1388_);
lean_dec(v_b_1387_);
lean_dec_ref(v_ver_1383_);
lean_dec_ref(v___x_1382_);
lean_dec(v___x_1381_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofFile_x3f(lean_object* v_toolchainFile_1390_){
_start:
{
lean_object* v___x_1392_; 
v___x_1392_ = l_IO_FS_readFile(v_toolchainFile_1390_);
if (lean_obj_tag(v___x_1392_) == 0)
{
lean_object* v_a_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1410_; 
v_a_1393_ = lean_ctor_get(v___x_1392_, 0);
v_isSharedCheck_1410_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1395_ = v___x_1392_;
v_isShared_1396_ = v_isSharedCheck_1410_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_a_1393_);
lean_dec(v___x_1392_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1410_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v_str_1401_; lean_object* v_startInclusive_1402_; lean_object* v_endExclusive_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1408_; 
v___x_1397_ = lean_unsigned_to_nat(0u);
v___x_1398_ = lean_string_utf8_byte_size(v_a_1393_);
v___x_1399_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1399_, 0, v_a_1393_);
lean_ctor_set(v___x_1399_, 1, v___x_1397_);
lean_ctor_set(v___x_1399_, 2, v___x_1398_);
v___x_1400_ = l_String_Slice_trimAscii(v___x_1399_);
v_str_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc_ref(v_str_1401_);
v_startInclusive_1402_ = lean_ctor_get(v___x_1400_, 1);
lean_inc(v_startInclusive_1402_);
v_endExclusive_1403_ = lean_ctor_get(v___x_1400_, 2);
lean_inc(v_endExclusive_1403_);
lean_dec_ref(v___x_1400_);
v___x_1404_ = lean_string_utf8_extract_fast(v_str_1401_, v_startInclusive_1402_, v_endExclusive_1403_);
lean_dec(v_endExclusive_1403_);
lean_dec(v_startInclusive_1402_);
lean_dec_ref(v_str_1401_);
v___x_1405_ = l_Lake_ToolchainVer_ofString(v___x_1404_);
v___x_1406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 0, v___x_1406_);
v___x_1408_ = v___x_1395_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1406_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
else
{
lean_object* v_a_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1422_; 
v_a_1411_ = lean_ctor_get(v___x_1392_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1413_ = v___x_1392_;
v_isShared_1414_ = v_isSharedCheck_1422_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_a_1411_);
lean_dec(v___x_1392_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1422_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
if (lean_obj_tag(v_a_1411_) == 11)
{
lean_object* v___x_1415_; lean_object* v___x_1417_; 
lean_dec_ref_known(v_a_1411_, 2);
v___x_1415_ = lean_box(0);
if (v_isShared_1414_ == 0)
{
lean_ctor_set_tag(v___x_1413_, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1415_);
v___x_1417_ = v___x_1413_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1415_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
else
{
lean_object* v___x_1420_; 
if (v_isShared_1414_ == 0)
{
v___x_1420_ = v___x_1413_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_a_1411_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofFile_x3f___boxed(lean_object* v_toolchainFile_1423_, lean_object* v_a_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l_Lake_ToolchainVer_ofFile_x3f(v_toolchainFile_1423_);
lean_dec_ref(v_toolchainFile_1423_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofDir_x3f(lean_object* v_dir_1426_){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1428_ = ((lean_object*)(l_Lake_toolchainFileName___closed__0));
v___x_1429_ = l_System_FilePath_join(v_dir_1426_, v___x_1428_);
v___x_1430_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_1429_);
lean_dec_ref(v___x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ofDir_x3f___boxed(lean_object* v_dir_1431_, lean_object* v_a_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l_Lake_ToolchainVer_ofDir_x3f(v_dir_1431_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0(lean_object* v_x_1436_){
_start:
{
lean_object* v_toString_1437_; lean_object* v___x_1438_; 
v_toString_1437_ = lean_ctor_get(v_x_1436_, 0);
lean_inc_ref(v_toString_1437_);
v___x_1438_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1438_, 0, v_toString_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instToJson___lam__0___boxed(lean_object* v_x_1439_){
_start:
{
lean_object* v_res_1440_; 
v_res_1440_ = l_Lake_ToolchainVer_instToJson___lam__0(v_x_1439_);
lean_dec_ref(v_x_1439_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_instFromJson___lam__0(lean_object* v_x_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = l_Lean_Json_getStr_x3f(v_x_1443_);
if (lean_obj_tag(v___x_1444_) == 0)
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
v_a_1445_ = lean_ctor_get(v___x_1444_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1444_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1444_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_a_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
else
{
lean_object* v_a_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1461_; 
v_a_1453_ = lean_ctor_get(v___x_1444_, 0);
v_isSharedCheck_1461_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1455_ = v___x_1444_;
v_isShared_1456_ = v_isSharedCheck_1461_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_a_1453_);
lean_dec(v___x_1444_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1461_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1457_; lean_object* v___x_1459_; 
v___x_1457_ = l_Lake_ToolchainVer_ofString(v_a_1453_);
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 0, v___x_1457_);
v___x_1459_ = v___x_1455_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___x_1457_);
v___x_1459_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
return v___x_1459_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_blt(lean_object* v_a_1464_, lean_object* v_b_1465_){
_start:
{
switch(lean_obj_tag(v_a_1464_))
{
case 0:
{
if (lean_obj_tag(v_b_1465_) == 0)
{
lean_object* v_ver_1466_; lean_object* v_ver_1467_; uint8_t v___x_1468_; 
v_ver_1466_ = lean_ctor_get(v_a_1464_, 1);
v_ver_1467_ = lean_ctor_get(v_b_1465_, 1);
v___x_1468_ = l_Lake_StdVer_compare(v_ver_1466_, v_ver_1467_);
if (v___x_1468_ == 0)
{
uint8_t v___x_1469_; 
v___x_1469_ = 1;
return v___x_1469_;
}
else
{
uint8_t v___x_1470_; 
v___x_1470_ = 0;
return v___x_1470_;
}
}
else
{
uint8_t v___x_1471_; 
v___x_1471_ = 0;
return v___x_1471_;
}
}
case 1:
{
if (lean_obj_tag(v_b_1465_) == 1)
{
lean_object* v_date_1472_; lean_object* v_rev_1473_; lean_object* v_date_1474_; lean_object* v_rev_1475_; lean_object* v___y_1477_; uint8_t v___x_1486_; 
v_date_1472_ = lean_ctor_get(v_a_1464_, 1);
v_rev_1473_ = lean_ctor_get(v_a_1464_, 2);
v_date_1474_ = lean_ctor_get(v_b_1465_, 1);
v_rev_1475_ = lean_ctor_get(v_b_1465_, 2);
v___x_1486_ = l_Lake_instOrdDate_ord(v_date_1472_, v_date_1474_);
if (v___x_1486_ == 0)
{
uint8_t v___x_1487_; 
v___x_1487_ = 1;
return v___x_1487_;
}
else
{
goto v___jp_1482_;
}
v___jp_1476_:
{
if (lean_obj_tag(v_rev_1475_) == 0)
{
lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___x_1478_ = lean_unsigned_to_nat(0u);
v___x_1479_ = lean_nat_dec_lt(v___y_1477_, v___x_1478_);
return v___x_1479_;
}
else
{
lean_object* v_val_1480_; uint8_t v___x_1481_; 
v_val_1480_ = lean_ctor_get(v_rev_1475_, 0);
v___x_1481_ = lean_nat_dec_lt(v___y_1477_, v_val_1480_);
return v___x_1481_;
}
}
v___jp_1482_:
{
uint8_t v___x_1483_; 
v___x_1483_ = l_Lake_instDecidableEqDate_decEq(v_date_1472_, v_date_1474_);
if (v___x_1483_ == 0)
{
return v___x_1483_;
}
else
{
if (lean_obj_tag(v_rev_1473_) == 0)
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_unsigned_to_nat(0u);
v___y_1477_ = v___x_1484_;
goto v___jp_1476_;
}
else
{
lean_object* v_val_1485_; 
v_val_1485_ = lean_ctor_get(v_rev_1473_, 0);
v___y_1477_ = v_val_1485_;
goto v___jp_1476_;
}
}
}
}
else
{
uint8_t v___x_1488_; 
v___x_1488_ = 0;
return v___x_1488_;
}
}
default: 
{
uint8_t v___x_1489_; 
v___x_1489_ = 0;
return v___x_1489_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_blt___boxed(lean_object* v_a_1490_, lean_object* v_b_1491_){
_start:
{
uint8_t v_res_1492_; lean_object* v_r_1493_; 
v_res_1492_ = l_Lake_ToolchainVer_blt(v_a_1490_, v_b_1491_);
lean_dec_ref(v_b_1491_);
lean_dec_ref(v_a_1490_);
v_r_1493_ = lean_box(v_res_1492_);
return v_r_1493_;
}
}
static lean_object* _init_l_Lake_ToolchainVer_instLT(void){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_box(0);
return v___x_1494_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_decLt(lean_object* v_a_1495_, lean_object* v_b_1496_){
_start:
{
uint8_t v___x_1497_; 
v___x_1497_ = l_Lake_ToolchainVer_blt(v_a_1495_, v_b_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_decLt___boxed(lean_object* v_a_1498_, lean_object* v_b_1499_){
_start:
{
uint8_t v_res_1500_; lean_object* v_r_1501_; 
v_res_1500_ = l_Lake_ToolchainVer_decLt(v_a_1498_, v_b_1499_);
lean_dec_ref(v_b_1499_);
lean_dec_ref(v_a_1498_);
v_r_1501_ = lean_box(v_res_1500_);
return v_r_1501_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_ble(lean_object* v_a_1502_, lean_object* v_b_1503_){
_start:
{
switch(lean_obj_tag(v_a_1502_))
{
case 0:
{
if (lean_obj_tag(v_b_1503_) == 0)
{
lean_object* v_ver_1504_; lean_object* v_ver_1505_; uint8_t v___x_1506_; 
v_ver_1504_ = lean_ctor_get(v_a_1502_, 1);
v_ver_1505_ = lean_ctor_get(v_b_1503_, 1);
v___x_1506_ = l_Lake_StdVer_compare(v_ver_1504_, v_ver_1505_);
if (v___x_1506_ == 2)
{
uint8_t v___x_1507_; 
v___x_1507_ = 0;
return v___x_1507_;
}
else
{
uint8_t v___x_1508_; 
v___x_1508_ = 1;
return v___x_1508_;
}
}
else
{
uint8_t v___x_1509_; 
v___x_1509_ = 0;
return v___x_1509_;
}
}
case 1:
{
if (lean_obj_tag(v_b_1503_) == 1)
{
lean_object* v_date_1510_; lean_object* v_rev_1511_; lean_object* v_date_1512_; lean_object* v_rev_1513_; lean_object* v___y_1515_; uint8_t v___x_1524_; 
v_date_1510_ = lean_ctor_get(v_a_1502_, 1);
v_rev_1511_ = lean_ctor_get(v_a_1502_, 2);
v_date_1512_ = lean_ctor_get(v_b_1503_, 1);
v_rev_1513_ = lean_ctor_get(v_b_1503_, 2);
v___x_1524_ = l_Lake_instOrdDate_ord(v_date_1510_, v_date_1512_);
if (v___x_1524_ == 0)
{
uint8_t v___x_1525_; 
v___x_1525_ = 1;
return v___x_1525_;
}
else
{
goto v___jp_1520_;
}
v___jp_1514_:
{
if (lean_obj_tag(v_rev_1513_) == 0)
{
lean_object* v___x_1516_; uint8_t v___x_1517_; 
v___x_1516_ = lean_unsigned_to_nat(0u);
v___x_1517_ = lean_nat_dec_le(v___y_1515_, v___x_1516_);
return v___x_1517_;
}
else
{
lean_object* v_val_1518_; uint8_t v___x_1519_; 
v_val_1518_ = lean_ctor_get(v_rev_1513_, 0);
v___x_1519_ = lean_nat_dec_le(v___y_1515_, v_val_1518_);
return v___x_1519_;
}
}
v___jp_1520_:
{
uint8_t v___x_1521_; 
v___x_1521_ = l_Lake_instDecidableEqDate_decEq(v_date_1510_, v_date_1512_);
if (v___x_1521_ == 0)
{
return v___x_1521_;
}
else
{
if (lean_obj_tag(v_rev_1511_) == 0)
{
lean_object* v___x_1522_; 
v___x_1522_ = lean_unsigned_to_nat(0u);
v___y_1515_ = v___x_1522_;
goto v___jp_1514_;
}
else
{
lean_object* v_val_1523_; 
v_val_1523_ = lean_ctor_get(v_rev_1511_, 0);
v___y_1515_ = v_val_1523_;
goto v___jp_1514_;
}
}
}
}
else
{
uint8_t v___x_1526_; 
v___x_1526_ = 0;
return v___x_1526_;
}
}
case 2:
{
if (lean_obj_tag(v_b_1503_) == 2)
{
lean_object* v_n_1527_; lean_object* v_n_1528_; uint8_t v___x_1529_; 
v_n_1527_ = lean_ctor_get(v_a_1502_, 1);
v_n_1528_ = lean_ctor_get(v_b_1503_, 1);
v___x_1529_ = lean_nat_dec_eq(v_n_1527_, v_n_1528_);
return v___x_1529_;
}
else
{
uint8_t v___x_1530_; 
v___x_1530_ = 0;
return v___x_1530_;
}
}
default: 
{
if (lean_obj_tag(v_b_1503_) == 3)
{
lean_object* v_v_1531_; lean_object* v_v_1532_; uint8_t v___x_1533_; 
v_v_1531_ = lean_ctor_get(v_a_1502_, 1);
v_v_1532_ = lean_ctor_get(v_b_1503_, 1);
v___x_1533_ = lean_string_dec_eq(v_v_1531_, v_v_1532_);
return v___x_1533_;
}
else
{
uint8_t v___x_1534_; 
v___x_1534_ = 0;
return v___x_1534_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_ble___boxed(lean_object* v_a_1535_, lean_object* v_b_1536_){
_start:
{
uint8_t v_res_1537_; lean_object* v_r_1538_; 
v_res_1537_ = l_Lake_ToolchainVer_ble(v_a_1535_, v_b_1536_);
lean_dec_ref(v_b_1536_);
lean_dec_ref(v_a_1535_);
v_r_1538_ = lean_box(v_res_1537_);
return v_r_1538_;
}
}
static lean_object* _init_l_Lake_ToolchainVer_instLE(void){
_start:
{
lean_object* v___x_1539_; 
v___x_1539_ = lean_box(0);
return v___x_1539_;
}
}
LEAN_EXPORT uint8_t l_Lake_ToolchainVer_decLe(lean_object* v_a_1540_, lean_object* v_b_1541_){
_start:
{
uint8_t v___x_1542_; 
v___x_1542_ = l_Lake_ToolchainVer_ble(v_a_1540_, v_b_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lake_ToolchainVer_decLe___boxed(lean_object* v_a_1543_, lean_object* v_b_1544_){
_start:
{
uint8_t v_res_1545_; lean_object* v_r_1546_; 
v_res_1545_ = l_Lake_ToolchainVer_decLe(v_a_1543_, v_b_1544_);
lean_dec_ref(v_b_1544_);
lean_dec_ref(v_a_1543_);
v_r_1546_ = lean_box(v_res_1545_);
return v_r_1546_;
}
}
LEAN_EXPORT lean_object* l_Lake_normalizeToolchain(lean_object* v_s_1547_){
_start:
{
lean_object* v___x_1548_; lean_object* v_toString_1549_; 
v___x_1548_ = l_Lake_ToolchainVer_ofString(v_s_1547_);
v_toString_1549_ = lean_ctor_get(v___x_1548_, 0);
lean_inc_ref(v_toString_1549_);
lean_dec_ref(v___x_1548_);
return v_toString_1549_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecodeVersionToolchainVer___lam__0(lean_object* v_x_1554_){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = l_Lake_ToolchainVer_ofString(v_x_1554_);
v___x_1556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorIdx___impl(uint8_t v_x_1559_){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = lean_box(v_x_1559_);
v___x_1561_ = lean_obj_tag_nat(v___x_1560_);
lean_dec(v___x_1560_);
return v___x_1561_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorIdx___impl___boxed(lean_object* v_x_1562_){
_start:
{
uint8_t v_x_4__boxed_1563_; lean_object* v_res_1564_; 
v_x_4__boxed_1563_ = lean_unbox(v_x_1562_);
v_res_1564_ = l_Lake_ComparatorOp_ctorIdx___impl(v_x_4__boxed_1563_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___redArg(lean_object* v_k_1565_){
_start:
{
lean_inc(v_k_1565_);
return v_k_1565_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___redArg___boxed(lean_object* v_k_1566_){
_start:
{
lean_object* v_res_1567_; 
v_res_1567_ = l_Lake_ComparatorOp_ctorElim___redArg(v_k_1566_);
lean_dec(v_k_1566_);
return v_res_1567_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim(lean_object* v_motive_1568_, lean_object* v_ctorIdx_1569_, uint8_t v_t_1570_, lean_object* v_h_1571_, lean_object* v_k_1572_){
_start:
{
lean_inc(v_k_1572_);
return v_k_1572_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ctorElim___boxed(lean_object* v_motive_1573_, lean_object* v_ctorIdx_1574_, lean_object* v_t_1575_, lean_object* v_h_1576_, lean_object* v_k_1577_){
_start:
{
uint8_t v_t_boxed_1578_; lean_object* v_res_1579_; 
v_t_boxed_1578_ = lean_unbox(v_t_1575_);
v_res_1579_ = l_Lake_ComparatorOp_ctorElim(v_motive_1573_, v_ctorIdx_1574_, v_t_boxed_1578_, v_h_1576_, v_k_1577_);
lean_dec(v_k_1577_);
lean_dec(v_ctorIdx_1574_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___redArg(lean_object* v_lt_1580_){
_start:
{
lean_inc(v_lt_1580_);
return v_lt_1580_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___redArg___boxed(lean_object* v_lt_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Lake_ComparatorOp_lt_elim___redArg(v_lt_1581_);
lean_dec(v_lt_1581_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim(lean_object* v_motive_1583_, uint8_t v_t_1584_, lean_object* v_h_1585_, lean_object* v_lt_1586_){
_start:
{
lean_inc(v_lt_1586_);
return v_lt_1586_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_lt_elim___boxed(lean_object* v_motive_1587_, lean_object* v_t_1588_, lean_object* v_h_1589_, lean_object* v_lt_1590_){
_start:
{
uint8_t v_t_boxed_1591_; lean_object* v_res_1592_; 
v_t_boxed_1591_ = lean_unbox(v_t_1588_);
v_res_1592_ = l_Lake_ComparatorOp_lt_elim(v_motive_1587_, v_t_boxed_1591_, v_h_1589_, v_lt_1590_);
lean_dec(v_lt_1590_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___redArg(lean_object* v_le_1593_){
_start:
{
lean_inc(v_le_1593_);
return v_le_1593_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___redArg___boxed(lean_object* v_le_1594_){
_start:
{
lean_object* v_res_1595_; 
v_res_1595_ = l_Lake_ComparatorOp_le_elim___redArg(v_le_1594_);
lean_dec(v_le_1594_);
return v_res_1595_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim(lean_object* v_motive_1596_, uint8_t v_t_1597_, lean_object* v_h_1598_, lean_object* v_le_1599_){
_start:
{
lean_inc(v_le_1599_);
return v_le_1599_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_le_elim___boxed(lean_object* v_motive_1600_, lean_object* v_t_1601_, lean_object* v_h_1602_, lean_object* v_le_1603_){
_start:
{
uint8_t v_t_boxed_1604_; lean_object* v_res_1605_; 
v_t_boxed_1604_ = lean_unbox(v_t_1601_);
v_res_1605_ = l_Lake_ComparatorOp_le_elim(v_motive_1600_, v_t_boxed_1604_, v_h_1602_, v_le_1603_);
lean_dec(v_le_1603_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___redArg(lean_object* v_gt_1606_){
_start:
{
lean_inc(v_gt_1606_);
return v_gt_1606_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___redArg___boxed(lean_object* v_gt_1607_){
_start:
{
lean_object* v_res_1608_; 
v_res_1608_ = l_Lake_ComparatorOp_gt_elim___redArg(v_gt_1607_);
lean_dec(v_gt_1607_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim(lean_object* v_motive_1609_, uint8_t v_t_1610_, lean_object* v_h_1611_, lean_object* v_gt_1612_){
_start:
{
lean_inc(v_gt_1612_);
return v_gt_1612_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_gt_elim___boxed(lean_object* v_motive_1613_, lean_object* v_t_1614_, lean_object* v_h_1615_, lean_object* v_gt_1616_){
_start:
{
uint8_t v_t_boxed_1617_; lean_object* v_res_1618_; 
v_t_boxed_1617_ = lean_unbox(v_t_1614_);
v_res_1618_ = l_Lake_ComparatorOp_gt_elim(v_motive_1613_, v_t_boxed_1617_, v_h_1615_, v_gt_1616_);
lean_dec(v_gt_1616_);
return v_res_1618_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___redArg(lean_object* v_ge_1619_){
_start:
{
lean_inc(v_ge_1619_);
return v_ge_1619_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___redArg___boxed(lean_object* v_ge_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Lake_ComparatorOp_ge_elim___redArg(v_ge_1620_);
lean_dec(v_ge_1620_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim(lean_object* v_motive_1622_, uint8_t v_t_1623_, lean_object* v_h_1624_, lean_object* v_ge_1625_){
_start:
{
lean_inc(v_ge_1625_);
return v_ge_1625_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ge_elim___boxed(lean_object* v_motive_1626_, lean_object* v_t_1627_, lean_object* v_h_1628_, lean_object* v_ge_1629_){
_start:
{
uint8_t v_t_boxed_1630_; lean_object* v_res_1631_; 
v_t_boxed_1630_ = lean_unbox(v_t_1627_);
v_res_1631_ = l_Lake_ComparatorOp_ge_elim(v_motive_1626_, v_t_boxed_1630_, v_h_1628_, v_ge_1629_);
lean_dec(v_ge_1629_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___redArg(lean_object* v_eq_1632_){
_start:
{
lean_inc(v_eq_1632_);
return v_eq_1632_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___redArg___boxed(lean_object* v_eq_1633_){
_start:
{
lean_object* v_res_1634_; 
v_res_1634_ = l_Lake_ComparatorOp_eq_elim___redArg(v_eq_1633_);
lean_dec(v_eq_1633_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim(lean_object* v_motive_1635_, uint8_t v_t_1636_, lean_object* v_h_1637_, lean_object* v_eq_1638_){
_start:
{
lean_inc(v_eq_1638_);
return v_eq_1638_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_eq_elim___boxed(lean_object* v_motive_1639_, lean_object* v_t_1640_, lean_object* v_h_1641_, lean_object* v_eq_1642_){
_start:
{
uint8_t v_t_boxed_1643_; lean_object* v_res_1644_; 
v_t_boxed_1643_ = lean_unbox(v_t_1640_);
v_res_1644_ = l_Lake_ComparatorOp_eq_elim(v_motive_1639_, v_t_boxed_1643_, v_h_1641_, v_eq_1642_);
lean_dec(v_eq_1642_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___redArg(lean_object* v_ne_1645_){
_start:
{
lean_inc(v_ne_1645_);
return v_ne_1645_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___redArg___boxed(lean_object* v_ne_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Lake_ComparatorOp_ne_elim___redArg(v_ne_1646_);
lean_dec(v_ne_1646_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim(lean_object* v_motive_1648_, uint8_t v_t_1649_, lean_object* v_h_1650_, lean_object* v_ne_1651_){
_start:
{
lean_inc(v_ne_1651_);
return v_ne_1651_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ne_elim___boxed(lean_object* v_motive_1652_, lean_object* v_t_1653_, lean_object* v_h_1654_, lean_object* v_ne_1655_){
_start:
{
uint8_t v_t_boxed_1656_; lean_object* v_res_1657_; 
v_t_boxed_1656_ = lean_unbox(v_t_1653_);
v_res_1657_ = l_Lake_ComparatorOp_ne_elim(v_motive_1652_, v_t_boxed_1656_, v_h_1654_, v_ne_1655_);
lean_dec(v_ne_1655_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprComparatorOp_repr(uint8_t v_x_1676_, lean_object* v_prec_1677_){
_start:
{
lean_object* v___y_1679_; lean_object* v___y_1686_; lean_object* v___y_1693_; lean_object* v___y_1700_; lean_object* v___y_1707_; lean_object* v___y_1714_; 
switch(v_x_1676_)
{
case 0:
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = lean_unsigned_to_nat(1024u);
v___x_1721_ = lean_nat_dec_le(v___x_1720_, v_prec_1677_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; 
v___x_1722_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1679_ = v___x_1722_;
goto v___jp_1678_;
}
else
{
lean_object* v___x_1723_; 
v___x_1723_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1679_ = v___x_1723_;
goto v___jp_1678_;
}
}
case 1:
{
lean_object* v___x_1724_; uint8_t v___x_1725_; 
v___x_1724_ = lean_unsigned_to_nat(1024u);
v___x_1725_ = lean_nat_dec_le(v___x_1724_, v_prec_1677_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; 
v___x_1726_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1686_ = v___x_1726_;
goto v___jp_1685_;
}
else
{
lean_object* v___x_1727_; 
v___x_1727_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1686_ = v___x_1727_;
goto v___jp_1685_;
}
}
case 2:
{
lean_object* v___x_1728_; uint8_t v___x_1729_; 
v___x_1728_ = lean_unsigned_to_nat(1024u);
v___x_1729_ = lean_nat_dec_le(v___x_1728_, v_prec_1677_);
if (v___x_1729_ == 0)
{
lean_object* v___x_1730_; 
v___x_1730_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1693_ = v___x_1730_;
goto v___jp_1692_;
}
else
{
lean_object* v___x_1731_; 
v___x_1731_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1693_ = v___x_1731_;
goto v___jp_1692_;
}
}
case 3:
{
lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1732_ = lean_unsigned_to_nat(1024u);
v___x_1733_ = lean_nat_dec_le(v___x_1732_, v_prec_1677_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1700_ = v___x_1734_;
goto v___jp_1699_;
}
else
{
lean_object* v___x_1735_; 
v___x_1735_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1700_ = v___x_1735_;
goto v___jp_1699_;
}
}
case 4:
{
lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1736_ = lean_unsigned_to_nat(1024u);
v___x_1737_ = lean_nat_dec_le(v___x_1736_, v_prec_1677_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1707_ = v___x_1738_;
goto v___jp_1706_;
}
else
{
lean_object* v___x_1739_; 
v___x_1739_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1707_ = v___x_1739_;
goto v___jp_1706_;
}
}
default: 
{
lean_object* v___x_1740_; uint8_t v___x_1741_; 
v___x_1740_ = lean_unsigned_to_nat(1024u);
v___x_1741_ = lean_nat_dec_le(v___x_1740_, v_prec_1677_);
if (v___x_1741_ == 0)
{
lean_object* v___x_1742_; 
v___x_1742_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__3, &l_Lake_instReprToolchainVer_repr___closed__3_once, _init_l_Lake_instReprToolchainVer_repr___closed__3);
v___y_1714_ = v___x_1742_;
goto v___jp_1713_;
}
else
{
lean_object* v___x_1743_; 
v___x_1743_ = lean_obj_once(&l_Lake_instReprToolchainVer_repr___closed__4, &l_Lake_instReprToolchainVer_repr___closed__4_once, _init_l_Lake_instReprToolchainVer_repr___closed__4);
v___y_1714_ = v___x_1743_;
goto v___jp_1713_;
}
}
}
v___jp_1678_:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1680_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__1));
lean_inc(v___y_1679_);
v___x_1681_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___y_1679_);
lean_ctor_set(v___x_1681_, 1, v___x_1680_);
v___x_1682_ = 0;
v___x_1683_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1683_, 0, v___x_1681_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*1, v___x_1682_);
v___x_1684_ = l_Repr_addAppParen(v___x_1683_, v_prec_1677_);
return v___x_1684_;
}
v___jp_1685_:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; uint8_t v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1687_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__3));
lean_inc(v___y_1686_);
v___x_1688_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___y_1686_);
lean_ctor_set(v___x_1688_, 1, v___x_1687_);
v___x_1689_ = 0;
v___x_1690_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1690_, 0, v___x_1688_);
lean_ctor_set_uint8(v___x_1690_, sizeof(void*)*1, v___x_1689_);
v___x_1691_ = l_Repr_addAppParen(v___x_1690_, v_prec_1677_);
return v___x_1691_;
}
v___jp_1692_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1694_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__5));
lean_inc(v___y_1693_);
v___x_1695_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1695_, 0, v___y_1693_);
lean_ctor_set(v___x_1695_, 1, v___x_1694_);
v___x_1696_ = 0;
v___x_1697_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1697_, 0, v___x_1695_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*1, v___x_1696_);
v___x_1698_ = l_Repr_addAppParen(v___x_1697_, v_prec_1677_);
return v___x_1698_;
}
v___jp_1699_:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1701_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__7));
lean_inc(v___y_1700_);
v___x_1702_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1702_, 0, v___y_1700_);
lean_ctor_set(v___x_1702_, 1, v___x_1701_);
v___x_1703_ = 0;
v___x_1704_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1704_, 0, v___x_1702_);
lean_ctor_set_uint8(v___x_1704_, sizeof(void*)*1, v___x_1703_);
v___x_1705_ = l_Repr_addAppParen(v___x_1704_, v_prec_1677_);
return v___x_1705_;
}
v___jp_1706_:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1708_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__9));
lean_inc(v___y_1707_);
v___x_1709_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___y_1707_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
v___x_1710_ = 0;
v___x_1711_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1711_, 0, v___x_1709_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*1, v___x_1710_);
v___x_1712_ = l_Repr_addAppParen(v___x_1711_, v_prec_1677_);
return v___x_1712_;
}
v___jp_1713_:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; uint8_t v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1715_ = ((lean_object*)(l_Lake_instReprComparatorOp_repr___closed__11));
lean_inc(v___y_1714_);
v___x_1716_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___y_1714_);
lean_ctor_set(v___x_1716_, 1, v___x_1715_);
v___x_1717_ = 0;
v___x_1718_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1718_, 0, v___x_1716_);
lean_ctor_set_uint8(v___x_1718_, sizeof(void*)*1, v___x_1717_);
v___x_1719_ = l_Repr_addAppParen(v___x_1718_, v_prec_1677_);
return v___x_1719_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprComparatorOp_repr___boxed(lean_object* v_x_1744_, lean_object* v_prec_1745_){
_start:
{
uint8_t v_x_329__boxed_1746_; lean_object* v_res_1747_; 
v_x_329__boxed_1746_ = lean_unbox(v_x_1744_);
v_res_1747_ = l_Lake_instReprComparatorOp_repr(v_x_329__boxed_1746_, v_prec_1745_);
lean_dec(v_prec_1745_);
return v_res_1747_;
}
}
static uint8_t _init_l_Lake_instInhabitedComparatorOp_default(void){
_start:
{
uint8_t v___x_1750_; 
v___x_1750_ = 0;
return v___x_1750_;
}
}
static uint8_t _init_l_Lake_instInhabitedComparatorOp(void){
_start:
{
uint8_t v___x_1751_; 
v___x_1751_ = 0;
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(lean_object* v_sym_1752_, uint8_t v_cmp_1753_, lean_object* v_t_1754_){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1755_ = lean_box(v_cmp_1753_);
lean_inc_ref(v_sym_1752_);
v___x_1756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1756_, 0, v_sym_1752_);
lean_ctor_set(v___x_1756_, 1, v___x_1755_);
v___x_1757_ = l_Lean_Data_Trie_insert___redArg(v_t_1754_, v_sym_1752_, v___x_1756_);
lean_dec_ref(v_sym_1752_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0___boxed(lean_object* v_sym_1758_, lean_object* v_cmp_1759_, lean_object* v_t_1760_){
_start:
{
uint8_t v_cmp_boxed_1761_; lean_object* v_res_1762_; 
v_cmp_boxed_1761_ = lean_unbox(v_cmp_1759_);
v_res_1762_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v_sym_1758_, v_cmp_boxed_1761_, v_t_1760_);
return v_res_1762_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9(void){
_start:
{
lean_object* v___x_1772_; 
v___x_1772_ = l_Lean_Data_Trie_empty___redArg();
return v___x_1772_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10(void){
_start:
{
lean_object* v___x_1773_; uint8_t v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1773_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__9);
v___x_1774_ = 0;
v___x_1775_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8));
v___x_1776_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1775_, v___x_1774_, v___x_1773_);
return v___x_1776_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11(void){
_start:
{
lean_object* v___x_1777_; uint8_t v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1777_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__10);
v___x_1778_ = 1;
v___x_1779_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__7));
v___x_1780_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1779_, v___x_1778_, v___x_1777_);
return v___x_1780_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12(void){
_start:
{
lean_object* v___x_1781_; uint8_t v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1781_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__11);
v___x_1782_ = 1;
v___x_1783_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6));
v___x_1784_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1783_, v___x_1782_, v___x_1781_);
return v___x_1784_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13(void){
_start:
{
lean_object* v___x_1785_; uint8_t v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1785_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__12);
v___x_1786_ = 2;
v___x_1787_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5));
v___x_1788_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1787_, v___x_1786_, v___x_1785_);
return v___x_1788_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14(void){
_start:
{
lean_object* v___x_1789_; uint8_t v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
v___x_1789_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__13);
v___x_1790_ = 3;
v___x_1791_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__4));
v___x_1792_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1791_, v___x_1790_, v___x_1789_);
return v___x_1792_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15(void){
_start:
{
lean_object* v___x_1793_; uint8_t v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1793_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__14);
v___x_1794_ = 3;
v___x_1795_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3));
v___x_1796_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1795_, v___x_1794_, v___x_1793_);
return v___x_1796_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16(void){
_start:
{
lean_object* v___x_1797_; uint8_t v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1797_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__15);
v___x_1798_ = 4;
v___x_1799_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2));
v___x_1800_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1799_, v___x_1798_, v___x_1797_);
return v___x_1800_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17(void){
_start:
{
lean_object* v___x_1801_; uint8_t v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1801_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__16);
v___x_1802_ = 5;
v___x_1803_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__1));
v___x_1804_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1803_, v___x_1802_, v___x_1801_);
return v___x_1804_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18(void){
_start:
{
lean_object* v___x_1805_; uint8_t v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1805_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__17);
v___x_1806_ = 5;
v___x_1807_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0));
v___x_1808_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___lam__0(v___x_1807_, v___x_1806_, v___x_1805_);
return v___x_1808_;
}
}
static lean_object* _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie(void){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = lean_obj_once(&l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18, &l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18_once, _init_l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__18);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(lean_object* v_s_1812_, lean_object* v_p_1813_){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1814_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie;
v___x_1815_ = lean_string_utf8_byte_size(v_s_1812_);
lean_inc(v_p_1813_);
v___x_1816_ = l_Lean_Data_Trie_matchPrefix___redArg(v_s_1812_, v___x_1814_, v_p_1813_, v___x_1815_);
if (lean_obj_tag(v___x_1816_) == 1)
{
lean_object* v_val_1817_; lean_object* v_fst_1818_; lean_object* v_snd_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1833_; 
v_val_1817_ = lean_ctor_get(v___x_1816_, 0);
lean_inc(v_val_1817_);
lean_dec_ref_known(v___x_1816_, 1);
v_fst_1818_ = lean_ctor_get(v_val_1817_, 0);
v_snd_1819_ = lean_ctor_get(v_val_1817_, 1);
v_isSharedCheck_1833_ = !lean_is_exclusive(v_val_1817_);
if (v_isSharedCheck_1833_ == 0)
{
v___x_1821_ = v_val_1817_;
v_isShared_1822_ = v_isSharedCheck_1833_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_snd_1819_);
lean_inc(v_fst_1818_);
lean_dec(v_val_1817_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1833_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1823_; lean_object* v_p_x27_1824_; uint8_t v___x_1825_; 
v___x_1823_ = lean_string_utf8_byte_size(v_fst_1818_);
lean_dec(v_fst_1818_);
v_p_x27_1824_ = lean_nat_add(v_p_1813_, v___x_1823_);
v___x_1825_ = lean_string_is_valid_pos(v_s_1812_, v_p_x27_1824_);
if (v___x_1825_ == 0)
{
lean_object* v___x_1826_; lean_object* v___x_1828_; 
lean_dec(v_p_x27_1824_);
lean_dec(v_snd_1819_);
v___x_1826_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__0));
if (v_isShared_1822_ == 0)
{
lean_ctor_set_tag(v___x_1821_, 1);
lean_ctor_set(v___x_1821_, 1, v_p_1813_);
lean_ctor_set(v___x_1821_, 0, v___x_1826_);
v___x_1828_ = v___x_1821_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v___x_1826_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v_p_1813_);
v___x_1828_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
return v___x_1828_;
}
}
else
{
lean_object* v___x_1831_; 
lean_dec(v_p_1813_);
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 1, v_p_x27_1824_);
lean_ctor_set(v___x_1821_, 0, v_snd_1819_);
v___x_1831_ = v___x_1821_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v_snd_1819_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v_p_x27_1824_);
v___x_1831_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
return v___x_1831_;
}
}
}
}
else
{
lean_object* v___x_1834_; lean_object* v___x_1835_; 
lean_dec(v___x_1816_);
v___x_1834_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___closed__1));
v___x_1835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1834_);
lean_ctor_set(v___x_1835_, 1, v_p_1813_);
return v___x_1835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM___boxed(lean_object* v_s_1836_, lean_object* v_p_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(v_s_1836_, v_p_1837_);
lean_dec_ref(v_s_1836_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ofString_x3f(lean_object* v_s_1839_){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = lean_unsigned_to_nat(0u);
v___x_1841_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(v_s_1839_, v___x_1840_);
if (lean_obj_tag(v___x_1841_) == 0)
{
lean_object* v_a_1842_; lean_object* v_a_1843_; lean_object* v___x_1844_; uint8_t v_decide_1845_; 
v_a_1842_ = lean_ctor_get(v___x_1841_, 0);
lean_inc(v_a_1842_);
v_a_1843_ = lean_ctor_get(v___x_1841_, 1);
lean_inc(v_a_1843_);
lean_dec_ref_known(v___x_1841_, 2);
v___x_1844_ = lean_string_utf8_byte_size(v_s_1839_);
v_decide_1845_ = lean_nat_dec_eq(v_a_1843_, v___x_1844_);
lean_dec(v_a_1843_);
if (v_decide_1845_ == 0)
{
lean_object* v___x_1846_; 
lean_dec(v_a_1842_);
v___x_1846_ = lean_box(0);
return v___x_1846_;
}
else
{
lean_object* v___x_1847_; 
v___x_1847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1847_, 0, v_a_1842_);
return v___x_1847_;
}
}
else
{
lean_object* v___x_1848_; 
lean_dec_ref_known(v___x_1841_, 2);
v___x_1848_ = lean_box(0);
return v___x_1848_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_ofString_x3f___boxed(lean_object* v_s_1849_){
_start:
{
lean_object* v_res_1850_; 
v_res_1850_ = l_Lake_ComparatorOp_ofString_x3f(v_s_1849_);
lean_dec_ref(v_s_1849_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_toString(uint8_t v_self_1851_){
_start:
{
switch(v_self_1851_)
{
case 0:
{
lean_object* v___x_1852_; 
v___x_1852_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__8));
return v___x_1852_;
}
case 1:
{
lean_object* v___x_1853_; 
v___x_1853_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__6));
return v___x_1853_;
}
case 2:
{
lean_object* v___x_1854_; 
v___x_1854_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__5));
return v___x_1854_;
}
case 3:
{
lean_object* v___x_1855_; 
v___x_1855_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__3));
return v___x_1855_;
}
case 4:
{
lean_object* v___x_1856_; 
v___x_1856_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__2));
return v___x_1856_;
}
default: 
{
lean_object* v___x_1857_; 
v___x_1857_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie___closed__0));
return v___x_1857_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ComparatorOp_toString___boxed(lean_object* v_self_1858_){
_start:
{
uint8_t v_self_boxed_1859_; lean_object* v_res_1860_; 
v_self_boxed_1859_ = lean_unbox(v_self_1858_);
v_res_1860_ = l_Lake_ComparatorOp_toString(v_self_boxed_1859_);
return v_res_1860_;
}
}
static lean_object* _init_l_Lake_instReprVerComparator_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_unsigned_to_nat(7u);
v___x_1873_ = lean_nat_to_int(v___x_1872_);
return v___x_1873_;
}
}
static lean_object* _init_l_Lake_instReprVerComparator_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1877_ = lean_unsigned_to_nat(6u);
v___x_1878_ = lean_nat_to_int(v___x_1877_);
return v___x_1878_;
}
}
static lean_object* _init_l_Lake_instReprVerComparator_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; 
v___x_1882_ = lean_unsigned_to_nat(19u);
v___x_1883_ = lean_nat_to_int(v___x_1882_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr___redArg(lean_object* v_x_1884_){
_start:
{
lean_object* v_ver_1885_; uint8_t v_op_1886_; uint8_t v_includeSuffixes_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; uint8_t v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
v_ver_1885_ = lean_ctor_get(v_x_1884_, 0);
lean_inc_ref(v_ver_1885_);
v_op_1886_ = lean_ctor_get_uint8(v_x_1884_, sizeof(void*)*1);
v_includeSuffixes_1887_ = lean_ctor_get_uint8(v_x_1884_, sizeof(void*)*1 + 1);
lean_dec_ref(v_x_1884_);
v___x_1888_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_1889_ = ((lean_object*)(l_Lake_instReprVerComparator_repr___redArg___closed__3));
v___x_1890_ = lean_obj_once(&l_Lake_instReprVerComparator_repr___redArg___closed__4, &l_Lake_instReprVerComparator_repr___redArg___closed__4_once, _init_l_Lake_instReprVerComparator_repr___redArg___closed__4);
v___x_1891_ = lean_unsigned_to_nat(0u);
v___x_1892_ = l_Lake_instReprStdVer_repr___redArg(v_ver_1885_);
v___x_1893_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1890_);
lean_ctor_set(v___x_1893_, 1, v___x_1892_);
v___x_1894_ = 0;
v___x_1895_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1895_, 0, v___x_1893_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*1, v___x_1894_);
v___x_1896_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1889_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_1898_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1896_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
v___x_1899_ = lean_box(1);
v___x_1900_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1898_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
v___x_1901_ = ((lean_object*)(l_Lake_instReprVerComparator_repr___redArg___closed__6));
v___x_1902_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1900_);
lean_ctor_set(v___x_1902_, 1, v___x_1901_);
v___x_1903_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
lean_ctor_set(v___x_1903_, 1, v___x_1888_);
v___x_1904_ = lean_obj_once(&l_Lake_instReprVerComparator_repr___redArg___closed__7, &l_Lake_instReprVerComparator_repr___redArg___closed__7_once, _init_l_Lake_instReprVerComparator_repr___redArg___closed__7);
v___x_1905_ = l_Lake_instReprComparatorOp_repr(v_op_1886_, v___x_1891_);
v___x_1906_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1904_);
lean_ctor_set(v___x_1906_, 1, v___x_1905_);
v___x_1907_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
lean_ctor_set_uint8(v___x_1907_, sizeof(void*)*1, v___x_1894_);
v___x_1908_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1903_);
lean_ctor_set(v___x_1908_, 1, v___x_1907_);
v___x_1909_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1908_);
lean_ctor_set(v___x_1909_, 1, v___x_1897_);
v___x_1910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1909_);
lean_ctor_set(v___x_1910_, 1, v___x_1899_);
v___x_1911_ = ((lean_object*)(l_Lake_instReprVerComparator_repr___redArg___closed__9));
v___x_1912_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
lean_ctor_set(v___x_1913_, 1, v___x_1888_);
v___x_1914_ = lean_obj_once(&l_Lake_instReprVerComparator_repr___redArg___closed__10, &l_Lake_instReprVerComparator_repr___redArg___closed__10_once, _init_l_Lake_instReprVerComparator_repr___redArg___closed__10);
v___x_1915_ = l_Bool_repr___redArg(v_includeSuffixes_1887_);
v___x_1916_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1914_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
v___x_1917_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
lean_ctor_set_uint8(v___x_1917_, sizeof(void*)*1, v___x_1894_);
v___x_1918_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1913_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
v___x_1919_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_1920_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_1921_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
lean_ctor_set(v___x_1921_, 1, v___x_1918_);
v___x_1922_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_1923_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1921_);
lean_ctor_set(v___x_1923_, 1, v___x_1922_);
v___x_1924_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1919_);
lean_ctor_set(v___x_1924_, 1, v___x_1923_);
v___x_1925_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1925_, 0, v___x_1924_);
lean_ctor_set_uint8(v___x_1925_, sizeof(void*)*1, v___x_1894_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr(lean_object* v_x_1926_, lean_object* v_prec_1927_){
_start:
{
lean_object* v___x_1928_; 
v___x_1928_ = l_Lake_instReprVerComparator_repr___redArg(v_x_1926_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerComparator_repr___boxed(lean_object* v_x_1929_, lean_object* v_prec_1930_){
_start:
{
lean_object* v_res_1931_; 
v_res_1931_ = l_Lake_instReprVerComparator_repr(v_x_1929_, v_prec_1930_);
lean_dec(v_prec_1930_);
return v_res_1931_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(lean_object* v_s_1945_, lean_object* v_a_1946_){
_start:
{
lean_object* v___x_1947_; 
lean_inc(v_a_1946_);
v___x_1947_ = l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM(v_s_1945_, v_a_1946_);
if (lean_obj_tag(v___x_1947_) == 0)
{
lean_object* v_a_1948_; lean_object* v_a_1949_; lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_2014_; 
v_a_1948_ = lean_ctor_get(v___x_1947_, 0);
v_a_1949_ = lean_ctor_get(v___x_1947_, 1);
v_isSharedCheck_2014_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_1951_ = v___x_1947_;
v_isShared_1952_ = v_isSharedCheck_2014_;
goto v_resetjp_1950_;
}
else
{
lean_inc(v_a_1949_);
lean_inc(v_a_1948_);
lean_dec(v___x_1947_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_2014_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1953_; uint8_t v_decide_1954_; 
v___x_1953_ = lean_string_utf8_byte_size(v_s_1945_);
v_decide_1954_ = lean_nat_dec_eq(v_a_1949_, v___x_1953_);
if (v_decide_1954_ == 0)
{
lean_object* v___x_1955_; 
lean_del_object(v___x_1951_);
lean_dec(v_a_1946_);
lean_inc_ref(v_s_1945_);
v___x_1955_ = l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM(v_s_1945_, v_a_1949_);
if (lean_obj_tag(v___x_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v_a_1957_; lean_object* v___x_1958_; lean_object* v_a_1959_; 
v_a_1956_ = lean_ctor_get(v___x_1955_, 0);
lean_inc(v_a_1956_);
v_a_1957_ = lean_ctor_get(v___x_1955_, 1);
lean_inc(v_a_1957_);
lean_dec_ref_known(v___x_1955_, 2);
v___x_1958_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr_x3f(v_s_1945_, v_a_1957_);
lean_dec_ref(v_s_1945_);
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
if (lean_obj_tag(v_a_1959_) == 1)
{
lean_object* v_a_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1981_; 
lean_inc_ref(v_a_1959_);
v_a_1960_ = lean_ctor_get(v___x_1958_, 1);
v_isSharedCheck_1981_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1981_ == 0)
{
lean_object* v_unused_1982_; 
v_unused_1982_ = lean_ctor_get(v___x_1958_, 0);
lean_dec(v_unused_1982_);
v___x_1962_ = v___x_1958_;
v_isShared_1963_ = v_isSharedCheck_1981_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_a_1960_);
lean_dec(v___x_1958_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1981_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v_val_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v_val_1964_ = lean_ctor_get(v_a_1959_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v_a_1959_, 1);
v___x_1965_ = lean_string_utf8_byte_size(v_val_1964_);
v___x_1966_ = lean_unsigned_to_nat(0u);
v___x_1967_ = lean_nat_dec_eq(v___x_1965_, v___x_1966_);
if (v___x_1967_ == 0)
{
lean_object* v___x_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; lean_object* v___x_1972_; 
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_a_1956_);
lean_ctor_set(v___x_1968_, 1, v_val_1964_);
v___x_1969_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
v___x_1970_ = lean_unbox(v_a_1948_);
lean_dec(v_a_1948_);
lean_ctor_set_uint8(v___x_1969_, sizeof(void*)*1, v___x_1970_);
lean_ctor_set_uint8(v___x_1969_, sizeof(void*)*1 + 1, v___x_1967_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v___x_1969_);
v___x_1972_ = v___x_1962_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___x_1969_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v_a_1960_);
v___x_1972_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
return v___x_1972_;
}
}
else
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; uint8_t v___x_1977_; lean_object* v___x_1979_; 
lean_dec(v_val_1964_);
v___x_1974_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_1975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1975_, 0, v_a_1956_);
lean_ctor_set(v___x_1975_, 1, v___x_1974_);
v___x_1976_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1976_, 0, v___x_1975_);
v___x_1977_ = lean_unbox(v_a_1948_);
lean_dec(v_a_1948_);
lean_ctor_set_uint8(v___x_1976_, sizeof(void*)*1, v___x_1977_);
lean_ctor_set_uint8(v___x_1976_, sizeof(void*)*1 + 1, v___x_1967_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v___x_1976_);
v___x_1979_ = v___x_1962_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1976_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_a_1960_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
}
}
else
{
lean_object* v_a_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_1994_; 
v_a_1983_ = lean_ctor_get(v___x_1958_, 1);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1994_ == 0)
{
lean_object* v_unused_1995_; 
v_unused_1995_ = lean_ctor_get(v___x_1958_, 0);
lean_dec(v_unused_1995_);
v___x_1985_ = v___x_1958_;
v_isShared_1986_ = v_isSharedCheck_1994_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_a_1983_);
lean_dec(v___x_1958_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_1994_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; lean_object* v___x_1992_; 
v___x_1987_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_1988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1988_, 0, v_a_1956_);
lean_ctor_set(v___x_1988_, 1, v___x_1987_);
v___x_1989_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
v___x_1990_ = lean_unbox(v_a_1948_);
lean_dec(v_a_1948_);
lean_ctor_set_uint8(v___x_1989_, sizeof(void*)*1, v___x_1990_);
lean_ctor_set_uint8(v___x_1989_, sizeof(void*)*1 + 1, v_decide_1954_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 0, v___x_1989_);
v___x_1992_ = v___x_1985_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v___x_1989_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v_a_1983_);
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
else
{
lean_object* v_a_1996_; lean_object* v_a_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2004_; 
lean_dec(v_a_1948_);
lean_dec_ref(v_s_1945_);
v_a_1996_ = lean_ctor_get(v___x_1955_, 0);
v_a_1997_ = lean_ctor_get(v___x_1955_, 1);
v_isSharedCheck_2004_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_2004_ == 0)
{
v___x_1999_ = v___x_1955_;
v_isShared_2000_ = v_isSharedCheck_2004_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_a_1997_);
lean_inc(v_a_1996_);
lean_dec(v___x_1955_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2004_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2002_; 
if (v_isShared_2000_ == 0)
{
v___x_2002_ = v___x_1999_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v_a_1996_);
lean_ctor_set(v_reuseFailAlloc_2003_, 1, v_a_1997_);
v___x_2002_ = v_reuseFailAlloc_2003_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
return v___x_2002_;
}
}
}
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2012_; 
lean_dec(v_a_1948_);
v___x_2005_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__0));
v___x_2006_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2006_, 0, v_s_1945_);
lean_ctor_set(v___x_2006_, 1, v_a_1946_);
lean_ctor_set(v___x_2006_, 2, v___x_1953_);
v___x_2007_ = l_String_Slice_toString(v___x_2006_);
lean_dec_ref_known(v___x_2006_, 3);
v___x_2008_ = lean_string_append(v___x_2005_, v___x_2007_);
lean_dec_ref(v___x_2007_);
v___x_2009_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerComparator_parseM___closed__1));
v___x_2010_ = lean_string_append(v___x_2008_, v___x_2009_);
if (v_isShared_1952_ == 0)
{
lean_ctor_set_tag(v___x_1951_, 1);
lean_ctor_set(v___x_1951_, 0, v___x_2010_);
v___x_2012_ = v___x_1951_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v___x_2010_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_a_1949_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
else
{
lean_object* v_a_2015_; lean_object* v_a_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2023_; 
lean_dec(v_a_1946_);
lean_dec_ref(v_s_1945_);
v_a_2015_ = lean_ctor_get(v___x_1947_, 0);
v_a_2016_ = lean_ctor_get(v___x_1947_, 1);
v_isSharedCheck_2023_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2018_ = v___x_1947_;
v_isShared_2019_ = v_isSharedCheck_2023_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_a_2016_);
lean_inc(v_a_2015_);
lean_dec(v___x_1947_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2023_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v___x_2021_; 
if (v_isShared_2019_ == 0)
{
v___x_2021_ = v___x_2018_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v_a_2015_);
lean_ctor_set(v_reuseFailAlloc_2022_, 1, v_a_2016_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
return v___x_2021_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_parse(lean_object* v_s_2024_){
_start:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2025_ = lean_unsigned_to_nat(0u);
v___x_2026_ = lean_string_utf8_byte_size(v_s_2024_);
lean_inc_ref(v_s_2024_);
v___x_2027_ = l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(v_s_2024_, v___x_2025_);
if (lean_obj_tag(v___x_2027_) == 0)
{
lean_object* v_a_2028_; lean_object* v_a_2029_; uint8_t v_decide_2030_; 
v_a_2028_ = lean_ctor_get(v___x_2027_, 0);
lean_inc(v_a_2028_);
v_a_2029_ = lean_ctor_get(v___x_2027_, 1);
lean_inc(v_a_2029_);
lean_dec_ref_known(v___x_2027_, 2);
v_decide_2030_ = lean_nat_dec_eq(v_a_2029_, v___x_2026_);
if (v_decide_2030_ == 0)
{
lean_object* v_tail_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
lean_dec(v_a_2028_);
v_tail_2031_ = lean_string_utf8_extract(v_s_2024_, v_a_2029_, v___x_2026_);
lean_dec(v_a_2029_);
lean_dec_ref(v_s_2024_);
v___x_2032_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_2033_ = lean_string_append(v___x_2032_, v_tail_2031_);
lean_dec_ref(v_tail_2031_);
v___x_2034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2034_, 0, v___x_2033_);
return v___x_2034_;
}
else
{
lean_object* v___x_2035_; 
lean_dec(v_a_2029_);
lean_dec_ref(v_s_2024_);
v___x_2035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2035_, 0, v_a_2028_);
return v___x_2035_;
}
}
else
{
lean_object* v_a_2036_; lean_object* v___x_2037_; 
lean_dec_ref(v_s_2024_);
v_a_2036_ = lean_ctor_get(v___x_2027_, 0);
lean_inc(v_a_2036_);
lean_dec_ref_known(v___x_2027_, 2);
v___x_2037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2037_, 0, v_a_2036_);
return v___x_2037_;
}
}
}
LEAN_EXPORT uint8_t l_Lake_VerComparator_test(lean_object* v_self_2038_, lean_object* v_ver_2039_){
_start:
{
lean_object* v_ver_2040_; uint8_t v_op_2041_; uint8_t v_includeSuffixes_2042_; lean_object* v_ver_2044_; 
v_ver_2040_ = lean_ctor_get(v_self_2038_, 0);
v_op_2041_ = lean_ctor_get_uint8(v_self_2038_, sizeof(void*)*1);
v_includeSuffixes_2042_ = lean_ctor_get_uint8(v_self_2038_, sizeof(void*)*1 + 1);
if (v_includeSuffixes_2042_ == 0)
{
lean_object* v_toSemVerCore_2061_; lean_object* v_specialDescr_2062_; lean_object* v___x_2063_; uint8_t v___x_2064_; 
v_toSemVerCore_2061_ = lean_ctor_get(v_ver_2039_, 0);
v_specialDescr_2062_ = lean_ctor_get(v_ver_2039_, 1);
v___x_2063_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v___x_2064_ = lean_string_dec_eq(v_specialDescr_2062_, v___x_2063_);
if (v___x_2064_ == 0)
{
lean_object* v_toSemVerCore_2065_; lean_object* v_specialDescr_2066_; uint8_t v___x_2067_; 
v_toSemVerCore_2065_ = lean_ctor_get(v_ver_2040_, 0);
v_specialDescr_2066_ = lean_ctor_get(v_ver_2040_, 1);
v___x_2067_ = lean_string_dec_eq(v_specialDescr_2066_, v___x_2063_);
if (v___x_2067_ == 0)
{
uint8_t v___x_2068_; 
v___x_2068_ = l_Lake_instDecidableEqSemVerCore_decEq(v_toSemVerCore_2065_, v_toSemVerCore_2061_);
if (v___x_2068_ == 0)
{
return v___x_2068_;
}
else
{
switch(v_op_2041_)
{
case 0:
{
uint8_t v___x_2069_; 
v___x_2069_ = lean_string_dec_lt(v_specialDescr_2062_, v_specialDescr_2066_);
return v___x_2069_;
}
case 1:
{
uint8_t v___x_2070_; 
v___x_2070_ = l_String_decLE(v_specialDescr_2062_, v_specialDescr_2066_);
return v___x_2070_;
}
case 2:
{
uint8_t v___x_2071_; 
v___x_2071_ = lean_string_dec_lt(v_specialDescr_2066_, v_specialDescr_2062_);
return v___x_2071_;
}
case 3:
{
uint8_t v___x_2072_; 
v___x_2072_ = l_String_decLE(v_specialDescr_2066_, v_specialDescr_2062_);
return v___x_2072_;
}
case 4:
{
uint8_t v___x_2073_; 
v___x_2073_ = lean_string_dec_eq(v_specialDescr_2062_, v_specialDescr_2066_);
return v___x_2073_;
}
default: 
{
uint8_t v___x_2074_; 
v___x_2074_ = lean_string_dec_eq(v_specialDescr_2062_, v_specialDescr_2066_);
if (v___x_2074_ == 0)
{
return v___x_2068_;
}
else
{
return v___x_2067_;
}
}
}
}
}
else
{
return v_includeSuffixes_2042_;
}
}
else
{
v_ver_2044_ = v_ver_2039_;
goto v___jp_2043_;
}
}
else
{
v_ver_2044_ = v_ver_2039_;
goto v___jp_2043_;
}
v___jp_2043_:
{
switch(v_op_2041_)
{
case 0:
{
uint8_t v___x_2045_; 
v___x_2045_ = l_Lake_StdVer_compare(v_ver_2044_, v_ver_2040_);
if (v___x_2045_ == 0)
{
uint8_t v___x_2046_; 
v___x_2046_ = 1;
return v___x_2046_;
}
else
{
uint8_t v___x_2047_; 
v___x_2047_ = 0;
return v___x_2047_;
}
}
case 1:
{
uint8_t v___x_2048_; 
v___x_2048_ = l_Lake_StdVer_compare(v_ver_2044_, v_ver_2040_);
if (v___x_2048_ == 2)
{
uint8_t v___x_2049_; 
v___x_2049_ = 0;
return v___x_2049_;
}
else
{
uint8_t v___x_2050_; 
v___x_2050_ = 1;
return v___x_2050_;
}
}
case 2:
{
uint8_t v___x_2051_; 
v___x_2051_ = l_Lake_StdVer_compare(v_ver_2040_, v_ver_2044_);
if (v___x_2051_ == 0)
{
uint8_t v___x_2052_; 
v___x_2052_ = 1;
return v___x_2052_;
}
else
{
uint8_t v___x_2053_; 
v___x_2053_ = 0;
return v___x_2053_;
}
}
case 3:
{
uint8_t v___x_2054_; 
v___x_2054_ = l_Lake_StdVer_compare(v_ver_2040_, v_ver_2044_);
if (v___x_2054_ == 2)
{
uint8_t v___x_2055_; 
v___x_2055_ = 0;
return v___x_2055_;
}
else
{
uint8_t v___x_2056_; 
v___x_2056_ = 1;
return v___x_2056_;
}
}
case 4:
{
uint8_t v___x_2057_; 
v___x_2057_ = l_Lake_instDecidableEqStdVer_decEq(v_ver_2044_, v_ver_2040_);
return v___x_2057_;
}
default: 
{
uint8_t v___x_2058_; 
v___x_2058_ = l_Lake_instDecidableEqStdVer_decEq(v_ver_2044_, v_ver_2040_);
if (v___x_2058_ == 0)
{
uint8_t v___x_2059_; 
v___x_2059_ = 1;
return v___x_2059_;
}
else
{
uint8_t v___x_2060_; 
v___x_2060_ = 0;
return v___x_2060_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_test___boxed(lean_object* v_self_2075_, lean_object* v_ver_2076_){
_start:
{
uint8_t v_res_2077_; lean_object* v_r_2078_; 
v_res_2077_ = l_Lake_VerComparator_test(v_self_2075_, v_ver_2076_);
lean_dec_ref(v_ver_2076_);
lean_dec_ref(v_self_2075_);
v_r_2078_ = lean_box(v_res_2077_);
return v_r_2078_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_toString(lean_object* v_self_2079_){
_start:
{
lean_object* v_ver_2080_; uint8_t v_op_2081_; uint8_t v_includeSuffixes_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v_ver_2080_ = lean_ctor_get(v_self_2079_, 0);
v_op_2081_ = lean_ctor_get_uint8(v_self_2079_, sizeof(void*)*1);
v_includeSuffixes_2082_ = lean_ctor_get_uint8(v_self_2079_, sizeof(void*)*1 + 1);
v___x_2083_ = l_Lake_ComparatorOp_toString(v_op_2081_);
v___x_2084_ = l_Lake_StdVer_toString(v_ver_2080_);
v___x_2085_ = lean_string_append(v___x_2083_, v___x_2084_);
lean_dec_ref(v___x_2084_);
if (v_includeSuffixes_2082_ == 0)
{
return v___x_2085_;
}
else
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2086_ = ((lean_object*)(l_Lake_StdVer_toString___closed__0));
v___x_2087_ = lean_string_append(v___x_2085_, v___x_2086_);
return v___x_2087_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerComparator_toString___boxed(lean_object* v_self_2088_){
_start:
{
lean_object* v_res_2089_; 
v_res_2089_ = l_Lake_VerComparator_toString(v_self_2088_);
lean_dec_ref(v_self_2088_);
return v_res_2089_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_x_2092_, lean_object* v_x_2093_, lean_object* v_x_2094_){
_start:
{
if (lean_obj_tag(v_x_2094_) == 0)
{
lean_dec(v_x_2092_);
return v_x_2093_;
}
else
{
lean_object* v_head_2095_; lean_object* v_tail_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2106_; 
v_head_2095_ = lean_ctor_get(v_x_2094_, 0);
v_tail_2096_ = lean_ctor_get(v_x_2094_, 1);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_x_2094_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2098_ = v_x_2094_;
v_isShared_2099_ = v_isSharedCheck_2106_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_tail_2096_);
lean_inc(v_head_2095_);
lean_dec(v_x_2094_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2106_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v___x_2101_; 
lean_inc(v_x_2092_);
if (v_isShared_2099_ == 0)
{
lean_ctor_set_tag(v___x_2098_, 5);
lean_ctor_set(v___x_2098_, 1, v_x_2092_);
lean_ctor_set(v___x_2098_, 0, v_x_2093_);
v___x_2101_ = v___x_2098_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_x_2093_);
lean_ctor_set(v_reuseFailAlloc_2105_, 1, v_x_2092_);
v___x_2101_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2102_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2095_);
v___x_2103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2101_);
lean_ctor_set(v___x_2103_, 1, v___x_2102_);
v_x_2093_ = v___x_2103_;
v_x_2094_ = v_tail_2096_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_2107_, lean_object* v_x_2108_, lean_object* v_x_2109_){
_start:
{
if (lean_obj_tag(v_x_2109_) == 0)
{
lean_dec(v_x_2107_);
return v_x_2108_;
}
else
{
lean_object* v_head_2110_; lean_object* v_tail_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2121_; 
v_head_2110_ = lean_ctor_get(v_x_2109_, 0);
v_tail_2111_ = lean_ctor_get(v_x_2109_, 1);
v_isSharedCheck_2121_ = !lean_is_exclusive(v_x_2109_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2113_ = v_x_2109_;
v_isShared_2114_ = v_isSharedCheck_2121_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_tail_2111_);
lean_inc(v_head_2110_);
lean_dec(v_x_2109_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2121_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2116_; 
lean_inc(v_x_2107_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set_tag(v___x_2113_, 5);
lean_ctor_set(v___x_2113_, 1, v_x_2107_);
lean_ctor_set(v___x_2113_, 0, v_x_2108_);
v___x_2116_ = v___x_2113_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_x_2108_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v_x_2107_);
v___x_2116_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2117_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2110_);
v___x_2118_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2116_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
v___x_2119_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2_spec__4(v_x_2107_, v___x_2118_, v_tail_2111_);
return v___x_2119_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1(lean_object* v_x_2122_, lean_object* v_x_2123_){
_start:
{
if (lean_obj_tag(v_x_2122_) == 0)
{
lean_object* v___x_2124_; 
lean_dec(v_x_2123_);
v___x_2124_ = lean_box(0);
return v___x_2124_;
}
else
{
lean_object* v_tail_2125_; 
v_tail_2125_ = lean_ctor_get(v_x_2122_, 1);
if (lean_obj_tag(v_tail_2125_) == 0)
{
lean_object* v_head_2126_; lean_object* v___x_2127_; 
lean_dec(v_x_2123_);
v_head_2126_ = lean_ctor_get(v_x_2122_, 0);
lean_inc(v_head_2126_);
lean_dec_ref_known(v_x_2122_, 2);
v___x_2127_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2126_);
return v___x_2127_;
}
else
{
lean_object* v_head_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; 
lean_inc_ref(v_tail_2125_);
v_head_2128_ = lean_ctor_get(v_x_2122_, 0);
lean_inc(v_head_2128_);
lean_dec_ref_known(v_x_2122_, 2);
v___x_2129_ = l_Lake_instReprVerComparator_repr___redArg(v_head_2128_);
v___x_2130_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1_spec__2(v_x_2123_, v___x_2129_, v_tail_2125_);
return v___x_2130_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2136_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__0));
v___x_2137_ = lean_string_length(v___x_2136_);
return v___x_2137_;
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2138_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3, &l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3_once, _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__3);
v___x_2139_ = lean_nat_to_int(v___x_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(lean_object* v_xs_2147_){
_start:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; uint8_t v___x_2150_; 
v___x_2148_ = lean_array_get_size(v_xs_2147_);
v___x_2149_ = lean_unsigned_to_nat(0u);
v___x_2150_ = lean_nat_dec_eq(v___x_2148_, v___x_2149_);
if (v___x_2150_ == 0)
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2151_ = lean_array_to_list(v_xs_2147_);
v___x_2152_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1));
v___x_2153_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0_spec__1(v___x_2151_, v___x_2152_);
v___x_2154_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4);
v___x_2155_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5));
v___x_2156_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
lean_ctor_set(v___x_2156_, 1, v___x_2153_);
v___x_2157_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6));
v___x_2158_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2156_);
lean_ctor_set(v___x_2158_, 1, v___x_2157_);
v___x_2159_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2154_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = l_Std_Format_fill(v___x_2159_);
return v___x_2160_;
}
else
{
lean_object* v___x_2161_; 
lean_dec_ref(v_xs_2147_);
v___x_2161_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8));
return v___x_2161_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1_spec__3(lean_object* v_x_2162_, lean_object* v_x_2163_, lean_object* v_x_2164_){
_start:
{
if (lean_obj_tag(v_x_2164_) == 0)
{
lean_dec(v_x_2162_);
return v_x_2163_;
}
else
{
lean_object* v_head_2165_; lean_object* v_tail_2166_; lean_object* v___x_2168_; uint8_t v_isShared_2169_; uint8_t v_isSharedCheck_2176_; 
v_head_2165_ = lean_ctor_get(v_x_2164_, 0);
v_tail_2166_ = lean_ctor_get(v_x_2164_, 1);
v_isSharedCheck_2176_ = !lean_is_exclusive(v_x_2164_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2168_ = v_x_2164_;
v_isShared_2169_ = v_isSharedCheck_2176_;
goto v_resetjp_2167_;
}
else
{
lean_inc(v_tail_2166_);
lean_inc(v_head_2165_);
lean_dec(v_x_2164_);
v___x_2168_ = lean_box(0);
v_isShared_2169_ = v_isSharedCheck_2176_;
goto v_resetjp_2167_;
}
v_resetjp_2167_:
{
lean_object* v___x_2171_; 
lean_inc(v_x_2162_);
if (v_isShared_2169_ == 0)
{
lean_ctor_set_tag(v___x_2168_, 5);
lean_ctor_set(v___x_2168_, 1, v_x_2162_);
lean_ctor_set(v___x_2168_, 0, v_x_2163_);
v___x_2171_ = v___x_2168_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_x_2163_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_x_2162_);
v___x_2171_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2172_ = l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(v_head_2165_);
v___x_2173_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2171_);
lean_ctor_set(v___x_2173_, 1, v___x_2172_);
v_x_2163_ = v___x_2173_;
v_x_2164_ = v_tail_2166_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1(lean_object* v_x_2177_, lean_object* v_x_2178_){
_start:
{
if (lean_obj_tag(v_x_2177_) == 0)
{
lean_object* v___x_2179_; 
lean_dec(v_x_2178_);
v___x_2179_ = lean_box(0);
return v___x_2179_;
}
else
{
lean_object* v_tail_2180_; 
v_tail_2180_ = lean_ctor_get(v_x_2177_, 1);
if (lean_obj_tag(v_tail_2180_) == 0)
{
lean_object* v_head_2181_; lean_object* v___x_2182_; 
lean_dec(v_x_2178_);
v_head_2181_ = lean_ctor_get(v_x_2177_, 0);
lean_inc(v_head_2181_);
lean_dec_ref_known(v_x_2177_, 2);
v___x_2182_ = l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(v_head_2181_);
return v___x_2182_;
}
else
{
lean_object* v_head_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
lean_inc_ref(v_tail_2180_);
v_head_2183_ = lean_ctor_get(v_x_2177_, 0);
lean_inc(v_head_2183_);
lean_dec_ref_known(v_x_2177_, 2);
v___x_2184_ = l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0(v_head_2183_);
v___x_2185_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1_spec__3(v_x_2178_, v___x_2184_, v_tail_2180_);
return v___x_2185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lake_instReprVerRange_repr_spec__0(lean_object* v_xs_2186_){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; uint8_t v___x_2189_; 
v___x_2187_ = lean_array_get_size(v_xs_2186_);
v___x_2188_ = lean_unsigned_to_nat(0u);
v___x_2189_ = lean_nat_dec_eq(v___x_2187_, v___x_2188_);
if (v___x_2189_ == 0)
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v___x_2190_ = lean_array_to_list(v_xs_2186_);
v___x_2191_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__1));
v___x_2192_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__1(v___x_2190_, v___x_2191_);
v___x_2193_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__4);
v___x_2194_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__5));
v___x_2195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2194_);
lean_ctor_set(v___x_2195_, 1, v___x_2192_);
v___x_2196_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__6));
v___x_2197_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___x_2195_);
lean_ctor_set(v___x_2197_, 1, v___x_2196_);
v___x_2198_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2193_);
lean_ctor_set(v___x_2198_, 1, v___x_2197_);
v___x_2199_ = l_Std_Format_fill(v___x_2198_);
return v___x_2199_;
}
else
{
lean_object* v___x_2200_; 
lean_dec_ref(v_xs_2186_);
v___x_2200_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lake_instReprVerRange_repr_spec__0_spec__0___closed__8));
return v___x_2200_;
}
}
}
static lean_object* _init_l_Lake_instReprVerRange_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2210_ = lean_unsigned_to_nat(12u);
v___x_2211_ = lean_nat_to_int(v___x_2210_);
return v___x_2211_;
}
}
static lean_object* _init_l_Lake_instReprVerRange_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_unsigned_to_nat(11u);
v___x_2216_ = lean_nat_to_int(v___x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr___redArg(lean_object* v_x_2217_){
_start:
{
lean_object* v_toString_2218_; lean_object* v_clauses_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2253_; 
v_toString_2218_ = lean_ctor_get(v_x_2217_, 0);
v_clauses_2219_ = lean_ctor_get(v_x_2217_, 1);
v_isSharedCheck_2253_ = !lean_is_exclusive(v_x_2217_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2221_ = v_x_2217_;
v_isShared_2222_ = v_isSharedCheck_2253_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_clauses_2219_);
lean_inc(v_toString_2218_);
lean_dec(v_x_2217_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2253_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2229_; 
v___x_2223_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__5));
v___x_2224_ = ((lean_object*)(l_Lake_instReprVerRange_repr___redArg___closed__3));
v___x_2225_ = lean_obj_once(&l_Lake_instReprVerRange_repr___redArg___closed__4, &l_Lake_instReprVerRange_repr___redArg___closed__4_once, _init_l_Lake_instReprVerRange_repr___redArg___closed__4);
v___x_2226_ = l_String_quote(v_toString_2218_);
v___x_2227_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2226_);
if (v_isShared_2222_ == 0)
{
lean_ctor_set_tag(v___x_2221_, 4);
lean_ctor_set(v___x_2221_, 1, v___x_2227_);
lean_ctor_set(v___x_2221_, 0, v___x_2225_);
v___x_2229_ = v___x_2221_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v___x_2225_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v___x_2227_);
v___x_2229_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
uint8_t v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2230_ = 0;
v___x_2231_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2231_, 0, v___x_2229_);
lean_ctor_set_uint8(v___x_2231_, sizeof(void*)*1, v___x_2230_);
v___x_2232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2232_, 0, v___x_2224_);
lean_ctor_set(v___x_2232_, 1, v___x_2231_);
v___x_2233_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__9));
v___x_2234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2232_);
lean_ctor_set(v___x_2234_, 1, v___x_2233_);
v___x_2235_ = lean_box(1);
v___x_2236_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2234_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
v___x_2237_ = ((lean_object*)(l_Lake_instReprVerRange_repr___redArg___closed__6));
v___x_2238_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2236_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
v___x_2239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2238_);
lean_ctor_set(v___x_2239_, 1, v___x_2223_);
v___x_2240_ = lean_obj_once(&l_Lake_instReprVerRange_repr___redArg___closed__7, &l_Lake_instReprVerRange_repr___redArg___closed__7_once, _init_l_Lake_instReprVerRange_repr___redArg___closed__7);
v___x_2241_ = l_Array_repr___at___00Lake_instReprVerRange_repr_spec__0(v_clauses_2219_);
v___x_2242_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2242_, 0, v___x_2240_);
lean_ctor_set(v___x_2242_, 1, v___x_2241_);
v___x_2243_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2243_, 0, v___x_2242_);
lean_ctor_set_uint8(v___x_2243_, sizeof(void*)*1, v___x_2230_);
v___x_2244_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2239_);
lean_ctor_set(v___x_2244_, 1, v___x_2243_);
v___x_2245_ = lean_obj_once(&l_Lake_instReprSemVerCore_repr___redArg___closed__16, &l_Lake_instReprSemVerCore_repr___redArg___closed__16_once, _init_l_Lake_instReprSemVerCore_repr___redArg___closed__16);
v___x_2246_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__17));
v___x_2247_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2246_);
lean_ctor_set(v___x_2247_, 1, v___x_2244_);
v___x_2248_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__18));
v___x_2249_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2247_);
lean_ctor_set(v___x_2249_, 1, v___x_2248_);
v___x_2250_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2245_);
lean_ctor_set(v___x_2250_, 1, v___x_2249_);
v___x_2251_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
lean_ctor_set_uint8(v___x_2251_, sizeof(void*)*1, v___x_2230_);
return v___x_2251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr(lean_object* v_x_2254_, lean_object* v_prec_2255_){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = l_Lake_instReprVerRange_repr___redArg(v_x_2254_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerRange_repr___boxed(lean_object* v_x_2257_, lean_object* v_prec_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l_Lake_instReprVerRange_repr(v_x_2257_, v_prec_2258_);
lean_dec(v_prec_2258_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_instToString___lam__0(lean_object* v_self_2269_){
_start:
{
lean_object* v_toString_2270_; 
v_toString_2270_ = lean_ctor_get(v_self_2269_, 0);
lean_inc_ref(v_toString_2270_);
return v_toString_2270_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_instToString___lam__0___boxed(lean_object* v_self_2271_){
_start:
{
lean_object* v_res_2272_; 
v_res_2272_ = l_Lake_VerRange_instToString___lam__0(v_self_2271_);
lean_dec_ref(v_self_2271_);
return v_res_2272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(lean_object* v_as_2276_, size_t v_i_2277_, size_t v_stop_2278_, lean_object* v_b_2279_){
_start:
{
uint8_t v___x_2280_; 
v___x_2280_ = lean_usize_dec_eq(v_i_2277_, v_stop_2278_);
if (v___x_2280_ == 0)
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; size_t v___x_2286_; size_t v___x_2287_; 
v___x_2281_ = lean_array_uget_borrowed(v_as_2276_, v_i_2277_);
v___x_2282_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___closed__0));
v___x_2283_ = lean_string_append(v_b_2279_, v___x_2282_);
v___x_2284_ = l_Lake_VerComparator_toString(v___x_2281_);
v___x_2285_ = lean_string_append(v___x_2283_, v___x_2284_);
lean_dec_ref(v___x_2284_);
v___x_2286_ = ((size_t)1ULL);
v___x_2287_ = lean_usize_add(v_i_2277_, v___x_2286_);
v_i_2277_ = v___x_2287_;
v_b_2279_ = v___x_2285_;
goto _start;
}
else
{
return v_b_2279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0___boxed(lean_object* v_as_2289_, lean_object* v_i_2290_, lean_object* v_stop_2291_, lean_object* v_b_2292_){
_start:
{
size_t v_i_boxed_2293_; size_t v_stop_boxed_2294_; lean_object* v_res_2295_; 
v_i_boxed_2293_ = lean_unbox_usize(v_i_2290_);
lean_dec(v_i_2290_);
v_stop_boxed_2294_ = lean_unbox_usize(v_stop_2291_);
lean_dec(v_stop_2291_);
v_res_2295_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(v_as_2289_, v_i_boxed_2293_, v_stop_boxed_2294_, v_b_2292_);
lean_dec_ref(v_as_2289_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(lean_object* v_ands_2297_){
_start:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; uint8_t v___x_2300_; 
v___x_2298_ = lean_array_get_size(v_ands_2297_);
v___x_2299_ = lean_unsigned_to_nat(0u);
v___x_2300_ = lean_nat_dec_eq(v___x_2298_, v___x_2299_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; uint8_t v___x_2304_; 
v___x_2301_ = lean_array_fget_borrowed(v_ands_2297_, v___x_2299_);
v___x_2302_ = l_Lake_VerComparator_toString(v___x_2301_);
v___x_2303_ = lean_unsigned_to_nat(1u);
v___x_2304_ = lean_nat_dec_lt(v___x_2303_, v___x_2298_);
if (v___x_2304_ == 0)
{
return v___x_2302_;
}
else
{
size_t v___x_2305_; size_t v___x_2306_; lean_object* v___x_2307_; 
v___x_2305_ = ((size_t)1ULL);
v___x_2306_ = lean_usize_of_nat(v___x_2298_);
v___x_2307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds_spec__0(v_ands_2297_, v___x_2305_, v___x_2306_, v___x_2302_);
return v___x_2307_;
}
}
else
{
lean_object* v___x_2308_; 
v___x_2308_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___closed__0));
return v___x_2308_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds___boxed(lean_object* v_ands_2309_){
_start:
{
lean_object* v_res_2310_; 
v_res_2310_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(v_ands_2309_);
lean_dec_ref(v_ands_2309_);
return v_res_2310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(lean_object* v_as_2312_, size_t v_i_2313_, size_t v_stop_2314_, lean_object* v_b_2315_){
_start:
{
uint8_t v___x_2316_; 
v___x_2316_ = lean_usize_dec_eq(v_i_2313_, v_stop_2314_);
if (v___x_2316_ == 0)
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; size_t v___x_2322_; size_t v___x_2323_; 
v___x_2317_ = lean_array_uget_borrowed(v_as_2312_, v_i_2313_);
v___x_2318_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___closed__0));
v___x_2319_ = lean_string_append(v_b_2315_, v___x_2318_);
v___x_2320_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(v___x_2317_);
v___x_2321_ = lean_string_append(v___x_2319_, v___x_2320_);
lean_dec_ref(v___x_2320_);
v___x_2322_ = ((size_t)1ULL);
v___x_2323_ = lean_usize_add(v_i_2313_, v___x_2322_);
v_i_2313_ = v___x_2323_;
v_b_2315_ = v___x_2321_;
goto _start;
}
else
{
return v_b_2315_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0___boxed(lean_object* v_as_2325_, lean_object* v_i_2326_, lean_object* v_stop_2327_, lean_object* v_b_2328_){
_start:
{
size_t v_i_boxed_2329_; size_t v_stop_boxed_2330_; lean_object* v_res_2331_; 
v_i_boxed_2329_ = lean_unbox_usize(v_i_2326_);
lean_dec(v_i_2326_);
v_stop_boxed_2330_ = lean_unbox_usize(v_stop_2327_);
lean_dec(v_stop_2327_);
v_res_2331_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(v_as_2325_, v_i_boxed_2329_, v_stop_boxed_2330_, v_b_2328_);
lean_dec_ref(v_as_2325_);
return v_res_2331_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(lean_object* v_ors_2332_){
_start:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; uint8_t v___x_2335_; 
v___x_2333_ = lean_array_get_size(v_ors_2332_);
v___x_2334_ = lean_unsigned_to_nat(0u);
v___x_2335_ = lean_nat_dec_eq(v___x_2333_, v___x_2334_);
if (v___x_2335_ == 0)
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; uint8_t v___x_2339_; 
v___x_2336_ = lean_array_fget_borrowed(v_ors_2332_, v___x_2334_);
v___x_2337_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtAnds(v___x_2336_);
v___x_2338_ = lean_unsigned_to_nat(1u);
v___x_2339_ = lean_nat_dec_lt(v___x_2338_, v___x_2333_);
if (v___x_2339_ == 0)
{
return v___x_2337_;
}
else
{
size_t v___x_2340_; size_t v___x_2341_; lean_object* v___x_2342_; 
v___x_2340_ = ((size_t)1ULL);
v___x_2341_ = lean_usize_of_nat(v___x_2333_);
v___x_2342_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs_spec__0(v_ors_2332_, v___x_2340_, v___x_2341_, v___x_2337_);
return v___x_2342_;
}
}
else
{
lean_object* v___x_2343_; 
v___x_2343_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
return v___x_2343_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs___boxed(lean_object* v_ors_2344_){
_start:
{
lean_object* v_res_2345_; 
v_res_2345_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(v_ors_2344_);
lean_dec_ref(v_ors_2344_);
return v_res_2345_;
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_ofClauses(lean_object* v_clauses_2346_){
_start:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; 
v___x_2347_ = l___private_Lake_Util_Version_0__Lake_VerRange_ofClauses_fmtOrs(v_clauses_2346_);
v___x_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2348_, 0, v___x_2347_);
lean_ctor_set(v___x_2348_, 1, v_clauses_2346_);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_appendRange(lean_object* v_ands_2349_, lean_object* v_minVer_2350_, lean_object* v_maxVer_2351_, lean_object* v_specialDescr_2352_){
_start:
{
lean_object* v_minVer_2353_; lean_object* v___x_2354_; lean_object* v_maxVer_2355_; uint8_t v___x_2356_; uint8_t v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; uint8_t v___x_2360_; uint8_t v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
v_minVer_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2353_, 0, v_minVer_2350_);
lean_ctor_set(v_minVer_2353_, 1, v_specialDescr_2352_);
v___x_2354_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2355_, 0, v_maxVer_2351_);
lean_ctor_set(v_maxVer_2355_, 1, v___x_2354_);
v___x_2356_ = 3;
v___x_2357_ = 0;
v___x_2358_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2358_, 0, v_minVer_2353_);
lean_ctor_set_uint8(v___x_2358_, sizeof(void*)*1, v___x_2356_);
lean_ctor_set_uint8(v___x_2358_, sizeof(void*)*1 + 1, v___x_2357_);
v___x_2359_ = lean_array_push(v_ands_2349_, v___x_2358_);
v___x_2360_ = 0;
v___x_2361_ = 1;
v___x_2362_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2362_, 0, v_maxVer_2355_);
lean_ctor_set_uint8(v___x_2362_, sizeof(void*)*1, v___x_2360_);
lean_ctor_set_uint8(v___x_2362_, sizeof(void*)*1 + 1, v___x_2361_);
v___x_2363_ = lean_array_push(v___x_2359_, v___x_2362_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde(lean_object* v_s_2366_, lean_object* v_ands_2367_, lean_object* v_a_2368_){
_start:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v_a_2372_; lean_object* v_a_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2544_; 
v___x_2369_ = lean_unsigned_to_nat(0u);
v___x_2370_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_2368_);
lean_inc_ref(v_s_2366_);
v___x_2371_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_2366_, v___x_2370_, v_a_2368_, v_a_2368_);
v_a_2372_ = lean_ctor_get(v___x_2371_, 0);
v_a_2373_ = lean_ctor_get(v___x_2371_, 1);
v_isSharedCheck_2544_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2544_ == 0)
{
v___x_2375_ = v___x_2371_;
v_isShared_2376_ = v_isSharedCheck_2544_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_a_2373_);
lean_inc(v_a_2372_);
lean_dec(v___x_2371_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2544_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v___x_2377_; 
v___x_2377_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_2366_, v_a_2373_);
lean_dec_ref(v_s_2366_);
if (lean_obj_tag(v___x_2377_) == 0)
{
lean_object* v_a_2378_; lean_object* v_a_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2534_; 
v_a_2378_ = lean_ctor_get(v___x_2377_, 0);
v_a_2379_ = lean_ctor_get(v___x_2377_, 1);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2534_ == 0)
{
v___x_2381_ = v___x_2377_;
v_isShared_2382_ = v_isSharedCheck_2534_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_a_2379_);
lean_inc(v_a_2378_);
lean_dec(v___x_2377_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2534_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; uint8_t v___x_2385_; 
v___x_2383_ = lean_array_get_size(v_a_2372_);
v___x_2384_ = lean_unsigned_to_nat(1u);
v___x_2385_ = lean_nat_dec_eq(v___x_2383_, v___x_2384_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; uint8_t v___x_2387_; 
v___x_2386_ = lean_unsigned_to_nat(2u);
v___x_2387_ = lean_nat_dec_eq(v___x_2383_, v___x_2386_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; uint8_t v___x_2389_; 
v___x_2388_ = lean_unsigned_to_nat(3u);
v___x_2389_ = lean_nat_dec_eq(v___x_2383_, v___x_2388_);
if (v___x_2389_ == 0)
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2396_; 
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec(v_a_2372_);
lean_dec_ref(v_ands_2367_);
v___x_2390_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__0));
v___x_2391_ = l_Nat_reprFast(v___x_2383_);
v___x_2392_ = lean_string_append(v___x_2390_, v___x_2391_);
lean_dec_ref(v___x_2391_);
v___x_2393_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1));
v___x_2394_ = lean_string_append(v___x_2392_, v___x_2393_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2394_);
v___x_2396_ = v___x_2381_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2397_, 1, v_a_2379_);
v___x_2396_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
return v___x_2396_;
}
}
else
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2398_ = lean_array_fget_borrowed(v_a_2372_, v___x_2369_);
lean_inc(v___x_2398_);
v___x_2399_ = lean_string_slice_to_nat(v___x_2398_);
if (lean_obj_tag(v___x_2399_) == 1)
{
lean_object* v_val_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; 
v_val_2400_ = lean_ctor_get(v___x_2399_, 0);
lean_inc(v_val_2400_);
lean_dec_ref_known(v___x_2399_, 1);
v___x_2401_ = lean_array_fget_borrowed(v_a_2372_, v___x_2384_);
lean_inc(v___x_2401_);
v___x_2402_ = lean_string_slice_to_nat(v___x_2401_);
if (lean_obj_tag(v___x_2402_) == 1)
{
lean_object* v_val_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
v_val_2403_ = lean_ctor_get(v___x_2402_, 0);
lean_inc(v_val_2403_);
lean_dec_ref_known(v___x_2402_, 1);
v___x_2404_ = lean_array_fget(v_a_2372_, v___x_2386_);
lean_dec(v_a_2372_);
lean_inc(v___x_2404_);
v___x_2405_ = lean_string_slice_to_nat(v___x_2404_);
if (lean_obj_tag(v___x_2405_) == 1)
{
lean_object* v_val_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v_minVer_2411_; 
lean_dec(v___x_2404_);
v_val_2406_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_val_2406_);
lean_dec_ref_known(v___x_2405_, 1);
lean_inc(v_val_2403_);
lean_inc(v_val_2400_);
v___x_2407_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2407_, 0, v_val_2400_);
lean_ctor_set(v___x_2407_, 1, v_val_2403_);
lean_ctor_set(v___x_2407_, 2, v_val_2406_);
v___x_2408_ = lean_nat_add(v_val_2403_, v___x_2384_);
lean_dec(v_val_2403_);
v___x_2409_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2409_, 0, v_val_2400_);
lean_ctor_set(v___x_2409_, 1, v___x_2408_);
lean_ctor_set(v___x_2409_, 2, v___x_2369_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 1, v_a_2378_);
lean_ctor_set(v___x_2375_, 0, v___x_2407_);
v_minVer_2411_ = v___x_2375_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v___x_2407_);
lean_ctor_set(v_reuseFailAlloc_2423_, 1, v_a_2378_);
v_minVer_2411_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
lean_object* v___x_2412_; lean_object* v_maxVer_2413_; uint8_t v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2421_; 
v___x_2412_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2413_, 0, v___x_2409_);
lean_ctor_set(v_maxVer_2413_, 1, v___x_2412_);
v___x_2414_ = 3;
v___x_2415_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2415_, 0, v_minVer_2411_);
lean_ctor_set_uint8(v___x_2415_, sizeof(void*)*1, v___x_2414_);
lean_ctor_set_uint8(v___x_2415_, sizeof(void*)*1 + 1, v___x_2387_);
v___x_2416_ = lean_array_push(v_ands_2367_, v___x_2415_);
v___x_2417_ = 0;
v___x_2418_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2418_, 0, v_maxVer_2413_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*1, v___x_2417_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*1 + 1, v___x_2389_);
v___x_2419_ = lean_array_push(v___x_2416_, v___x_2418_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 0, v___x_2419_);
v___x_2421_ = v___x_2381_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v___x_2419_);
lean_ctor_set(v_reuseFailAlloc_2422_, 1, v_a_2379_);
v___x_2421_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
return v___x_2421_;
}
}
}
else
{
lean_object* v_str_2424_; lean_object* v_startInclusive_2425_; lean_object* v_endExclusive_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2433_; 
lean_dec(v___x_2405_);
lean_dec(v_val_2403_);
lean_dec(v_val_2400_);
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec_ref(v_ands_2367_);
v_str_2424_ = lean_ctor_get(v___x_2404_, 0);
lean_inc_ref(v_str_2424_);
v_startInclusive_2425_ = lean_ctor_get(v___x_2404_, 1);
lean_inc(v_startInclusive_2425_);
v_endExclusive_2426_ = lean_ctor_get(v___x_2404_, 2);
lean_inc(v_endExclusive_2426_);
lean_dec(v___x_2404_);
v___x_2427_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3));
v___x_2428_ = lean_string_utf8_extract_fast(v_str_2424_, v_startInclusive_2425_, v_endExclusive_2426_);
lean_dec(v_endExclusive_2426_);
lean_dec(v_startInclusive_2425_);
lean_dec_ref(v_str_2424_);
v___x_2429_ = lean_string_append(v___x_2427_, v___x_2428_);
lean_dec_ref(v___x_2428_);
v___x_2430_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2431_ = lean_string_append(v___x_2429_, v___x_2430_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2431_);
v___x_2433_ = v___x_2381_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v___x_2431_);
lean_ctor_set(v_reuseFailAlloc_2434_, 1, v_a_2379_);
v___x_2433_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
return v___x_2433_;
}
}
}
else
{
lean_object* v_str_2435_; lean_object* v_startInclusive_2436_; lean_object* v_endExclusive_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2444_; 
lean_inc(v___x_2401_);
lean_dec(v___x_2402_);
lean_dec(v_val_2400_);
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec(v_a_2372_);
lean_dec_ref(v_ands_2367_);
v_str_2435_ = lean_ctor_get(v___x_2401_, 0);
lean_inc_ref(v_str_2435_);
v_startInclusive_2436_ = lean_ctor_get(v___x_2401_, 1);
lean_inc(v_startInclusive_2436_);
v_endExclusive_2437_ = lean_ctor_get(v___x_2401_, 2);
lean_inc(v_endExclusive_2437_);
lean_dec(v___x_2401_);
v___x_2438_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2439_ = lean_string_utf8_extract_fast(v_str_2435_, v_startInclusive_2436_, v_endExclusive_2437_);
lean_dec(v_endExclusive_2437_);
lean_dec(v_startInclusive_2436_);
lean_dec_ref(v_str_2435_);
v___x_2440_ = lean_string_append(v___x_2438_, v___x_2439_);
lean_dec_ref(v___x_2439_);
v___x_2441_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2442_ = lean_string_append(v___x_2440_, v___x_2441_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2442_);
v___x_2444_ = v___x_2381_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2445_; 
v_reuseFailAlloc_2445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2445_, 0, v___x_2442_);
lean_ctor_set(v_reuseFailAlloc_2445_, 1, v_a_2379_);
v___x_2444_ = v_reuseFailAlloc_2445_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
return v___x_2444_;
}
}
}
else
{
lean_object* v_str_2446_; lean_object* v_startInclusive_2447_; lean_object* v_endExclusive_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2455_; 
lean_inc(v___x_2398_);
lean_dec(v___x_2399_);
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec(v_a_2372_);
lean_dec_ref(v_ands_2367_);
v_str_2446_ = lean_ctor_get(v___x_2398_, 0);
lean_inc_ref(v_str_2446_);
v_startInclusive_2447_ = lean_ctor_get(v___x_2398_, 1);
lean_inc(v_startInclusive_2447_);
v_endExclusive_2448_ = lean_ctor_get(v___x_2398_, 2);
lean_inc(v_endExclusive_2448_);
lean_dec(v___x_2398_);
v___x_2449_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2450_ = lean_string_utf8_extract_fast(v_str_2446_, v_startInclusive_2447_, v_endExclusive_2448_);
lean_dec(v_endExclusive_2448_);
lean_dec(v_startInclusive_2447_);
lean_dec_ref(v_str_2446_);
v___x_2451_ = lean_string_append(v___x_2449_, v___x_2450_);
lean_dec_ref(v___x_2450_);
v___x_2452_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2453_ = lean_string_append(v___x_2451_, v___x_2452_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2453_);
v___x_2455_ = v___x_2381_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2456_; 
v_reuseFailAlloc_2456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2456_, 0, v___x_2453_);
lean_ctor_set(v_reuseFailAlloc_2456_, 1, v_a_2379_);
v___x_2455_ = v_reuseFailAlloc_2456_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
return v___x_2455_;
}
}
}
}
else
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = lean_array_fget_borrowed(v_a_2372_, v___x_2369_);
lean_inc(v___x_2457_);
v___x_2458_ = lean_string_slice_to_nat(v___x_2457_);
if (lean_obj_tag(v___x_2458_) == 1)
{
lean_object* v_val_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; 
v_val_2459_ = lean_ctor_get(v___x_2458_, 0);
lean_inc(v_val_2459_);
lean_dec_ref_known(v___x_2458_, 1);
v___x_2460_ = lean_array_fget(v_a_2372_, v___x_2384_);
lean_dec(v_a_2372_);
lean_inc(v___x_2460_);
v___x_2461_ = lean_string_slice_to_nat(v___x_2460_);
if (lean_obj_tag(v___x_2461_) == 1)
{
lean_object* v_val_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v_minVer_2467_; 
lean_dec(v___x_2460_);
v_val_2462_ = lean_ctor_get(v___x_2461_, 0);
lean_inc_n(v_val_2462_, 2);
lean_dec_ref_known(v___x_2461_, 1);
lean_inc(v_val_2459_);
v___x_2463_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2463_, 0, v_val_2459_);
lean_ctor_set(v___x_2463_, 1, v_val_2462_);
lean_ctor_set(v___x_2463_, 2, v___x_2369_);
v___x_2464_ = lean_nat_add(v_val_2462_, v___x_2384_);
lean_dec(v_val_2462_);
v___x_2465_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2465_, 0, v_val_2459_);
lean_ctor_set(v___x_2465_, 1, v___x_2464_);
lean_ctor_set(v___x_2465_, 2, v___x_2369_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 1, v_a_2378_);
lean_ctor_set(v___x_2375_, 0, v___x_2463_);
v_minVer_2467_ = v___x_2375_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2479_, 1, v_a_2378_);
v_minVer_2467_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
lean_object* v___x_2468_; lean_object* v_maxVer_2469_; uint8_t v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; uint8_t v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2477_; 
v___x_2468_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2469_, 0, v___x_2465_);
lean_ctor_set(v_maxVer_2469_, 1, v___x_2468_);
v___x_2470_ = 3;
v___x_2471_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2471_, 0, v_minVer_2467_);
lean_ctor_set_uint8(v___x_2471_, sizeof(void*)*1, v___x_2470_);
lean_ctor_set_uint8(v___x_2471_, sizeof(void*)*1 + 1, v___x_2385_);
v___x_2472_ = lean_array_push(v_ands_2367_, v___x_2471_);
v___x_2473_ = 0;
v___x_2474_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2474_, 0, v_maxVer_2469_);
lean_ctor_set_uint8(v___x_2474_, sizeof(void*)*1, v___x_2473_);
lean_ctor_set_uint8(v___x_2474_, sizeof(void*)*1 + 1, v___x_2387_);
v___x_2475_ = lean_array_push(v___x_2472_, v___x_2474_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 0, v___x_2475_);
v___x_2477_ = v___x_2381_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2478_; 
v_reuseFailAlloc_2478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2478_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2478_, 1, v_a_2379_);
v___x_2477_ = v_reuseFailAlloc_2478_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
return v___x_2477_;
}
}
}
else
{
lean_object* v_str_2480_; lean_object* v_startInclusive_2481_; lean_object* v_endExclusive_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2489_; 
lean_dec(v___x_2461_);
lean_dec(v_val_2459_);
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec_ref(v_ands_2367_);
v_str_2480_ = lean_ctor_get(v___x_2460_, 0);
lean_inc_ref(v_str_2480_);
v_startInclusive_2481_ = lean_ctor_get(v___x_2460_, 1);
lean_inc(v_startInclusive_2481_);
v_endExclusive_2482_ = lean_ctor_get(v___x_2460_, 2);
lean_inc(v_endExclusive_2482_);
lean_dec(v___x_2460_);
v___x_2483_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2484_ = lean_string_utf8_extract_fast(v_str_2480_, v_startInclusive_2481_, v_endExclusive_2482_);
lean_dec(v_endExclusive_2482_);
lean_dec(v_startInclusive_2481_);
lean_dec_ref(v_str_2480_);
v___x_2485_ = lean_string_append(v___x_2483_, v___x_2484_);
lean_dec_ref(v___x_2484_);
v___x_2486_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2487_ = lean_string_append(v___x_2485_, v___x_2486_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2487_);
v___x_2489_ = v___x_2381_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2490_; 
v_reuseFailAlloc_2490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2490_, 0, v___x_2487_);
lean_ctor_set(v_reuseFailAlloc_2490_, 1, v_a_2379_);
v___x_2489_ = v_reuseFailAlloc_2490_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
return v___x_2489_;
}
}
}
else
{
lean_object* v_str_2491_; lean_object* v_startInclusive_2492_; lean_object* v_endExclusive_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2500_; 
lean_inc(v___x_2457_);
lean_dec(v___x_2458_);
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec(v_a_2372_);
lean_dec_ref(v_ands_2367_);
v_str_2491_ = lean_ctor_get(v___x_2457_, 0);
lean_inc_ref(v_str_2491_);
v_startInclusive_2492_ = lean_ctor_get(v___x_2457_, 1);
lean_inc(v_startInclusive_2492_);
v_endExclusive_2493_ = lean_ctor_get(v___x_2457_, 2);
lean_inc(v_endExclusive_2493_);
lean_dec(v___x_2457_);
v___x_2494_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2495_ = lean_string_utf8_extract_fast(v_str_2491_, v_startInclusive_2492_, v_endExclusive_2493_);
lean_dec(v_endExclusive_2493_);
lean_dec(v_startInclusive_2492_);
lean_dec_ref(v_str_2491_);
v___x_2496_ = lean_string_append(v___x_2494_, v___x_2495_);
lean_dec_ref(v___x_2495_);
v___x_2497_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2498_ = lean_string_append(v___x_2496_, v___x_2497_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2498_);
v___x_2500_ = v___x_2381_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v___x_2498_);
lean_ctor_set(v_reuseFailAlloc_2501_, 1, v_a_2379_);
v___x_2500_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
return v___x_2500_;
}
}
}
}
else
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2502_ = lean_array_fget(v_a_2372_, v___x_2369_);
lean_dec(v_a_2372_);
lean_inc(v___x_2502_);
v___x_2503_ = lean_string_slice_to_nat(v___x_2502_);
if (lean_obj_tag(v___x_2503_) == 1)
{
lean_object* v_val_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v_minVer_2509_; 
lean_dec(v___x_2502_);
v_val_2504_ = lean_ctor_get(v___x_2503_, 0);
lean_inc_n(v_val_2504_, 2);
lean_dec_ref_known(v___x_2503_, 1);
v___x_2505_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2505_, 0, v_val_2504_);
lean_ctor_set(v___x_2505_, 1, v___x_2369_);
lean_ctor_set(v___x_2505_, 2, v___x_2369_);
v___x_2506_ = lean_nat_add(v_val_2504_, v___x_2384_);
lean_dec(v_val_2504_);
v___x_2507_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
lean_ctor_set(v___x_2507_, 1, v___x_2369_);
lean_ctor_set(v___x_2507_, 2, v___x_2369_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 1, v_a_2378_);
lean_ctor_set(v___x_2375_, 0, v___x_2505_);
v_minVer_2509_ = v___x_2375_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v___x_2505_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v_a_2378_);
v_minVer_2509_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
lean_object* v___x_2510_; lean_object* v_maxVer_2511_; uint8_t v___x_2512_; uint8_t v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2520_; 
v___x_2510_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2511_, 0, v___x_2507_);
lean_ctor_set(v_maxVer_2511_, 1, v___x_2510_);
v___x_2512_ = 3;
v___x_2513_ = 0;
v___x_2514_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2514_, 0, v_minVer_2509_);
lean_ctor_set_uint8(v___x_2514_, sizeof(void*)*1, v___x_2512_);
lean_ctor_set_uint8(v___x_2514_, sizeof(void*)*1 + 1, v___x_2513_);
v___x_2515_ = lean_array_push(v_ands_2367_, v___x_2514_);
v___x_2516_ = 0;
v___x_2517_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2517_, 0, v_maxVer_2511_);
lean_ctor_set_uint8(v___x_2517_, sizeof(void*)*1, v___x_2516_);
lean_ctor_set_uint8(v___x_2517_, sizeof(void*)*1 + 1, v___x_2385_);
v___x_2518_ = lean_array_push(v___x_2515_, v___x_2517_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 0, v___x_2518_);
v___x_2520_ = v___x_2381_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2518_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v_a_2379_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
return v___x_2520_;
}
}
}
else
{
lean_object* v_str_2523_; lean_object* v_startInclusive_2524_; lean_object* v_endExclusive_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2532_; 
lean_dec(v___x_2503_);
lean_dec(v_a_2378_);
lean_del_object(v___x_2375_);
lean_dec_ref(v_ands_2367_);
v_str_2523_ = lean_ctor_get(v___x_2502_, 0);
lean_inc_ref(v_str_2523_);
v_startInclusive_2524_ = lean_ctor_get(v___x_2502_, 1);
lean_inc(v_startInclusive_2524_);
v_endExclusive_2525_ = lean_ctor_get(v___x_2502_, 2);
lean_inc(v_endExclusive_2525_);
lean_dec(v___x_2502_);
v___x_2526_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2527_ = lean_string_utf8_extract_fast(v_str_2523_, v_startInclusive_2524_, v_endExclusive_2525_);
lean_dec(v_endExclusive_2525_);
lean_dec(v_startInclusive_2524_);
lean_dec_ref(v_str_2523_);
v___x_2528_ = lean_string_append(v___x_2526_, v___x_2527_);
lean_dec_ref(v___x_2527_);
v___x_2529_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2530_ = lean_string_append(v___x_2528_, v___x_2529_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set_tag(v___x_2381_, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2530_);
v___x_2532_ = v___x_2381_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v___x_2530_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v_a_2379_);
v___x_2532_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
return v___x_2532_;
}
}
}
}
}
else
{
lean_object* v_a_2535_; lean_object* v_a_2536_; lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2543_; 
lean_del_object(v___x_2375_);
lean_dec(v_a_2372_);
lean_dec_ref(v_ands_2367_);
v_a_2535_ = lean_ctor_get(v___x_2377_, 0);
v_a_2536_ = lean_ctor_get(v___x_2377_, 1);
v_isSharedCheck_2543_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2543_ == 0)
{
v___x_2538_ = v___x_2377_;
v_isShared_2539_ = v_isSharedCheck_2543_;
goto v_resetjp_2537_;
}
else
{
lean_inc(v_a_2536_);
lean_inc(v_a_2535_);
lean_dec(v___x_2377_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2543_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
lean_object* v___x_2541_; 
if (v_isShared_2539_ == 0)
{
v___x_2541_ = v___x_2538_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v_a_2535_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_a_2536_);
v___x_2541_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
return v___x_2541_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret(lean_object* v_s_2547_, lean_object* v_ands_2548_, lean_object* v_a_2549_){
_start:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v_a_2553_; lean_object* v_a_2554_; lean_object* v___x_2556_; uint8_t v_isShared_2557_; uint8_t v_isSharedCheck_2776_; 
v___x_2550_ = lean_unsigned_to_nat(0u);
v___x_2551_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_2549_);
lean_inc_ref(v_s_2547_);
v___x_2552_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_2547_, v___x_2551_, v_a_2549_, v_a_2549_);
v_a_2553_ = lean_ctor_get(v___x_2552_, 0);
v_a_2554_ = lean_ctor_get(v___x_2552_, 1);
v_isSharedCheck_2776_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2776_ == 0)
{
v___x_2556_ = v___x_2552_;
v_isShared_2557_ = v_isSharedCheck_2776_;
goto v_resetjp_2555_;
}
else
{
lean_inc(v_a_2554_);
lean_inc(v_a_2553_);
lean_dec(v___x_2552_);
v___x_2556_ = lean_box(0);
v_isShared_2557_ = v_isSharedCheck_2776_;
goto v_resetjp_2555_;
}
v_resetjp_2555_:
{
lean_object* v___x_2558_; 
v___x_2558_ = l___private_Lake_Util_Version_0__Lake_parseSpecialDescr(v_s_2547_, v_a_2554_);
lean_dec_ref(v_s_2547_);
if (lean_obj_tag(v___x_2558_) == 0)
{
lean_object* v_a_2559_; lean_object* v_a_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2766_; 
v_a_2559_ = lean_ctor_get(v___x_2558_, 0);
v_a_2560_ = lean_ctor_get(v___x_2558_, 1);
v_isSharedCheck_2766_ = !lean_is_exclusive(v___x_2558_);
if (v_isSharedCheck_2766_ == 0)
{
v___x_2562_ = v___x_2558_;
v_isShared_2563_ = v_isSharedCheck_2766_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_a_2560_);
lean_inc(v_a_2559_);
lean_dec(v___x_2558_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2766_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; uint8_t v___x_2566_; 
v___x_2564_ = lean_array_get_size(v_a_2553_);
v___x_2565_ = lean_unsigned_to_nat(1u);
v___x_2566_ = lean_nat_dec_eq(v___x_2564_, v___x_2565_);
if (v___x_2566_ == 0)
{
lean_object* v___x_2567_; uint8_t v___x_2568_; 
v___x_2567_ = lean_unsigned_to_nat(2u);
v___x_2568_ = lean_nat_dec_eq(v___x_2564_, v___x_2567_);
if (v___x_2568_ == 0)
{
lean_object* v___x_2569_; uint8_t v___x_2570_; 
v___x_2569_ = lean_unsigned_to_nat(3u);
v___x_2570_ = lean_nat_dec_eq(v___x_2564_, v___x_2569_);
if (v___x_2570_ == 0)
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2577_; 
lean_dec(v_a_2559_);
lean_del_object(v___x_2556_);
lean_dec(v_a_2553_);
lean_dec_ref(v_ands_2548_);
v___x_2571_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__0));
v___x_2572_ = l_Nat_reprFast(v___x_2564_);
v___x_2573_ = lean_string_append(v___x_2571_, v___x_2572_);
lean_dec_ref(v___x_2572_);
v___x_2574_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1));
v___x_2575_ = lean_string_append(v___x_2573_, v___x_2574_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2575_);
v___x_2577_ = v___x_2562_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v___x_2575_);
lean_ctor_set(v_reuseFailAlloc_2578_, 1, v_a_2560_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
else
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2579_ = lean_array_fget_borrowed(v_a_2553_, v___x_2550_);
lean_inc(v___x_2579_);
v___x_2580_ = lean_string_slice_to_nat(v___x_2579_);
if (lean_obj_tag(v___x_2580_) == 1)
{
lean_object* v_val_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; 
v_val_2581_ = lean_ctor_get(v___x_2580_, 0);
lean_inc(v_val_2581_);
lean_dec_ref_known(v___x_2580_, 1);
v___x_2582_ = lean_array_fget_borrowed(v_a_2553_, v___x_2565_);
lean_inc(v___x_2582_);
v___x_2583_ = lean_string_slice_to_nat(v___x_2582_);
if (lean_obj_tag(v___x_2583_) == 1)
{
lean_object* v_val_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; 
v_val_2584_ = lean_ctor_get(v___x_2583_, 0);
lean_inc(v_val_2584_);
lean_dec_ref_known(v___x_2583_, 1);
v___x_2585_ = lean_array_fget(v_a_2553_, v___x_2567_);
lean_dec(v_a_2553_);
lean_inc(v___x_2585_);
v___x_2586_ = lean_string_slice_to_nat(v___x_2585_);
if (lean_obj_tag(v___x_2586_) == 1)
{
lean_object* v_val_2587_; uint8_t v___x_2588_; 
lean_dec(v___x_2585_);
v_val_2587_ = lean_ctor_get(v___x_2586_, 0);
lean_inc(v_val_2587_);
lean_dec_ref_known(v___x_2586_, 1);
v___x_2588_ = lean_nat_dec_eq(v_val_2581_, v___x_2550_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v_minVer_2592_; lean_object* v___x_2593_; lean_object* v_maxVer_2594_; uint8_t v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; uint8_t v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2602_; 
lean_del_object(v___x_2556_);
lean_inc(v_val_2581_);
v___x_2589_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2589_, 0, v_val_2581_);
lean_ctor_set(v___x_2589_, 1, v_val_2584_);
lean_ctor_set(v___x_2589_, 2, v_val_2587_);
v___x_2590_ = lean_nat_add(v_val_2581_, v___x_2565_);
lean_dec(v_val_2581_);
v___x_2591_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2591_, 0, v___x_2590_);
lean_ctor_set(v___x_2591_, 1, v___x_2550_);
lean_ctor_set(v___x_2591_, 2, v___x_2550_);
v_minVer_2592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2592_, 0, v___x_2589_);
lean_ctor_set(v_minVer_2592_, 1, v_a_2559_);
v___x_2593_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2594_, 0, v___x_2591_);
lean_ctor_set(v_maxVer_2594_, 1, v___x_2593_);
v___x_2595_ = 3;
v___x_2596_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2596_, 0, v_minVer_2592_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*1, v___x_2595_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*1 + 1, v___x_2588_);
v___x_2597_ = lean_array_push(v_ands_2548_, v___x_2596_);
v___x_2598_ = 0;
v___x_2599_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2599_, 0, v_maxVer_2594_);
lean_ctor_set_uint8(v___x_2599_, sizeof(void*)*1, v___x_2598_);
lean_ctor_set_uint8(v___x_2599_, sizeof(void*)*1 + 1, v___x_2570_);
v___x_2600_ = lean_array_push(v___x_2597_, v___x_2599_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v___x_2600_);
v___x_2602_ = v___x_2562_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___x_2600_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v_a_2560_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
else
{
uint8_t v___x_2604_; uint8_t v___y_2606_; 
v___x_2604_ = lean_nat_dec_eq(v_val_2584_, v___x_2550_);
if (v___x_2604_ == 0)
{
lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v_minVer_2625_; lean_object* v___x_2626_; lean_object* v_maxVer_2627_; uint8_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2635_; 
lean_del_object(v___x_2562_);
lean_inc(v_val_2584_);
lean_inc(v_val_2581_);
v___x_2622_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2622_, 0, v_val_2581_);
lean_ctor_set(v___x_2622_, 1, v_val_2584_);
lean_ctor_set(v___x_2622_, 2, v_val_2587_);
v___x_2623_ = lean_nat_add(v_val_2584_, v___x_2565_);
lean_dec(v_val_2584_);
v___x_2624_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2624_, 0, v_val_2581_);
lean_ctor_set(v___x_2624_, 1, v___x_2623_);
lean_ctor_set(v___x_2624_, 2, v___x_2550_);
v_minVer_2625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2625_, 0, v___x_2622_);
lean_ctor_set(v_minVer_2625_, 1, v_a_2559_);
v___x_2626_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2627_, 0, v___x_2624_);
lean_ctor_set(v_maxVer_2627_, 1, v___x_2626_);
v___x_2628_ = 3;
v___x_2629_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2629_, 0, v_minVer_2625_);
lean_ctor_set_uint8(v___x_2629_, sizeof(void*)*1, v___x_2628_);
lean_ctor_set_uint8(v___x_2629_, sizeof(void*)*1 + 1, v___x_2604_);
v___x_2630_ = lean_array_push(v_ands_2548_, v___x_2629_);
v___x_2631_ = 0;
v___x_2632_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2632_, 0, v_maxVer_2627_);
lean_ctor_set_uint8(v___x_2632_, sizeof(void*)*1, v___x_2631_);
lean_ctor_set_uint8(v___x_2632_, sizeof(void*)*1 + 1, v___x_2588_);
v___x_2633_ = lean_array_push(v___x_2630_, v___x_2632_);
if (v_isShared_2557_ == 0)
{
lean_ctor_set(v___x_2556_, 1, v_a_2560_);
lean_ctor_set(v___x_2556_, 0, v___x_2633_);
v___x_2635_ = v___x_2556_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v___x_2633_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v_a_2560_);
v___x_2635_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
return v___x_2635_;
}
}
else
{
uint8_t v___x_2637_; 
v___x_2637_ = lean_nat_dec_eq(v_val_2587_, v___x_2550_);
if (v___x_2637_ == 0)
{
lean_del_object(v___x_2556_);
v___y_2606_ = v___x_2568_;
goto v___jp_2605_;
}
else
{
lean_object* v___x_2638_; uint8_t v___x_2639_; 
v___x_2638_ = lean_string_utf8_byte_size(v_a_2559_);
v___x_2639_ = lean_nat_dec_eq(v___x_2638_, v___x_2550_);
if (v___x_2639_ == 0)
{
lean_del_object(v___x_2556_);
v___y_2606_ = v___x_2639_;
goto v___jp_2605_;
}
else
{
lean_object* v___x_2640_; lean_object* v___x_2642_; 
lean_dec(v_val_2587_);
lean_dec(v_val_2584_);
lean_dec(v_val_2581_);
lean_del_object(v___x_2562_);
lean_dec(v_a_2559_);
lean_dec_ref(v_ands_2548_);
v___x_2640_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret___closed__1));
if (v_isShared_2557_ == 0)
{
lean_ctor_set_tag(v___x_2556_, 1);
lean_ctor_set(v___x_2556_, 1, v_a_2560_);
lean_ctor_set(v___x_2556_, 0, v___x_2640_);
v___x_2642_ = v___x_2556_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2643_, 1, v_a_2560_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
}
}
}
}
v___jp_2605_:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v_minVer_2610_; lean_object* v___x_2611_; lean_object* v_maxVer_2612_; uint8_t v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2620_; 
lean_inc(v_val_2587_);
lean_inc(v_val_2584_);
lean_inc(v_val_2581_);
v___x_2607_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2607_, 0, v_val_2581_);
lean_ctor_set(v___x_2607_, 1, v_val_2584_);
lean_ctor_set(v___x_2607_, 2, v_val_2587_);
v___x_2608_ = lean_nat_add(v_val_2587_, v___x_2565_);
lean_dec(v_val_2587_);
v___x_2609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2609_, 0, v_val_2581_);
lean_ctor_set(v___x_2609_, 1, v_val_2584_);
lean_ctor_set(v___x_2609_, 2, v___x_2608_);
v_minVer_2610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2610_, 0, v___x_2607_);
lean_ctor_set(v_minVer_2610_, 1, v_a_2559_);
v___x_2611_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2612_, 0, v___x_2609_);
lean_ctor_set(v_maxVer_2612_, 1, v___x_2611_);
v___x_2613_ = 3;
v___x_2614_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2614_, 0, v_minVer_2610_);
lean_ctor_set_uint8(v___x_2614_, sizeof(void*)*1, v___x_2613_);
lean_ctor_set_uint8(v___x_2614_, sizeof(void*)*1 + 1, v___y_2606_);
v___x_2615_ = lean_array_push(v_ands_2548_, v___x_2614_);
v___x_2616_ = 0;
v___x_2617_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2617_, 0, v_maxVer_2612_);
lean_ctor_set_uint8(v___x_2617_, sizeof(void*)*1, v___x_2616_);
lean_ctor_set_uint8(v___x_2617_, sizeof(void*)*1 + 1, v___x_2604_);
v___x_2618_ = lean_array_push(v___x_2615_, v___x_2617_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v___x_2618_);
v___x_2620_ = v___x_2562_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v___x_2618_);
lean_ctor_set(v_reuseFailAlloc_2621_, 1, v_a_2560_);
v___x_2620_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
return v___x_2620_;
}
}
}
}
else
{
lean_object* v_str_2644_; lean_object* v_startInclusive_2645_; lean_object* v_endExclusive_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2653_; 
lean_dec(v___x_2586_);
lean_dec(v_val_2584_);
lean_dec(v_val_2581_);
lean_dec(v_a_2559_);
lean_del_object(v___x_2556_);
lean_dec_ref(v_ands_2548_);
v_str_2644_ = lean_ctor_get(v___x_2585_, 0);
lean_inc_ref(v_str_2644_);
v_startInclusive_2645_ = lean_ctor_get(v___x_2585_, 1);
lean_inc(v_startInclusive_2645_);
v_endExclusive_2646_ = lean_ctor_get(v___x_2585_, 2);
lean_inc(v_endExclusive_2646_);
lean_dec(v___x_2585_);
v___x_2647_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__3));
v___x_2648_ = lean_string_utf8_extract_fast(v_str_2644_, v_startInclusive_2645_, v_endExclusive_2646_);
lean_dec(v_endExclusive_2646_);
lean_dec(v_startInclusive_2645_);
lean_dec_ref(v_str_2644_);
v___x_2649_ = lean_string_append(v___x_2647_, v___x_2648_);
lean_dec_ref(v___x_2648_);
v___x_2650_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2651_ = lean_string_append(v___x_2649_, v___x_2650_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2651_);
v___x_2653_ = v___x_2562_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2651_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v_a_2560_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
}
else
{
lean_object* v_str_2655_; lean_object* v_startInclusive_2656_; lean_object* v_endExclusive_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2664_; 
lean_inc(v___x_2582_);
lean_dec(v___x_2583_);
lean_dec(v_val_2581_);
lean_dec(v_a_2559_);
lean_del_object(v___x_2556_);
lean_dec(v_a_2553_);
lean_dec_ref(v_ands_2548_);
v_str_2655_ = lean_ctor_get(v___x_2582_, 0);
lean_inc_ref(v_str_2655_);
v_startInclusive_2656_ = lean_ctor_get(v___x_2582_, 1);
lean_inc(v_startInclusive_2656_);
v_endExclusive_2657_ = lean_ctor_get(v___x_2582_, 2);
lean_inc(v_endExclusive_2657_);
lean_dec(v___x_2582_);
v___x_2658_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2659_ = lean_string_utf8_extract_fast(v_str_2655_, v_startInclusive_2656_, v_endExclusive_2657_);
lean_dec(v_endExclusive_2657_);
lean_dec(v_startInclusive_2656_);
lean_dec_ref(v_str_2655_);
v___x_2660_ = lean_string_append(v___x_2658_, v___x_2659_);
lean_dec_ref(v___x_2659_);
v___x_2661_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2662_ = lean_string_append(v___x_2660_, v___x_2661_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2662_);
v___x_2664_ = v___x_2562_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v___x_2662_);
lean_ctor_set(v_reuseFailAlloc_2665_, 1, v_a_2560_);
v___x_2664_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
return v___x_2664_;
}
}
}
else
{
lean_object* v_str_2666_; lean_object* v_startInclusive_2667_; lean_object* v_endExclusive_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2675_; 
lean_inc(v___x_2579_);
lean_dec(v___x_2580_);
lean_dec(v_a_2559_);
lean_del_object(v___x_2556_);
lean_dec(v_a_2553_);
lean_dec_ref(v_ands_2548_);
v_str_2666_ = lean_ctor_get(v___x_2579_, 0);
lean_inc_ref(v_str_2666_);
v_startInclusive_2667_ = lean_ctor_get(v___x_2579_, 1);
lean_inc(v_startInclusive_2667_);
v_endExclusive_2668_ = lean_ctor_get(v___x_2579_, 2);
lean_inc(v_endExclusive_2668_);
lean_dec(v___x_2579_);
v___x_2669_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2670_ = lean_string_utf8_extract_fast(v_str_2666_, v_startInclusive_2667_, v_endExclusive_2668_);
lean_dec(v_endExclusive_2668_);
lean_dec(v_startInclusive_2667_);
lean_dec_ref(v_str_2666_);
v___x_2671_ = lean_string_append(v___x_2669_, v___x_2670_);
lean_dec_ref(v___x_2670_);
v___x_2672_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2673_ = lean_string_append(v___x_2671_, v___x_2672_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2673_);
v___x_2675_ = v___x_2562_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v___x_2673_);
lean_ctor_set(v_reuseFailAlloc_2676_, 1, v_a_2560_);
v___x_2675_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
return v___x_2675_;
}
}
}
}
else
{
lean_object* v___x_2677_; lean_object* v___x_2678_; 
lean_del_object(v___x_2556_);
v___x_2677_ = lean_array_fget_borrowed(v_a_2553_, v___x_2550_);
lean_inc(v___x_2677_);
v___x_2678_ = lean_string_slice_to_nat(v___x_2677_);
if (lean_obj_tag(v___x_2678_) == 1)
{
lean_object* v_val_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; 
v_val_2679_ = lean_ctor_get(v___x_2678_, 0);
lean_inc(v_val_2679_);
lean_dec_ref_known(v___x_2678_, 1);
v___x_2680_ = lean_array_fget(v_a_2553_, v___x_2565_);
lean_dec(v_a_2553_);
lean_inc(v___x_2680_);
v___x_2681_ = lean_string_slice_to_nat(v___x_2680_);
if (lean_obj_tag(v___x_2681_) == 1)
{
lean_object* v_val_2682_; uint8_t v___x_2683_; 
lean_dec(v___x_2680_);
v_val_2682_ = lean_ctor_get(v___x_2681_, 0);
lean_inc(v_val_2682_);
lean_dec_ref_known(v___x_2681_, 1);
v___x_2683_ = lean_nat_dec_eq(v_val_2679_, v___x_2550_);
if (v___x_2683_ == 0)
{
lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v_minVer_2687_; lean_object* v___x_2688_; lean_object* v_maxVer_2689_; uint8_t v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; uint8_t v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2697_; 
lean_inc(v_val_2679_);
v___x_2684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2684_, 0, v_val_2679_);
lean_ctor_set(v___x_2684_, 1, v_val_2682_);
lean_ctor_set(v___x_2684_, 2, v___x_2550_);
v___x_2685_ = lean_nat_add(v_val_2679_, v___x_2565_);
lean_dec(v_val_2679_);
v___x_2686_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2685_);
lean_ctor_set(v___x_2686_, 1, v___x_2550_);
lean_ctor_set(v___x_2686_, 2, v___x_2550_);
v_minVer_2687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2687_, 0, v___x_2684_);
lean_ctor_set(v_minVer_2687_, 1, v_a_2559_);
v___x_2688_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2689_, 0, v___x_2686_);
lean_ctor_set(v_maxVer_2689_, 1, v___x_2688_);
v___x_2690_ = 3;
v___x_2691_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2691_, 0, v_minVer_2687_);
lean_ctor_set_uint8(v___x_2691_, sizeof(void*)*1, v___x_2690_);
lean_ctor_set_uint8(v___x_2691_, sizeof(void*)*1 + 1, v___x_2683_);
v___x_2692_ = lean_array_push(v_ands_2548_, v___x_2691_);
v___x_2693_ = 0;
v___x_2694_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2694_, 0, v_maxVer_2689_);
lean_ctor_set_uint8(v___x_2694_, sizeof(void*)*1, v___x_2693_);
lean_ctor_set_uint8(v___x_2694_, sizeof(void*)*1 + 1, v___x_2568_);
v___x_2695_ = lean_array_push(v___x_2692_, v___x_2694_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v___x_2695_);
v___x_2697_ = v___x_2562_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v_a_2560_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
return v___x_2697_;
}
}
else
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v_minVer_2702_; lean_object* v___x_2703_; lean_object* v_maxVer_2704_; uint8_t v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; uint8_t v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2712_; 
lean_inc(v_val_2682_);
lean_inc(v_val_2679_);
v___x_2699_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2699_, 0, v_val_2679_);
lean_ctor_set(v___x_2699_, 1, v_val_2682_);
lean_ctor_set(v___x_2699_, 2, v___x_2550_);
v___x_2700_ = lean_nat_add(v_val_2682_, v___x_2565_);
lean_dec(v_val_2682_);
v___x_2701_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2701_, 0, v_val_2679_);
lean_ctor_set(v___x_2701_, 1, v___x_2700_);
lean_ctor_set(v___x_2701_, 2, v___x_2550_);
v_minVer_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2702_, 0, v___x_2699_);
lean_ctor_set(v_minVer_2702_, 1, v_a_2559_);
v___x_2703_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2704_, 0, v___x_2701_);
lean_ctor_set(v_maxVer_2704_, 1, v___x_2703_);
v___x_2705_ = 3;
v___x_2706_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2706_, 0, v_minVer_2702_);
lean_ctor_set_uint8(v___x_2706_, sizeof(void*)*1, v___x_2705_);
lean_ctor_set_uint8(v___x_2706_, sizeof(void*)*1 + 1, v___x_2566_);
v___x_2707_ = lean_array_push(v_ands_2548_, v___x_2706_);
v___x_2708_ = 0;
v___x_2709_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2709_, 0, v_maxVer_2704_);
lean_ctor_set_uint8(v___x_2709_, sizeof(void*)*1, v___x_2708_);
lean_ctor_set_uint8(v___x_2709_, sizeof(void*)*1 + 1, v___x_2683_);
v___x_2710_ = lean_array_push(v___x_2707_, v___x_2709_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v___x_2710_);
v___x_2712_ = v___x_2562_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2710_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_a_2560_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
else
{
lean_object* v_str_2714_; lean_object* v_startInclusive_2715_; lean_object* v_endExclusive_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2723_; 
lean_dec(v___x_2681_);
lean_dec(v_val_2679_);
lean_dec(v_a_2559_);
lean_dec_ref(v_ands_2548_);
v_str_2714_ = lean_ctor_get(v___x_2680_, 0);
lean_inc_ref(v_str_2714_);
v_startInclusive_2715_ = lean_ctor_get(v___x_2680_, 1);
lean_inc(v_startInclusive_2715_);
v_endExclusive_2716_ = lean_ctor_get(v___x_2680_, 2);
lean_inc(v_endExclusive_2716_);
lean_dec(v___x_2680_);
v___x_2717_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__4));
v___x_2718_ = lean_string_utf8_extract_fast(v_str_2714_, v_startInclusive_2715_, v_endExclusive_2716_);
lean_dec(v_endExclusive_2716_);
lean_dec(v_startInclusive_2715_);
lean_dec_ref(v_str_2714_);
v___x_2719_ = lean_string_append(v___x_2717_, v___x_2718_);
lean_dec_ref(v___x_2718_);
v___x_2720_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2721_ = lean_string_append(v___x_2719_, v___x_2720_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2721_);
v___x_2723_ = v___x_2562_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2721_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v_a_2560_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
return v___x_2723_;
}
}
}
else
{
lean_object* v_str_2725_; lean_object* v_startInclusive_2726_; lean_object* v_endExclusive_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2734_; 
lean_inc(v___x_2677_);
lean_dec(v___x_2678_);
lean_dec(v_a_2559_);
lean_dec(v_a_2553_);
lean_dec_ref(v_ands_2548_);
v_str_2725_ = lean_ctor_get(v___x_2677_, 0);
lean_inc_ref(v_str_2725_);
v_startInclusive_2726_ = lean_ctor_get(v___x_2677_, 1);
lean_inc(v_startInclusive_2726_);
v_endExclusive_2727_ = lean_ctor_get(v___x_2677_, 2);
lean_inc(v_endExclusive_2727_);
lean_dec(v___x_2677_);
v___x_2728_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2729_ = lean_string_utf8_extract_fast(v_str_2725_, v_startInclusive_2726_, v_endExclusive_2727_);
lean_dec(v_endExclusive_2727_);
lean_dec(v_startInclusive_2726_);
lean_dec_ref(v_str_2725_);
v___x_2730_ = lean_string_append(v___x_2728_, v___x_2729_);
lean_dec_ref(v___x_2729_);
v___x_2731_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2732_ = lean_string_append(v___x_2730_, v___x_2731_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2732_);
v___x_2734_ = v___x_2562_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2732_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v_a_2560_);
v___x_2734_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
return v___x_2734_;
}
}
}
}
else
{
lean_object* v___x_2736_; lean_object* v___x_2737_; 
lean_del_object(v___x_2556_);
v___x_2736_ = lean_array_fget(v_a_2553_, v___x_2550_);
lean_dec(v_a_2553_);
lean_inc(v___x_2736_);
v___x_2737_ = lean_string_slice_to_nat(v___x_2736_);
if (lean_obj_tag(v___x_2737_) == 1)
{
lean_object* v_val_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v_minVer_2742_; lean_object* v___x_2743_; lean_object* v_maxVer_2744_; uint8_t v___x_2745_; uint8_t v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; uint8_t v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2753_; 
lean_dec(v___x_2736_);
v_val_2738_ = lean_ctor_get(v___x_2737_, 0);
lean_inc_n(v_val_2738_, 2);
lean_dec_ref_known(v___x_2737_, 1);
v___x_2739_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2739_, 0, v_val_2738_);
lean_ctor_set(v___x_2739_, 1, v___x_2550_);
lean_ctor_set(v___x_2739_, 2, v___x_2550_);
v___x_2740_ = lean_nat_add(v_val_2738_, v___x_2565_);
lean_dec(v_val_2738_);
v___x_2741_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
lean_ctor_set(v___x_2741_, 1, v___x_2550_);
lean_ctor_set(v___x_2741_, 2, v___x_2550_);
v_minVer_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2742_, 0, v___x_2739_);
lean_ctor_set(v_minVer_2742_, 1, v_a_2559_);
v___x_2743_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_maxVer_2744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2744_, 0, v___x_2741_);
lean_ctor_set(v_maxVer_2744_, 1, v___x_2743_);
v___x_2745_ = 3;
v___x_2746_ = 0;
v___x_2747_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2747_, 0, v_minVer_2742_);
lean_ctor_set_uint8(v___x_2747_, sizeof(void*)*1, v___x_2745_);
lean_ctor_set_uint8(v___x_2747_, sizeof(void*)*1 + 1, v___x_2746_);
v___x_2748_ = lean_array_push(v_ands_2548_, v___x_2747_);
v___x_2749_ = 0;
v___x_2750_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2750_, 0, v_maxVer_2744_);
lean_ctor_set_uint8(v___x_2750_, sizeof(void*)*1, v___x_2749_);
lean_ctor_set_uint8(v___x_2750_, sizeof(void*)*1 + 1, v___x_2566_);
v___x_2751_ = lean_array_push(v___x_2748_, v___x_2750_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v___x_2751_);
v___x_2753_ = v___x_2562_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2754_, 1, v_a_2560_);
v___x_2753_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
return v___x_2753_;
}
}
else
{
lean_object* v_str_2755_; lean_object* v_startInclusive_2756_; lean_object* v_endExclusive_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2764_; 
lean_dec(v___x_2737_);
lean_dec(v_a_2559_);
lean_dec_ref(v_ands_2548_);
v_str_2755_ = lean_ctor_get(v___x_2736_, 0);
lean_inc_ref(v_str_2755_);
v_startInclusive_2756_ = lean_ctor_get(v___x_2736_, 1);
lean_inc(v_startInclusive_2756_);
v_endExclusive_2757_ = lean_ctor_get(v___x_2736_, 2);
lean_inc(v_endExclusive_2757_);
lean_dec(v___x_2736_);
v___x_2758_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_SemVerCore_parseM___closed__5));
v___x_2759_ = lean_string_utf8_extract_fast(v_str_2755_, v_startInclusive_2756_, v_endExclusive_2757_);
lean_dec(v_endExclusive_2757_);
lean_dec(v_startInclusive_2756_);
lean_dec_ref(v_str_2755_);
v___x_2760_ = lean_string_append(v___x_2758_, v___x_2759_);
lean_dec_ref(v___x_2759_);
v___x_2761_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerNat___redArg___closed__2));
v___x_2762_ = lean_string_append(v___x_2760_, v___x_2761_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2762_);
v___x_2764_ = v___x_2562_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v___x_2762_);
lean_ctor_set(v_reuseFailAlloc_2765_, 1, v_a_2560_);
v___x_2764_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
return v___x_2764_;
}
}
}
}
}
else
{
lean_object* v_a_2767_; lean_object* v_a_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2775_; 
lean_del_object(v___x_2556_);
lean_dec(v_a_2553_);
lean_dec_ref(v_ands_2548_);
v_a_2767_ = lean_ctor_get(v___x_2558_, 0);
v_a_2768_ = lean_ctor_get(v___x_2558_, 1);
v_isSharedCheck_2775_ = !lean_is_exclusive(v___x_2558_);
if (v_isSharedCheck_2775_ == 0)
{
v___x_2770_ = v___x_2558_;
v_isShared_2771_ = v_isSharedCheck_2775_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_a_2768_);
lean_inc(v_a_2767_);
lean_dec(v___x_2558_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2775_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___x_2773_; 
if (v_isShared_2771_ == 0)
{
v___x_2773_ = v___x_2770_;
goto v_reusejp_2772_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v_a_2767_);
lean_ctor_set(v_reuseFailAlloc_2774_, 1, v_a_2768_);
v___x_2773_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2772_;
}
v_reusejp_2772_:
{
return v___x_2773_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild(lean_object* v_s_2782_, lean_object* v_ands_2783_, lean_object* v_a_2784_){
_start:
{
lean_object* v___y_2786_; lean_object* v___y_2790_; lean_object* v___y_2795_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v_a_2801_; lean_object* v_a_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2948_; 
v___x_2798_ = lean_unsigned_to_nat(0u);
v___x_2799_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseVerComponents___closed__0));
lean_inc(v_a_2784_);
lean_inc_ref(v_s_2782_);
v___x_2800_ = l___private_Lake_Util_Version_0__Lake_parseVerComponents_go___redArg(v_s_2782_, v___x_2799_, v_a_2784_, v_a_2784_);
v_a_2801_ = lean_ctor_get(v___x_2800_, 0);
v_a_2802_ = lean_ctor_get(v___x_2800_, 1);
v_isSharedCheck_2948_ = !lean_is_exclusive(v___x_2800_);
if (v_isSharedCheck_2948_ == 0)
{
v___x_2804_ = v___x_2800_;
v_isShared_2805_ = v_isSharedCheck_2948_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_a_2802_);
lean_inc(v_a_2801_);
lean_dec(v___x_2800_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2948_;
goto v_resetjp_2803_;
}
v___jp_2785_:
{
lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2787_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__0));
v___x_2788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2787_);
lean_ctor_set(v___x_2788_, 1, v___y_2786_);
return v___x_2788_;
}
v___jp_2789_:
{
lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2791_ = ((lean_object*)(l_Lake_VerComparator_wild));
v___x_2792_ = lean_array_push(v_ands_2783_, v___x_2791_);
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___x_2792_);
lean_ctor_set(v___x_2793_, 1, v___y_2790_);
return v___x_2793_;
}
v___jp_2794_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__1));
v___x_2797_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2796_);
lean_ctor_set(v___x_2797_, 1, v___y_2795_);
return v___x_2797_;
}
v_resetjp_2803_:
{
lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___x_2921_; lean_object* v___y_2923_; lean_object* v___x_2943_; uint8_t v___x_2944_; 
v___x_2921_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__1));
v___x_2943_ = lean_array_get_size(v_a_2801_);
v___x_2944_ = lean_nat_dec_lt(v___x_2798_, v___x_2943_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_box(0);
v___y_2923_ = v___x_2945_;
goto v___jp_2922_;
}
else
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2946_ = lean_array_fget_borrowed(v_a_2801_, v___x_2798_);
lean_inc(v___x_2946_);
v___x_2947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2946_);
v___y_2923_ = v___x_2947_;
goto v___jp_2922_;
}
v___jp_2806_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; uint8_t v___x_2814_; 
v___x_2812_ = lean_unsigned_to_nat(3u);
v___x_2813_ = lean_array_get_size(v_a_2801_);
lean_dec(v_a_2801_);
v___x_2814_ = lean_nat_dec_lt(v___x_2812_, v___x_2813_);
if (v___x_2814_ == 0)
{
switch(lean_obj_tag(v___y_2809_))
{
case 2:
{
switch(lean_obj_tag(v___y_2807_))
{
case 2:
{
if (lean_obj_tag(v___y_2810_) == 1)
{
lean_object* v_n_2815_; lean_object* v_n_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v_minVer_2821_; lean_object* v_maxVer_2822_; uint8_t v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; uint8_t v___x_2826_; uint8_t v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2831_; 
v_n_2815_ = lean_ctor_get(v___y_2809_, 0);
lean_inc_n(v_n_2815_, 2);
lean_dec_ref_known(v___y_2809_, 1);
v_n_2816_ = lean_ctor_get(v___y_2807_, 0);
lean_inc_n(v_n_2816_, 2);
lean_dec_ref_known(v___y_2807_, 1);
v___x_2817_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2817_, 0, v_n_2815_);
lean_ctor_set(v___x_2817_, 1, v_n_2816_);
lean_ctor_set(v___x_2817_, 2, v___x_2798_);
v___x_2818_ = lean_nat_add(v_n_2816_, v___y_2811_);
lean_dec(v_n_2816_);
v___x_2819_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2819_, 0, v_n_2815_);
lean_ctor_set(v___x_2819_, 1, v___x_2818_);
lean_ctor_set(v___x_2819_, 2, v___x_2798_);
v___x_2820_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_minVer_2821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2821_, 0, v___x_2817_);
lean_ctor_set(v_minVer_2821_, 1, v___x_2820_);
v_maxVer_2822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2822_, 0, v___x_2819_);
lean_ctor_set(v_maxVer_2822_, 1, v___x_2820_);
v___x_2823_ = 3;
v___x_2824_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2824_, 0, v_minVer_2821_);
lean_ctor_set_uint8(v___x_2824_, sizeof(void*)*1, v___x_2823_);
lean_ctor_set_uint8(v___x_2824_, sizeof(void*)*1 + 1, v___x_2814_);
v___x_2825_ = lean_array_push(v_ands_2783_, v___x_2824_);
v___x_2826_ = 0;
v___x_2827_ = 1;
v___x_2828_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2828_, 0, v_maxVer_2822_);
lean_ctor_set_uint8(v___x_2828_, sizeof(void*)*1, v___x_2826_);
lean_ctor_set_uint8(v___x_2828_, sizeof(void*)*1 + 1, v___x_2827_);
v___x_2829_ = lean_array_push(v___x_2825_, v___x_2828_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 1, v___y_2808_);
lean_ctor_set(v___x_2804_, 0, v___x_2829_);
v___x_2831_ = v___x_2804_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v___x_2829_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v___y_2808_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
else
{
lean_dec_ref_known(v___y_2807_, 1);
lean_dec_ref_known(v___y_2809_, 1);
lean_dec(v___y_2810_);
lean_del_object(v___x_2804_);
lean_dec_ref(v_ands_2783_);
v___y_2795_ = v___y_2808_;
goto v___jp_2794_;
}
}
case 1:
{
if (lean_obj_tag(v___y_2810_) == 2)
{
lean_dec_ref_known(v___y_2810_, 1);
lean_dec_ref_known(v___y_2809_, 1);
lean_del_object(v___x_2804_);
lean_dec_ref(v_ands_2783_);
v___y_2786_ = v___y_2808_;
goto v___jp_2785_;
}
else
{
lean_object* v_n_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v_minVer_2838_; lean_object* v_maxVer_2839_; uint8_t v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; uint8_t v___x_2843_; uint8_t v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2848_; 
lean_dec(v___y_2810_);
v_n_2833_ = lean_ctor_get(v___y_2809_, 0);
lean_inc_n(v_n_2833_, 2);
lean_dec_ref_known(v___y_2809_, 1);
v___x_2834_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2834_, 0, v_n_2833_);
lean_ctor_set(v___x_2834_, 1, v___x_2798_);
lean_ctor_set(v___x_2834_, 2, v___x_2798_);
v___x_2835_ = lean_nat_add(v_n_2833_, v___y_2811_);
lean_dec(v_n_2833_);
v___x_2836_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2836_, 0, v___x_2835_);
lean_ctor_set(v___x_2836_, 1, v___x_2798_);
lean_ctor_set(v___x_2836_, 2, v___x_2798_);
v___x_2837_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_parseSpecialDescr___closed__1));
v_minVer_2838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_minVer_2838_, 0, v___x_2834_);
lean_ctor_set(v_minVer_2838_, 1, v___x_2837_);
v_maxVer_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_maxVer_2839_, 0, v___x_2836_);
lean_ctor_set(v_maxVer_2839_, 1, v___x_2837_);
v___x_2840_ = 3;
v___x_2841_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2841_, 0, v_minVer_2838_);
lean_ctor_set_uint8(v___x_2841_, sizeof(void*)*1, v___x_2840_);
lean_ctor_set_uint8(v___x_2841_, sizeof(void*)*1 + 1, v___x_2814_);
v___x_2842_ = lean_array_push(v_ands_2783_, v___x_2841_);
v___x_2843_ = 0;
v___x_2844_ = 1;
v___x_2845_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2845_, 0, v_maxVer_2839_);
lean_ctor_set_uint8(v___x_2845_, sizeof(void*)*1, v___x_2843_);
lean_ctor_set_uint8(v___x_2845_, sizeof(void*)*1 + 1, v___x_2844_);
v___x_2846_ = lean_array_push(v___x_2842_, v___x_2845_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 1, v___y_2808_);
lean_ctor_set(v___x_2804_, 0, v___x_2846_);
v___x_2848_ = v___x_2804_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v___x_2846_);
lean_ctor_set(v_reuseFailAlloc_2849_, 1, v___y_2808_);
v___x_2848_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
return v___x_2848_;
}
}
}
default: 
{
lean_dec_ref_known(v___y_2809_, 1);
lean_dec(v___y_2810_);
lean_dec(v___y_2807_);
lean_del_object(v___x_2804_);
lean_dec_ref(v_ands_2783_);
v___y_2795_ = v___y_2808_;
goto v___jp_2794_;
}
}
}
case 1:
{
if (lean_obj_tag(v___y_2810_) == 2)
{
lean_dec_ref_known(v___y_2810_, 1);
lean_dec(v___y_2807_);
lean_del_object(v___x_2804_);
lean_dec_ref(v_ands_2783_);
v___y_2786_ = v___y_2808_;
goto v___jp_2785_;
}
else
{
lean_dec(v___y_2810_);
if (lean_obj_tag(v___y_2807_) == 2)
{
lean_object* v___x_2850_; lean_object* v___x_2852_; 
lean_dec_ref_known(v___y_2807_, 1);
lean_dec_ref(v_ands_2783_);
v___x_2850_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__2));
if (v_isShared_2805_ == 0)
{
lean_ctor_set_tag(v___x_2804_, 1);
lean_ctor_set(v___x_2804_, 1, v___y_2808_);
lean_ctor_set(v___x_2804_, 0, v___x_2850_);
v___x_2852_ = v___x_2804_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2853_, 1, v___y_2808_);
v___x_2852_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
return v___x_2852_;
}
}
else
{
lean_dec(v___y_2807_);
lean_del_object(v___x_2804_);
v___y_2790_ = v___y_2808_;
goto v___jp_2789_;
}
}
}
default: 
{
lean_dec(v___y_2809_);
lean_del_object(v___x_2804_);
if (lean_obj_tag(v___y_2807_) == 1)
{
if (lean_obj_tag(v___y_2810_) == 2)
{
lean_dec_ref_known(v___y_2810_, 1);
lean_dec_ref(v_ands_2783_);
v___y_2786_ = v___y_2808_;
goto v___jp_2785_;
}
else
{
lean_dec(v___y_2810_);
v___y_2790_ = v___y_2808_;
goto v___jp_2789_;
}
}
else
{
lean_dec(v___y_2810_);
lean_dec(v___y_2807_);
v___y_2790_ = v___y_2808_;
goto v___jp_2789_;
}
}
}
}
else
{
lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2860_; 
lean_dec(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec(v___y_2807_);
lean_dec_ref(v_ands_2783_);
v___x_2854_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__3));
v___x_2855_ = l_Nat_reprFast(v___x_2813_);
v___x_2856_ = lean_string_append(v___x_2854_, v___x_2855_);
lean_dec_ref(v___x_2855_);
v___x_2857_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde___closed__1));
v___x_2858_ = lean_string_append(v___x_2856_, v___x_2857_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set_tag(v___x_2804_, 1);
lean_ctor_set(v___x_2804_, 1, v___y_2808_);
lean_ctor_set(v___x_2804_, 0, v___x_2858_);
v___x_2860_ = v___x_2804_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v___x_2858_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v___y_2808_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
return v___x_2860_;
}
}
}
v___jp_2862_:
{
lean_object* v___x_2869_; 
v___x_2869_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v___y_2865_, v___y_2868_, v___y_2866_);
if (lean_obj_tag(v___x_2869_) == 0)
{
lean_object* v_a_2870_; lean_object* v_a_2871_; lean_object* v___x_2873_; uint8_t v_isShared_2874_; uint8_t v_isSharedCheck_2886_; 
v_a_2870_ = lean_ctor_get(v___x_2869_, 0);
v_a_2871_ = lean_ctor_get(v___x_2869_, 1);
v_isSharedCheck_2886_ = !lean_is_exclusive(v___x_2869_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2873_ = v___x_2869_;
v_isShared_2874_ = v_isSharedCheck_2886_;
goto v_resetjp_2872_;
}
else
{
lean_inc(v_a_2871_);
lean_inc(v_a_2870_);
lean_dec(v___x_2869_);
v___x_2873_ = lean_box(0);
v_isShared_2874_ = v_isSharedCheck_2886_;
goto v_resetjp_2872_;
}
v_resetjp_2872_:
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; 
v___x_2875_ = lean_string_utf8_byte_size(v_s_2782_);
v___x_2876_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2876_, 0, v_s_2782_);
lean_ctor_set(v___x_2876_, 1, v___x_2798_);
lean_ctor_set(v___x_2876_, 2, v___x_2875_);
v___x_2877_ = l_String_Slice_Pos_get_x3f(v___x_2876_, v_a_2871_);
lean_dec_ref_known(v___x_2876_, 3);
if (lean_obj_tag(v___x_2877_) == 0)
{
lean_del_object(v___x_2873_);
v___y_2807_ = v___y_2863_;
v___y_2808_ = v_a_2871_;
v___y_2809_ = v___y_2864_;
v___y_2810_ = v_a_2870_;
v___y_2811_ = v___y_2867_;
goto v___jp_2806_;
}
else
{
lean_object* v_val_2878_; uint32_t v___x_2879_; uint32_t v___x_2880_; uint8_t v___x_2881_; 
v_val_2878_ = lean_ctor_get(v___x_2877_, 0);
lean_inc(v_val_2878_);
lean_dec_ref_known(v___x_2877_, 1);
v___x_2879_ = 45;
v___x_2880_ = lean_unbox_uint32(v_val_2878_);
lean_dec(v_val_2878_);
v___x_2881_ = lean_uint32_dec_eq(v___x_2880_, v___x_2879_);
if (v___x_2881_ == 0)
{
lean_del_object(v___x_2873_);
v___y_2807_ = v___y_2863_;
v___y_2808_ = v_a_2871_;
v___y_2809_ = v___y_2864_;
v___y_2810_ = v_a_2870_;
v___y_2811_ = v___y_2867_;
goto v___jp_2806_;
}
else
{
lean_object* v___x_2882_; lean_object* v___x_2884_; 
lean_dec(v_a_2870_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_del_object(v___x_2804_);
lean_dec(v_a_2801_);
lean_dec_ref(v_ands_2783_);
v___x_2882_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild___closed__4));
if (v_isShared_2874_ == 0)
{
lean_ctor_set_tag(v___x_2873_, 1);
lean_ctor_set(v___x_2873_, 0, v___x_2882_);
v___x_2884_ = v___x_2873_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2885_; 
v_reuseFailAlloc_2885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2885_, 0, v___x_2882_);
lean_ctor_set(v_reuseFailAlloc_2885_, 1, v_a_2871_);
v___x_2884_ = v_reuseFailAlloc_2885_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
return v___x_2884_;
}
}
}
}
}
else
{
lean_object* v_a_2887_; lean_object* v_a_2888_; lean_object* v___x_2890_; uint8_t v_isShared_2891_; uint8_t v_isSharedCheck_2895_; 
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_del_object(v___x_2804_);
lean_dec(v_a_2801_);
lean_dec_ref(v_ands_2783_);
lean_dec_ref(v_s_2782_);
v_a_2887_ = lean_ctor_get(v___x_2869_, 0);
v_a_2888_ = lean_ctor_get(v___x_2869_, 1);
v_isSharedCheck_2895_ = !lean_is_exclusive(v___x_2869_);
if (v_isSharedCheck_2895_ == 0)
{
v___x_2890_ = v___x_2869_;
v_isShared_2891_ = v_isSharedCheck_2895_;
goto v_resetjp_2889_;
}
else
{
lean_inc(v_a_2888_);
lean_inc(v_a_2887_);
lean_dec(v___x_2869_);
v___x_2890_ = lean_box(0);
v_isShared_2891_ = v_isSharedCheck_2895_;
goto v_resetjp_2889_;
}
v_resetjp_2889_:
{
lean_object* v___x_2893_; 
if (v_isShared_2891_ == 0)
{
v___x_2893_ = v___x_2890_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v_a_2887_);
lean_ctor_set(v_reuseFailAlloc_2894_, 1, v_a_2888_);
v___x_2893_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
return v___x_2893_;
}
}
}
}
v___jp_2896_:
{
lean_object* v___x_2902_; 
v___x_2902_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v___y_2897_, v___y_2901_, v___y_2899_);
if (lean_obj_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; lean_object* v_a_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; uint8_t v___x_2908_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_a_2903_);
v_a_2904_ = lean_ctor_get(v___x_2902_, 1);
lean_inc(v_a_2904_);
lean_dec_ref_known(v___x_2902_, 2);
v___x_2905_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__12));
v___x_2906_ = lean_unsigned_to_nat(2u);
v___x_2907_ = lean_array_get_size(v_a_2801_);
v___x_2908_ = lean_nat_dec_lt(v___x_2906_, v___x_2907_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2909_; 
v___x_2909_ = lean_box(0);
v___y_2863_ = v_a_2903_;
v___y_2864_ = v___y_2898_;
v___y_2865_ = v___x_2905_;
v___y_2866_ = v_a_2904_;
v___y_2867_ = v___y_2900_;
v___y_2868_ = v___x_2909_;
goto v___jp_2862_;
}
else
{
lean_object* v___x_2910_; lean_object* v___x_2911_; 
v___x_2910_ = lean_array_fget_borrowed(v_a_2801_, v___x_2906_);
lean_inc(v___x_2910_);
v___x_2911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2910_);
v___y_2863_ = v_a_2903_;
v___y_2864_ = v___y_2898_;
v___y_2865_ = v___x_2905_;
v___y_2866_ = v_a_2904_;
v___y_2867_ = v___y_2900_;
v___y_2868_ = v___x_2911_;
goto v___jp_2862_;
}
}
else
{
lean_object* v_a_2912_; lean_object* v_a_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_2920_; 
lean_dec(v___y_2898_);
lean_del_object(v___x_2804_);
lean_dec(v_a_2801_);
lean_dec_ref(v_ands_2783_);
lean_dec_ref(v_s_2782_);
v_a_2912_ = lean_ctor_get(v___x_2902_, 0);
v_a_2913_ = lean_ctor_get(v___x_2902_, 1);
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2915_ = v___x_2902_;
v_isShared_2916_ = v_isSharedCheck_2920_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_a_2913_);
lean_inc(v_a_2912_);
lean_dec(v___x_2902_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_2920_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v___x_2918_; 
if (v_isShared_2916_ == 0)
{
v___x_2918_ = v___x_2915_;
goto v_reusejp_2917_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v_a_2912_);
lean_ctor_set(v_reuseFailAlloc_2919_, 1, v_a_2913_);
v___x_2918_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2917_;
}
v_reusejp_2917_:
{
return v___x_2918_;
}
}
}
}
v___jp_2922_:
{
lean_object* v___x_2924_; 
v___x_2924_ = l___private_Lake_Util_Version_0__Lake_parseVerComponent___redArg(v___x_2921_, v___y_2923_, v_a_2802_);
if (lean_obj_tag(v___x_2924_) == 0)
{
lean_object* v_a_2925_; lean_object* v_a_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; uint8_t v___x_2930_; 
v_a_2925_ = lean_ctor_get(v___x_2924_, 0);
lean_inc(v_a_2925_);
v_a_2926_ = lean_ctor_get(v___x_2924_, 1);
lean_inc(v_a_2926_);
lean_dec_ref_known(v___x_2924_, 2);
v___x_2927_ = ((lean_object*)(l_Lake_instReprSemVerCore_repr___redArg___closed__10));
v___x_2928_ = lean_unsigned_to_nat(1u);
v___x_2929_ = lean_array_get_size(v_a_2801_);
v___x_2930_ = lean_nat_dec_lt(v___x_2928_, v___x_2929_);
if (v___x_2930_ == 0)
{
lean_object* v___x_2931_; 
v___x_2931_ = lean_box(0);
v___y_2897_ = v___x_2927_;
v___y_2898_ = v_a_2925_;
v___y_2899_ = v_a_2926_;
v___y_2900_ = v___x_2928_;
v___y_2901_ = v___x_2931_;
goto v___jp_2896_;
}
else
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_array_fget_borrowed(v_a_2801_, v___x_2928_);
lean_inc(v___x_2932_);
v___x_2933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
v___y_2897_ = v___x_2927_;
v___y_2898_ = v_a_2925_;
v___y_2899_ = v_a_2926_;
v___y_2900_ = v___x_2928_;
v___y_2901_ = v___x_2933_;
goto v___jp_2896_;
}
}
else
{
lean_object* v_a_2934_; lean_object* v_a_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2942_; 
lean_del_object(v___x_2804_);
lean_dec(v_a_2801_);
lean_dec_ref(v_ands_2783_);
lean_dec_ref(v_s_2782_);
v_a_2934_ = lean_ctor_get(v___x_2924_, 0);
v_a_2935_ = lean_ctor_get(v___x_2924_, 1);
v_isSharedCheck_2942_ = !lean_is_exclusive(v___x_2924_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2937_ = v___x_2924_;
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_a_2935_);
lean_inc(v_a_2934_);
lean_dec(v___x_2924_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2940_; 
if (v_isShared_2938_ == 0)
{
v___x_2940_ = v___x_2937_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v_a_2934_);
lean_ctor_set(v_reuseFailAlloc_2941_, 1, v_a_2935_);
v___x_2940_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
return v___x_2940_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(lean_object* v_s_2955_, uint8_t v_needsRange_2956_, lean_object* v_ors_2957_, lean_object* v_ands_2958_, lean_object* v_p_2959_){
_start:
{
lean_object* v___x_2966_; uint8_t v_decide_2967_; 
v___x_2966_ = lean_string_utf8_byte_size(v_s_2955_);
v_decide_2967_ = lean_nat_dec_eq(v_p_2959_, v___x_2966_);
if (v_decide_2967_ == 0)
{
uint32_t v_c_2982_; uint32_t v___x_3082_; uint8_t v___x_3083_; 
v_c_2982_ = lean_string_utf8_get_fast(v_s_2955_, v_p_2959_);
v___x_3082_ = 65;
v___x_3083_ = lean_uint32_dec_le(v___x_3082_, v_c_2982_);
if (v___x_3083_ == 0)
{
goto v___jp_3077_;
}
else
{
uint32_t v___x_3084_; uint8_t v___x_3085_; 
v___x_3084_ = 90;
v___x_3085_ = lean_uint32_dec_le(v_c_2982_, v___x_3084_);
if (v___x_3085_ == 0)
{
goto v___jp_3077_;
}
else
{
goto v___jp_2968_;
}
}
v___jp_2983_:
{
uint32_t v___x_2984_; uint8_t v___x_2985_; 
v___x_2984_ = 42;
v___x_2985_ = lean_uint32_dec_eq(v_c_2982_, v___x_2984_);
if (v___x_2985_ == 0)
{
uint32_t v___x_2986_; uint8_t v___x_2987_; 
v___x_2986_ = 94;
v___x_2987_ = lean_uint32_dec_eq(v_c_2982_, v___x_2986_);
if (v___x_2987_ == 0)
{
uint32_t v___x_2988_; uint8_t v___x_2989_; 
v___x_2988_ = 126;
v___x_2989_ = lean_uint32_dec_eq(v_c_2982_, v___x_2988_);
if (v___x_2989_ == 0)
{
uint32_t v___x_2990_; uint8_t v___x_2991_; 
v___x_2990_ = 32;
v___x_2991_ = lean_uint32_dec_eq(v_c_2982_, v___x_2990_);
if (v___x_2991_ == 0)
{
uint32_t v___x_2992_; uint8_t v___x_2993_; 
v___x_2992_ = 9;
v___x_2993_ = lean_uint32_dec_eq(v_c_2982_, v___x_2992_);
if (v___x_2993_ == 0)
{
uint32_t v___x_2994_; uint8_t v___x_2995_; 
v___x_2994_ = 13;
v___x_2995_ = lean_uint32_dec_eq(v_c_2982_, v___x_2994_);
if (v___x_2995_ == 0)
{
uint32_t v___x_2996_; uint8_t v___x_2997_; 
v___x_2996_ = 10;
v___x_2997_ = lean_uint32_dec_eq(v_c_2982_, v___x_2996_);
if (v___x_2997_ == 0)
{
uint8_t v___x_2998_; uint32_t v___x_2999_; uint8_t v___x_3000_; 
v___x_2998_ = 1;
v___x_2999_ = 44;
v___x_3000_ = lean_uint32_dec_eq(v_c_2982_, v___x_2999_);
if (v___x_3000_ == 0)
{
uint32_t v___x_3001_; uint8_t v___x_3002_; 
v___x_3001_ = 124;
v___x_3002_ = lean_uint32_dec_eq(v_c_2982_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; 
lean_inc_ref(v_s_2955_);
v___x_3003_ = l___private_Lake_Util_Version_0__Lake_VerComparator_parseM(v_s_2955_, v_p_2959_);
if (lean_obj_tag(v___x_3003_) == 0)
{
lean_object* v_a_3004_; lean_object* v_a_3005_; lean_object* v___x_3006_; 
v_a_3004_ = lean_ctor_get(v___x_3003_, 0);
lean_inc(v_a_3004_);
v_a_3005_ = lean_ctor_get(v___x_3003_, 1);
lean_inc(v_a_3005_);
lean_dec_ref_known(v___x_3003_, 2);
v___x_3006_ = lean_array_push(v_ands_2958_, v_a_3004_);
v_needsRange_2956_ = v___x_3002_;
v_ands_2958_ = v___x_3006_;
v_p_2959_ = v_a_3005_;
goto _start;
}
else
{
lean_object* v_a_3008_; lean_object* v_a_3009_; lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3016_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v_a_3008_ = lean_ctor_get(v___x_3003_, 0);
v_a_3009_ = lean_ctor_get(v___x_3003_, 1);
v_isSharedCheck_3016_ = !lean_is_exclusive(v___x_3003_);
if (v_isSharedCheck_3016_ == 0)
{
v___x_3011_ = v___x_3003_;
v_isShared_3012_ = v_isSharedCheck_3016_;
goto v_resetjp_3010_;
}
else
{
lean_inc(v_a_3009_);
lean_inc(v_a_3008_);
lean_dec(v___x_3003_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3016_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
lean_object* v___x_3014_; 
if (v_isShared_3012_ == 0)
{
v___x_3014_ = v___x_3011_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v_a_3008_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v_a_3009_);
v___x_3014_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
return v___x_3014_;
}
}
}
}
else
{
lean_object* v_p_3017_; uint8_t v_decide_3018_; 
v_p_3017_ = lean_string_utf8_next_fast(v_s_2955_, v_p_2959_);
lean_dec(v_p_2959_);
v_decide_3018_ = lean_nat_dec_eq(v_p_3017_, v___x_2966_);
if (v_decide_3018_ == 0)
{
uint32_t v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_string_utf8_get_fast(v_s_2955_, v_p_3017_);
v___x_3020_ = lean_uint32_dec_eq(v___x_3019_, v___x_3001_);
if (v___x_3020_ == 0)
{
lean_object* v___x_3021_; lean_object* v___x_3022_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v___x_3021_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1));
v___x_3022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
lean_ctor_set(v___x_3022_, 1, v_p_3017_);
return v___x_3022_;
}
else
{
lean_object* v___x_3023_; lean_object* v___x_3024_; uint8_t v___x_3025_; 
v___x_3023_ = lean_array_get_size(v_ands_2958_);
v___x_3024_ = lean_unsigned_to_nat(0u);
v___x_3025_ = lean_nat_dec_eq(v___x_3023_, v___x_3024_);
if (v___x_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3026_ = lean_array_push(v_ors_2957_, v_ands_2958_);
v___x_3027_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__2));
v___x_3028_ = lean_string_utf8_next_fast(v_s_2955_, v_p_3017_);
v_needsRange_2956_ = v___x_2998_;
v_ors_2957_ = v___x_3026_;
v_ands_2958_ = v___x_3027_;
v_p_2959_ = v___x_3028_;
goto _start;
}
else
{
lean_object* v___x_3030_; lean_object* v___x_3031_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v___x_3030_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0));
v___x_3031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3030_);
lean_ctor_set(v___x_3031_, 1, v_p_3017_);
return v___x_3031_;
}
}
}
else
{
lean_object* v___x_3032_; lean_object* v___x_3033_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v___x_3032_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__1));
v___x_3033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3033_, 0, v___x_3032_);
lean_ctor_set(v___x_3033_, 1, v_p_3017_);
return v___x_3033_;
}
}
}
else
{
if (v_needsRange_2956_ == 0)
{
lean_object* v___x_3034_; 
v___x_3034_ = lean_string_utf8_next_fast(v_s_2955_, v_p_2959_);
lean_dec(v_p_2959_);
v_needsRange_2956_ = v___x_2998_;
v_p_2959_ = v___x_3034_;
goto _start;
}
else
{
lean_object* v___x_3036_; lean_object* v___x_3037_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v___x_3036_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0));
v___x_3037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3037_, 0, v___x_3036_);
lean_ctor_set(v___x_3037_, 1, v_p_2959_);
return v___x_3037_;
}
}
}
else
{
goto v___jp_2963_;
}
}
else
{
goto v___jp_2963_;
}
}
else
{
goto v___jp_2963_;
}
}
else
{
goto v___jp_2963_;
}
}
else
{
lean_object* v_p_3038_; uint8_t v_decide_3039_; 
v_p_3038_ = lean_string_utf8_next_fast(v_s_2955_, v_p_2959_);
lean_dec(v_p_2959_);
v_decide_3039_ = lean_nat_dec_eq(v_p_3038_, v___x_2966_);
if (v_decide_3039_ == 0)
{
lean_object* v___x_3040_; 
lean_inc_ref(v_s_2955_);
v___x_3040_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseTilde(v_s_2955_, v_ands_2958_, v_p_3038_);
if (lean_obj_tag(v___x_3040_) == 0)
{
lean_object* v_a_3041_; lean_object* v_a_3042_; 
v_a_3041_ = lean_ctor_get(v___x_3040_, 0);
lean_inc(v_a_3041_);
v_a_3042_ = lean_ctor_get(v___x_3040_, 1);
lean_inc(v_a_3042_);
lean_dec_ref_known(v___x_3040_, 2);
v_needsRange_2956_ = v_decide_3039_;
v_ands_2958_ = v_a_3041_;
v_p_2959_ = v_a_3042_;
goto _start;
}
else
{
lean_object* v_a_3044_; lean_object* v_a_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3052_; 
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v_a_3044_ = lean_ctor_get(v___x_3040_, 0);
v_a_3045_ = lean_ctor_get(v___x_3040_, 1);
v_isSharedCheck_3052_ = !lean_is_exclusive(v___x_3040_);
if (v_isSharedCheck_3052_ == 0)
{
v___x_3047_ = v___x_3040_;
v_isShared_3048_ = v_isSharedCheck_3052_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_a_3045_);
lean_inc(v_a_3044_);
lean_dec(v___x_3040_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3052_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v___x_3050_; 
if (v_isShared_3048_ == 0)
{
v___x_3050_ = v___x_3047_;
goto v_reusejp_3049_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v_a_3044_);
lean_ctor_set(v_reuseFailAlloc_3051_, 1, v_a_3045_);
v___x_3050_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3049_;
}
v_reusejp_3049_:
{
return v___x_3050_;
}
}
}
}
else
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v___x_3053_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__3));
v___x_3054_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3054_, 0, v___x_3053_);
lean_ctor_set(v___x_3054_, 1, v_p_3038_);
return v___x_3054_;
}
}
}
else
{
lean_object* v_p_3055_; uint8_t v_decide_3056_; 
v_p_3055_ = lean_string_utf8_next_fast(v_s_2955_, v_p_2959_);
lean_dec(v_p_2959_);
v_decide_3056_ = lean_nat_dec_eq(v_p_3055_, v___x_2966_);
if (v_decide_3056_ == 0)
{
lean_object* v___x_3057_; 
lean_inc_ref(v_s_2955_);
v___x_3057_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseCaret(v_s_2955_, v_ands_2958_, v_p_3055_);
if (lean_obj_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; lean_object* v_a_3059_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
lean_inc(v_a_3058_);
v_a_3059_ = lean_ctor_get(v___x_3057_, 1);
lean_inc(v_a_3059_);
lean_dec_ref_known(v___x_3057_, 2);
v_needsRange_2956_ = v_decide_3056_;
v_ands_2958_ = v_a_3058_;
v_p_2959_ = v_a_3059_;
goto _start;
}
else
{
lean_object* v_a_3061_; lean_object* v_a_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3069_; 
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v_a_3061_ = lean_ctor_get(v___x_3057_, 0);
v_a_3062_ = lean_ctor_get(v___x_3057_, 1);
v_isSharedCheck_3069_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3069_ == 0)
{
v___x_3064_ = v___x_3057_;
v_isShared_3065_ = v_isSharedCheck_3069_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_a_3062_);
lean_inc(v_a_3061_);
lean_dec(v___x_3057_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3069_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3067_; 
if (v_isShared_3065_ == 0)
{
v___x_3067_ = v___x_3064_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3068_; 
v_reuseFailAlloc_3068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3068_, 0, v_a_3061_);
lean_ctor_set(v_reuseFailAlloc_3068_, 1, v_a_3062_);
v___x_3067_ = v_reuseFailAlloc_3068_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
return v___x_3067_;
}
}
}
}
else
{
lean_object* v___x_3070_; lean_object* v___x_3071_; 
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v___x_3070_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__4));
v___x_3071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3071_, 0, v___x_3070_);
lean_ctor_set(v___x_3071_, 1, v_p_3055_);
return v___x_3071_;
}
}
}
else
{
goto v___jp_2968_;
}
}
v___jp_3072_:
{
uint32_t v___x_3073_; uint8_t v___x_3074_; 
v___x_3073_ = 48;
v___x_3074_ = lean_uint32_dec_le(v___x_3073_, v_c_2982_);
if (v___x_3074_ == 0)
{
goto v___jp_2983_;
}
else
{
uint32_t v___x_3075_; uint8_t v___x_3076_; 
v___x_3075_ = 57;
v___x_3076_ = lean_uint32_dec_le(v_c_2982_, v___x_3075_);
if (v___x_3076_ == 0)
{
goto v___jp_2983_;
}
else
{
goto v___jp_2968_;
}
}
}
v___jp_3077_:
{
uint32_t v___x_3078_; uint8_t v___x_3079_; 
v___x_3078_ = 97;
v___x_3079_ = lean_uint32_dec_le(v___x_3078_, v_c_2982_);
if (v___x_3079_ == 0)
{
goto v___jp_3072_;
}
else
{
uint32_t v___x_3080_; uint8_t v___x_3081_; 
v___x_3080_ = 122;
v___x_3081_ = lean_uint32_dec_le(v_c_2982_, v___x_3080_);
if (v___x_3081_ == 0)
{
goto v___jp_3072_;
}
else
{
goto v___jp_2968_;
}
}
}
}
else
{
lean_dec_ref(v_s_2955_);
if (v_needsRange_2956_ == 0)
{
lean_object* v___x_3086_; lean_object* v___x_3087_; uint8_t v___x_3088_; 
v___x_3086_ = lean_array_get_size(v_ands_2958_);
v___x_3087_ = lean_unsigned_to_nat(0u);
v___x_3088_ = lean_nat_dec_eq(v___x_3086_, v___x_3087_);
if (v___x_3088_ == 0)
{
lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3089_ = lean_array_push(v_ors_2957_, v_ands_2958_);
v___x_3090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3090_, 0, v___x_3089_);
lean_ctor_set(v___x_3090_, 1, v_p_2959_);
return v___x_3090_;
}
else
{
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
goto v___jp_2960_;
}
}
else
{
lean_dec_ref(v_ands_2958_);
lean_dec_ref(v_ors_2957_);
goto v___jp_2960_;
}
}
v___jp_2960_:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; 
v___x_2961_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___closed__0));
v___x_2962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2961_);
lean_ctor_set(v___x_2962_, 1, v_p_2959_);
return v___x_2962_;
}
v___jp_2963_:
{
lean_object* v___x_2964_; 
v___x_2964_ = lean_string_utf8_next_fast(v_s_2955_, v_p_2959_);
lean_dec(v_p_2959_);
v_p_2959_ = v___x_2964_;
goto _start;
}
v___jp_2968_:
{
lean_object* v___x_2969_; 
lean_inc_ref(v_s_2955_);
v___x_2969_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_parseWild(v_s_2955_, v_ands_2958_, v_p_2959_);
if (lean_obj_tag(v___x_2969_) == 0)
{
lean_object* v_a_2970_; lean_object* v_a_2971_; 
v_a_2970_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2970_);
v_a_2971_ = lean_ctor_get(v___x_2969_, 1);
lean_inc(v_a_2971_);
lean_dec_ref_known(v___x_2969_, 2);
v_needsRange_2956_ = v_decide_2967_;
v_ands_2958_ = v_a_2970_;
v_p_2959_ = v_a_2971_;
goto _start;
}
else
{
lean_object* v_a_2973_; lean_object* v_a_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_2981_; 
lean_dec_ref(v_ors_2957_);
lean_dec_ref(v_s_2955_);
v_a_2973_ = lean_ctor_get(v___x_2969_, 0);
v_a_2974_ = lean_ctor_get(v___x_2969_, 1);
v_isSharedCheck_2981_ = !lean_is_exclusive(v___x_2969_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2976_ = v___x_2969_;
v_isShared_2977_ = v_isSharedCheck_2981_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_a_2974_);
lean_inc(v_a_2973_);
lean_dec(v___x_2969_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_2981_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___x_2979_; 
if (v_isShared_2977_ == 0)
{
v___x_2979_ = v___x_2976_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_a_2973_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v_a_2974_);
v___x_2979_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
return v___x_2979_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go___boxed(lean_object* v_s_3091_, lean_object* v_needsRange_3092_, lean_object* v_ors_3093_, lean_object* v_ands_3094_, lean_object* v_p_3095_){
_start:
{
uint8_t v_needsRange_boxed_3096_; lean_object* v_res_3097_; 
v_needsRange_boxed_3096_ = lean_unbox(v_needsRange_3092_);
v_res_3097_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(v_s_3091_, v_needsRange_boxed_3096_, v_ors_3093_, v_ands_3094_, v_p_3095_);
return v_res_3097_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Version_0__Lake_VerRange_parseM(lean_object* v_s_3100_, lean_object* v_a_3101_){
_start:
{
uint8_t v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = 1;
v___x_3103_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0));
lean_inc_ref(v_s_3100_);
v___x_3104_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(v_s_3100_, v___x_3102_, v___x_3103_, v___x_3103_, v_a_3101_);
if (lean_obj_tag(v___x_3104_) == 0)
{
lean_object* v_a_3105_; lean_object* v_a_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3114_; 
v_a_3105_ = lean_ctor_get(v___x_3104_, 0);
v_a_3106_ = lean_ctor_get(v___x_3104_, 1);
v_isSharedCheck_3114_ = !lean_is_exclusive(v___x_3104_);
if (v_isSharedCheck_3114_ == 0)
{
v___x_3108_ = v___x_3104_;
v_isShared_3109_ = v_isSharedCheck_3114_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_a_3106_);
lean_inc(v_a_3105_);
lean_dec(v___x_3104_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3114_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___x_3110_; lean_object* v___x_3112_; 
v___x_3110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3110_, 0, v_s_3100_);
lean_ctor_set(v___x_3110_, 1, v_a_3105_);
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 0, v___x_3110_);
v___x_3112_ = v___x_3108_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v___x_3110_);
lean_ctor_set(v_reuseFailAlloc_3113_, 1, v_a_3106_);
v___x_3112_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
return v___x_3112_;
}
}
}
else
{
lean_object* v_a_3115_; lean_object* v_a_3116_; lean_object* v___x_3118_; uint8_t v_isShared_3119_; uint8_t v_isSharedCheck_3123_; 
lean_dec_ref(v_s_3100_);
v_a_3115_ = lean_ctor_get(v___x_3104_, 0);
v_a_3116_ = lean_ctor_get(v___x_3104_, 1);
v_isSharedCheck_3123_ = !lean_is_exclusive(v___x_3104_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3118_ = v___x_3104_;
v_isShared_3119_ = v_isSharedCheck_3123_;
goto v_resetjp_3117_;
}
else
{
lean_inc(v_a_3116_);
lean_inc(v_a_3115_);
lean_dec(v___x_3104_);
v___x_3118_ = lean_box(0);
v_isShared_3119_ = v_isSharedCheck_3123_;
goto v_resetjp_3117_;
}
v_resetjp_3117_:
{
lean_object* v___x_3121_; 
if (v_isShared_3119_ == 0)
{
v___x_3121_ = v___x_3118_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_a_3115_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v_a_3116_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
return v___x_3121_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_parse(lean_object* v_s_3124_){
_start:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; uint8_t v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; 
v___x_3125_ = lean_unsigned_to_nat(0u);
v___x_3126_ = lean_string_utf8_byte_size(v_s_3124_);
v___x_3127_ = 1;
v___x_3128_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_VerRange_parseM___closed__0));
lean_inc_ref(v_s_3124_);
v___x_3129_ = l___private_Lake_Util_Version_0__Lake_VerRange_parseM_go(v_s_3124_, v___x_3127_, v___x_3128_, v___x_3128_, v___x_3125_);
if (lean_obj_tag(v___x_3129_) == 0)
{
lean_object* v_a_3130_; lean_object* v_a_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3144_; 
v_a_3130_ = lean_ctor_get(v___x_3129_, 0);
v_a_3131_ = lean_ctor_get(v___x_3129_, 1);
v_isSharedCheck_3144_ = !lean_is_exclusive(v___x_3129_);
if (v_isSharedCheck_3144_ == 0)
{
v___x_3133_ = v___x_3129_;
v_isShared_3134_ = v_isSharedCheck_3144_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_a_3131_);
lean_inc(v_a_3130_);
lean_dec(v___x_3129_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3144_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
uint8_t v_decide_3135_; 
v_decide_3135_ = lean_nat_dec_eq(v_a_3131_, v___x_3126_);
if (v_decide_3135_ == 0)
{
lean_object* v_tail_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; 
lean_del_object(v___x_3133_);
lean_dec(v_a_3130_);
v_tail_3136_ = lean_string_utf8_extract(v_s_3124_, v_a_3131_, v___x_3126_);
lean_dec(v_a_3131_);
lean_dec_ref(v_s_3124_);
v___x_3137_ = ((lean_object*)(l___private_Lake_Util_Version_0__Lake_runVerParse___redArg___closed__0));
v___x_3138_ = lean_string_append(v___x_3137_, v_tail_3136_);
lean_dec_ref(v_tail_3136_);
v___x_3139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3138_);
return v___x_3139_;
}
else
{
lean_object* v___x_3141_; 
lean_dec(v_a_3131_);
if (v_isShared_3134_ == 0)
{
lean_ctor_set(v___x_3133_, 1, v_a_3130_);
lean_ctor_set(v___x_3133_, 0, v_s_3124_);
v___x_3141_ = v___x_3133_;
goto v_reusejp_3140_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_s_3124_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v_a_3130_);
v___x_3141_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3140_;
}
v_reusejp_3140_:
{
lean_object* v___x_3142_; 
v___x_3142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3142_, 0, v___x_3141_);
return v___x_3142_;
}
}
}
}
else
{
lean_object* v_a_3145_; lean_object* v___x_3146_; 
lean_dec_ref(v_s_3124_);
v_a_3145_ = lean_ctor_get(v___x_3129_, 0);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3129_, 2);
v___x_3146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3146_, 0, v_a_3145_);
return v___x_3146_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(lean_object* v_ver_3149_, lean_object* v_as_3150_, size_t v_i_3151_, size_t v_stop_3152_){
_start:
{
uint8_t v___x_3153_; 
v___x_3153_ = lean_usize_dec_eq(v_i_3151_, v_stop_3152_);
if (v___x_3153_ == 0)
{
lean_object* v___x_3154_; uint8_t v___x_3155_; 
v___x_3154_ = lean_array_uget_borrowed(v_as_3150_, v_i_3151_);
v___x_3155_ = l_Lake_VerComparator_test(v___x_3154_, v_ver_3149_);
if (v___x_3155_ == 0)
{
uint8_t v___x_3156_; 
v___x_3156_ = 1;
return v___x_3156_;
}
else
{
size_t v___x_3157_; size_t v___x_3158_; 
v___x_3157_ = ((size_t)1ULL);
v___x_3158_ = lean_usize_add(v_i_3151_, v___x_3157_);
v_i_3151_ = v___x_3158_;
goto _start;
}
}
else
{
uint8_t v___x_3160_; 
v___x_3160_ = 0;
return v___x_3160_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0___boxed(lean_object* v_ver_3161_, lean_object* v_as_3162_, lean_object* v_i_3163_, lean_object* v_stop_3164_){
_start:
{
size_t v_i_boxed_3165_; size_t v_stop_boxed_3166_; uint8_t v_res_3167_; lean_object* v_r_3168_; 
v_i_boxed_3165_ = lean_unbox_usize(v_i_3163_);
lean_dec(v_i_3163_);
v_stop_boxed_3166_ = lean_unbox_usize(v_stop_3164_);
lean_dec(v_stop_3164_);
v_res_3167_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(v_ver_3161_, v_as_3162_, v_i_boxed_3165_, v_stop_boxed_3166_);
lean_dec_ref(v_as_3162_);
lean_dec_ref(v_ver_3161_);
v_r_3168_ = lean_box(v_res_3167_);
return v_r_3168_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(lean_object* v_ver_3169_, lean_object* v_as_3170_, size_t v_i_3171_, size_t v_stop_3172_){
_start:
{
uint8_t v___x_3173_; 
v___x_3173_ = lean_usize_dec_eq(v_i_3171_, v_stop_3172_);
if (v___x_3173_ == 0)
{
uint8_t v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3174_ = 1;
v___x_3175_ = lean_array_uget_borrowed(v_as_3170_, v_i_3171_);
v___x_3176_ = lean_unsigned_to_nat(0u);
v___x_3177_ = lean_array_get_size(v___x_3175_);
v___x_3178_ = lean_nat_dec_lt(v___x_3176_, v___x_3177_);
if (v___x_3178_ == 0)
{
return v___x_3174_;
}
else
{
if (v___x_3178_ == 0)
{
return v___x_3174_;
}
else
{
size_t v___x_3179_; size_t v___x_3180_; uint8_t v___x_3181_; 
v___x_3179_ = ((size_t)0ULL);
v___x_3180_ = lean_usize_of_nat(v___x_3177_);
v___x_3181_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__0(v_ver_3169_, v___x_3175_, v___x_3179_, v___x_3180_);
if (v___x_3181_ == 0)
{
return v___x_3174_;
}
else
{
size_t v___x_3182_; size_t v___x_3183_; 
v___x_3182_ = ((size_t)1ULL);
v___x_3183_ = lean_usize_add(v_i_3171_, v___x_3182_);
v_i_3171_ = v___x_3183_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3185_; 
v___x_3185_ = 0;
return v___x_3185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1___boxed(lean_object* v_ver_3186_, lean_object* v_as_3187_, lean_object* v_i_3188_, lean_object* v_stop_3189_){
_start:
{
size_t v_i_boxed_3190_; size_t v_stop_boxed_3191_; uint8_t v_res_3192_; lean_object* v_r_3193_; 
v_i_boxed_3190_ = lean_unbox_usize(v_i_3188_);
lean_dec(v_i_3188_);
v_stop_boxed_3191_ = lean_unbox_usize(v_stop_3189_);
lean_dec(v_stop_3189_);
v_res_3192_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(v_ver_3186_, v_as_3187_, v_i_boxed_3190_, v_stop_boxed_3191_);
lean_dec_ref(v_as_3187_);
lean_dec_ref(v_ver_3186_);
v_r_3193_ = lean_box(v_res_3192_);
return v_r_3193_;
}
}
LEAN_EXPORT uint8_t l_Lake_VerRange_test(lean_object* v_self_3194_, lean_object* v_ver_3195_){
_start:
{
lean_object* v_clauses_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; uint8_t v___x_3199_; 
v_clauses_3196_ = lean_ctor_get(v_self_3194_, 1);
v___x_3197_ = lean_unsigned_to_nat(0u);
v___x_3198_ = lean_array_get_size(v_clauses_3196_);
v___x_3199_ = lean_nat_dec_lt(v___x_3197_, v___x_3198_);
if (v___x_3199_ == 0)
{
return v___x_3199_;
}
else
{
if (v___x_3199_ == 0)
{
return v___x_3199_;
}
else
{
size_t v___x_3200_; size_t v___x_3201_; uint8_t v___x_3202_; 
v___x_3200_ = ((size_t)0ULL);
v___x_3201_ = lean_usize_of_nat(v___x_3198_);
v___x_3202_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_VerRange_test_spec__1(v_ver_3195_, v_clauses_3196_, v___x_3200_, v___x_3201_);
return v___x_3202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_VerRange_test___boxed(lean_object* v_self_3203_, lean_object* v_ver_3204_){
_start:
{
uint8_t v_res_3205_; lean_object* v_r_3206_; 
v_res_3205_ = l_Lake_VerRange_test(v_self_3203_, v_ver_3204_);
lean_dec_ref(v_ver_3204_);
lean_dec_ref(v_self_3203_);
v_r_3206_ = lean_box(v_res_3205_);
return v_r_3206_;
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
