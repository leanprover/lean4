// Lean compiler output
// Module: Lean.Compiler.NameDemangling
// Imports: import Init.While import Init.Data.String.TakeDrop import Init.Data.String.Search import Init.Data.String.Iterate import Lean.Data.NameTrie public import Lean.Compiler.NameMangling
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
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedNamePart_default;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t l_Lean_instBEqNamePart_beq(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_demangle_x3f(lean_object*);
lean_object* l_Lean_Name_demangle(lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName___boxed(lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___boxed(lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "λ"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_elam_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__2 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_redArg"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__3 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_boxed"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__4 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__4_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_impl"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__5 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_lam"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__6 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_lambda"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__7 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__7_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_elam"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__8 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__8_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_jp"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__9 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__9_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_closed"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__10 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__10_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_lam_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__11 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__11_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "closed"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__12 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__12_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__12_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__13 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__13_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "jp"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__14 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__14_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__14_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__15 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__15_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "impl"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__16 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__16_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__16_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__17 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__17_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "boxed"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__18 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__18_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__18_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__19 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__19_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 6, .m_data = "arity↓"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__20 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__20_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__20_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__21 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__21_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix(lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "spec_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__1_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__1_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__2 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__0_value),((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_at_"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_spec"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__0_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " spec at "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ["};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__0_value;
static const lean_array_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__2 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__3 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody___boxed(lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".cold"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__2;
static lean_once_cell_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lp_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ("};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__2 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "l_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__3 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "initialize_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__4 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__4_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "[module_init] "};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__5 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "initialize_lp_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__6 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "initialize_l_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__7 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__7_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_init_lp_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__8 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__8_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "[init] "};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__9 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__9_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_init_l_"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__10 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore(lean_object*);
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "_lean_main"};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__0 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__0_value;
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__1 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__1_value;
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "[lean] main "};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__2 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__2_value;
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[lean] main"};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__3 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__3_value;
static const lean_ctor_object l_Lean_Name_Demangle_demangleSymbol___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__3_value)}};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__4 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__4_value;
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "lean_apply_"};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__5 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__5_value;
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<apply/"};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__6 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__6_value;
static const lean_string_object l_Lean_Name_Demangle_demangleSymbol___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ">"};
static const lean_object* l_Lean_Name_Demangle_demangleSymbol___closed__7 = (const lean_object*)&l_Lean_Name_Demangle_demangleSymbol___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Name_Demangle_demangleSymbol(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__0(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__1(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "0x"};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__2;
static lean_once_cell_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__3;
static const lean_closure_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__4 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__4_value;
static const lean_closure_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__5 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " + "};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__6 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__7 = (const lean_object*)&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__8;
static lean_once_cell_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__9;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_Demangle_demangleBtLine(lean_object*);
LEAN_EXPORT lean_object* lean_demangle_bt_line_cstr(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg(lean_object* v_pre_1_, lean_object* v_s_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_3_ = lean_string_utf8_byte_size(v_s_2_);
v___x_4_ = lean_string_utf8_byte_size(v_pre_1_);
v___x_5_ = lean_nat_dec_le(v___x_4_, v___x_3_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; 
lean_dec_ref(v_s_2_);
v___x_6_ = lean_box(0);
return v___x_6_;
}
else
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = lean_unsigned_to_nat(0u);
v___x_8_ = lean_string_memcmp(v_s_2_, v_pre_1_, v___x_7_, v___x_7_, v___x_4_);
if (v___x_8_ == 0)
{
lean_object* v___x_9_; 
lean_dec_ref(v_s_2_);
v___x_9_ = lean_box(0);
return v___x_9_;
}
else
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
lean_inc_ref(v_s_2_);
v___x_10_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_10_, 0, v_s_2_);
lean_ctor_set(v___x_10_, 1, v___x_7_);
lean_ctor_set(v___x_10_, 2, v___x_3_);
v___x_11_ = l_String_Slice_pos_x21(v___x_10_, v___x_4_);
lean_dec_ref_known(v___x_10_, 3);
v___x_12_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_12_, 0, v_s_2_);
lean_ctor_set(v___x_12_, 1, v___x_11_);
lean_ctor_set(v___x_12_, 2, v___x_3_);
v___x_13_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_13_, 0, v___x_12_);
return v___x_13_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg___boxed(lean_object* v_pre_14_, lean_object* v_s_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg(v_pre_14_, v_s_15_);
lean_dec_ref(v_pre_14_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0(lean_object* v_pre_17_, lean_object* v_s_18_, lean_object* v_pat_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg(v_pre_17_, v_s_18_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___boxed(lean_object* v_pre_21_, lean_object* v_s_22_, lean_object* v_pat_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0(v_pre_21_, v_s_22_, v_pat_23_);
lean_dec_ref(v_pat_23_);
lean_dec_ref(v_pre_21_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(lean_object* v_s_25_, lean_object* v_pre_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_String_dropPrefix_x3f___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f_spec__0___redArg(v_pre_26_, v_s_25_);
if (!lean_is_scalar(v___x_27_))
{
lean_object* v_val_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_37_; 
v_val_29_ = lean_ctor_get(v___x_27_, 0);
v_isSharedCheck_37_ = !lean_is_exclusive(v___x_27_);
if (v_isSharedCheck_37_ == 0)
{
v___x_31_ = v___x_27_;
v_isShared_32_ = v_isSharedCheck_37_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_val_29_);
lean_dec(v___x_27_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_37_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; lean_object* v___x_35_; 
v___x_33_ = l_String_Slice_toString(v_val_29_);
lean_dec(v_val_29_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 0, v___x_33_);
v___x_35_ = v___x_31_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_33_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
}
else
{
lean_object* v___x_28_; 
v___x_28_ = lean_box(0);
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f___boxed(lean_object* v_s_38_, lean_object* v_pre_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_38_, v_pre_39_);
lean_dec_ref(v_pre_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits_spec__0(lean_object* v_s_41_, lean_object* v_pos_42_){
_start:
{
lean_object* v_str_43_; lean_object* v_startInclusive_44_; lean_object* v_endExclusive_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; uint8_t v_decide_49_; 
v_str_43_ = lean_ctor_get(v_s_41_, 0);
v_startInclusive_44_ = lean_ctor_get(v_s_41_, 1);
v_endExclusive_45_ = lean_ctor_get(v_s_41_, 2);
v___x_46_ = lean_nat_add(v_startInclusive_44_, v_pos_42_);
v___x_47_ = lean_unsigned_to_nat(0u);
v___x_48_ = lean_nat_sub(v_endExclusive_45_, v___x_46_);
v_decide_49_ = lean_nat_dec_eq(v___x_47_, v___x_48_);
lean_dec(v___x_48_);
if (v_decide_49_ == 0)
{
uint32_t v___x_50_; uint32_t v___x_51_; uint8_t v___x_52_; 
v___x_50_ = lean_string_utf8_get_fast(v_str_43_, v___x_46_);
v___x_51_ = 48;
v___x_52_ = lean_uint32_dec_le(v___x_51_, v___x_50_);
if (v___x_52_ == 0)
{
lean_dec(v___x_46_);
return v_pos_42_;
}
else
{
uint32_t v___x_53_; uint8_t v___x_54_; 
v___x_53_ = 57;
v___x_54_ = lean_uint32_dec_le(v___x_50_, v___x_53_);
if (v___x_54_ == 0)
{
lean_dec(v___x_46_);
return v_pos_42_;
}
else
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; uint8_t v___x_58_; 
v___x_55_ = lean_string_utf8_next_fast(v_str_43_, v___x_46_);
v___x_56_ = lean_nat_sub(v___x_55_, v___x_46_);
lean_dec(v___x_46_);
v___x_57_ = lean_nat_add(v_pos_42_, v___x_56_);
lean_dec(v___x_56_);
v___x_58_ = lean_nat_dec_lt(v_pos_42_, v___x_57_);
if (v___x_58_ == 0)
{
lean_dec(v___x_57_);
return v_pos_42_;
}
else
{
lean_dec(v_pos_42_);
v_pos_42_ = v___x_57_;
goto _start;
}
}
}
}
else
{
lean_dec(v___x_46_);
return v_pos_42_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits_spec__0___boxed(lean_object* v_s_60_, lean_object* v_pos_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits_spec__0(v_s_60_, v_pos_61_);
lean_dec_ref(v_s_60_);
return v_res_62_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(lean_object* v_s_63_){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_64_ = lean_string_utf8_byte_size(v_s_63_);
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = lean_nat_dec_eq(v___x_64_, v___x_65_);
if (v___x_66_ == 0)
{
lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v_decide_69_; 
v___x_67_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_67_, 0, v_s_63_);
lean_ctor_set(v___x_67_, 1, v___x_65_);
lean_ctor_set(v___x_67_, 2, v___x_64_);
v___x_68_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits_spec__0(v___x_67_, v___x_65_);
lean_dec_ref_known(v___x_67_, 3);
v_decide_69_ = lean_nat_dec_eq(v___x_68_, v___x_64_);
lean_dec(v___x_68_);
return v_decide_69_;
}
else
{
uint8_t v___x_70_; 
lean_dec_ref(v_s_63_);
v___x_70_ = 0;
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits___boxed(lean_object* v_s_71_){
_start:
{
uint8_t v_res_72_; lean_object* v_r_73_; 
v_res_72_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(v_s_71_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts_go(lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
switch(lean_obj_tag(v_a_74_))
{
case 0:
{
return v_a_75_;
}
case 1:
{
lean_object* v_pre_76_; lean_object* v_str_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v_pre_76_ = lean_ctor_get(v_a_74_, 0);
v_str_77_ = lean_ctor_get(v_a_74_, 1);
lean_inc_ref(v_str_77_);
v___x_78_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_78_, 0, v_str_77_);
v___x_79_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v_a_75_);
v_a_74_ = v_pre_76_;
v_a_75_ = v___x_79_;
goto _start;
}
case 2:
{
lean_object* v_pre_81_; lean_object* v_i_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_pre_81_ = lean_ctor_get(v_a_74_, 0);
v_i_82_ = lean_ctor_get(v_a_74_, 1);
lean_inc(v_i_82_);
v___x_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_83_, 0, v_i_82_);
v___x_84_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v_a_75_);
v_a_74_ = v_pre_81_;
v_a_75_ = v___x_84_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts_go___boxed(lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts_go(v_a_86_, v_a_87_);
lean_dec(v_a_86_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts(lean_object* v_n_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_box(0);
v___x_91_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts_go(v_n_89_, v___x_90_);
v___x_92_ = lean_array_mk(v___x_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts___boxed(lean_object* v_n_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts(v_n_93_);
lean_dec(v_n_93_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName_spec__0(lean_object* v_as_95_, size_t v_i_96_, size_t v_stop_97_, lean_object* v_b_98_){
_start:
{
lean_object* v___y_100_; uint8_t v___x_104_; 
v___x_104_ = lean_usize_dec_eq(v_i_96_, v_stop_97_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; 
v___x_105_ = lean_array_uget_borrowed(v_as_95_, v_i_96_);
if (lean_obj_tag(v___x_105_) == 0)
{
lean_object* v_s_106_; lean_object* v___x_107_; 
v_s_106_ = lean_ctor_get(v___x_105_, 0);
lean_inc_ref(v_s_106_);
v___x_107_ = l_Lean_Name_str___override(v_b_98_, v_s_106_);
v___y_100_ = v___x_107_;
goto v___jp_99_;
}
else
{
lean_object* v_n_108_; lean_object* v___x_109_; 
v_n_108_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_n_108_);
v___x_109_ = l_Lean_Name_num___override(v_b_98_, v_n_108_);
v___y_100_ = v___x_109_;
goto v___jp_99_;
}
}
else
{
return v_b_98_;
}
v___jp_99_:
{
size_t v___x_101_; size_t v___x_102_; 
v___x_101_ = ((size_t)1ULL);
v___x_102_ = lean_usize_add(v_i_96_, v___x_101_);
v_i_96_ = v___x_102_;
v_b_98_ = v___y_100_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName_spec__0___boxed(lean_object* v_as_110_, lean_object* v_i_111_, lean_object* v_stop_112_, lean_object* v_b_113_){
_start:
{
size_t v_i_boxed_114_; size_t v_stop_boxed_115_; lean_object* v_res_116_; 
v_i_boxed_114_ = lean_unbox_usize(v_i_111_);
lean_dec(v_i_111_);
v_stop_boxed_115_ = lean_unbox_usize(v_stop_112_);
lean_dec(v_stop_112_);
v_res_116_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName_spec__0(v_as_110_, v_i_boxed_114_, v_stop_boxed_115_, v_b_113_);
lean_dec_ref(v_as_110_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName(lean_object* v_parts_117_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_118_ = lean_box(0);
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_array_get_size(v_parts_117_);
v___x_121_ = lean_nat_dec_lt(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
return v___x_118_;
}
else
{
size_t v___x_122_; size_t v___x_123_; lean_object* v___x_124_; 
v___x_122_ = ((size_t)0ULL);
v___x_123_ = lean_usize_of_nat(v___x_120_);
v___x_124_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName_spec__0(v_parts_117_, v___x_122_, v___x_123_, v___x_118_);
return v___x_124_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName___boxed(lean_object* v_parts_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName(v_parts_125_);
lean_dec_ref(v_parts_125_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts(lean_object* v_comps_128_){
_start:
{
lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_129_ = lean_array_get_size(v_comps_128_);
v___x_130_ = lean_unsigned_to_nat(0u);
v___x_131_ = lean_nat_dec_eq(v___x_129_, v___x_130_);
if (v___x_131_ == 0)
{
uint8_t v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_132_ = 1;
v___x_133_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_namePartsToName(v_comps_128_);
v___x_134_ = l_Lean_Name_toString(v___x_133_, v___x_132_);
return v___x_134_;
}
else
{
lean_object* v___x_135_; 
v___x_135_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0));
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___boxed(lean_object* v_comps_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts(v_comps_136_);
lean_dec_ref(v_comps_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix(lean_object* v_c_166_){
_start:
{
if (lean_ptr_tag(v_c_166_) == 0)
{
lean_object* v_s_169_; lean_object* v___x_177_; uint8_t v___x_178_; 
v_s_169_ = lean_ctor_get(v_c_166_, 0);
lean_inc_ref(v_s_169_);
lean_dec_ref_known(v_c_166_, 1);
v___x_177_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__3));
v___x_178_ = lean_string_dec_eq(v_s_169_, v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__4));
v___x_180_ = lean_string_dec_eq(v_s_169_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_181_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__5));
v___x_182_ = lean_string_dec_eq(v_s_169_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_183_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__6));
v___x_184_ = lean_string_dec_eq(v_s_169_, v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_185_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__7));
v___x_186_ = lean_string_dec_eq(v_s_169_, v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__8));
v___x_188_ = lean_string_dec_eq(v_s_169_, v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; uint8_t v___x_190_; 
v___x_189_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__9));
v___x_190_ = lean_string_dec_eq(v_s_169_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; uint8_t v___x_192_; 
v___x_191_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__10));
v___x_192_ = lean_string_dec_eq(v_s_169_, v___x_191_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__11));
lean_inc_ref(v_s_169_);
v___x_194_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_169_, v___x_193_);
if (!lean_is_scalar(v___x_194_))
{
lean_object* v_val_195_; uint8_t v___x_196_; 
v_val_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_val_195_);
lean_dec_ref_known(v___x_194_, 1);
v___x_196_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(v_val_195_);
if (v___x_196_ == 0)
{
goto v___jp_170_;
}
else
{
lean_object* v___x_197_; 
lean_dec_ref(v_s_169_);
v___x_197_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__1));
return v___x_197_;
}
}
else
{
goto v___jp_170_;
}
}
else
{
lean_object* v___x_198_; 
lean_dec_ref(v_s_169_);
v___x_198_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__13));
return v___x_198_;
}
}
else
{
lean_object* v___x_199_; 
lean_dec_ref(v_s_169_);
v___x_199_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__15));
return v___x_199_;
}
}
else
{
lean_dec_ref(v_s_169_);
goto v___jp_167_;
}
}
else
{
lean_dec_ref(v_s_169_);
goto v___jp_167_;
}
}
else
{
lean_dec_ref(v_s_169_);
goto v___jp_167_;
}
}
else
{
lean_object* v___x_200_; 
lean_dec_ref(v_s_169_);
v___x_200_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__17));
return v___x_200_;
}
}
else
{
lean_object* v___x_201_; 
lean_dec_ref(v_s_169_);
v___x_201_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__19));
return v___x_201_;
}
}
else
{
lean_object* v___x_202_; 
lean_dec_ref(v_s_169_);
v___x_202_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__21));
return v___x_202_;
}
v___jp_170_:
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__2));
v___x_172_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_169_, v___x_171_);
if (!lean_is_scalar(v___x_172_))
{
lean_object* v_val_173_; uint8_t v___x_174_; 
v_val_173_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_val_173_);
lean_dec_ref_known(v___x_172_, 1);
v___x_174_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(v_val_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; 
v___x_175_ = lean_box(0);
return v___x_175_;
}
else
{
lean_object* v___x_176_; 
v___x_176_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__1));
return v___x_176_;
}
}
else
{
return v___x_172_;
}
}
}
else
{
lean_object* v___x_203_; 
lean_dec_ref(v_c_166_);
v___x_203_ = lean_box(0);
return v___x_203_;
}
v___jp_167_:
{
lean_object* v___x_168_; 
v___x_168_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix___closed__1));
return v___x_168_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex(lean_object* v_c_205_){
_start:
{
if (lean_ptr_tag(v_c_205_) == 0)
{
lean_object* v_s_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v_s_206_ = lean_ctor_get(v_c_205_, 0);
lean_inc_ref(v_s_206_);
lean_dec_ref_known(v_c_205_, 1);
v___x_207_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex___closed__0));
v___x_208_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_206_, v___x_207_);
if (!lean_is_scalar(v___x_208_))
{
lean_object* v_val_210_; uint8_t v___x_211_; 
v_val_210_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_208_, 1);
v___x_211_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(v_val_210_);
return v___x_211_;
}
else
{
uint8_t v___x_209_; 
v___x_209_ = 0;
return v___x_209_;
}
}
else
{
uint8_t v___x_212_; 
lean_dec_ref(v_c_205_);
v___x_212_ = 0;
return v___x_212_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex___boxed(lean_object* v_c_213_){
_start:
{
uint8_t v_res_214_; lean_object* v_r_215_; 
v_res_214_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex(v_c_213_);
v_r_215_ = lean_box(v_res_214_);
return v_r_215_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(lean_object* v_x_216_, lean_object* v_x_217_){
_start:
{
if (!lean_is_scalar(v_x_216_))
{
if (!lean_is_scalar(v_x_217_))
{
lean_object* v_val_221_; lean_object* v_val_222_; uint8_t v___x_223_; 
v_val_221_ = lean_ctor_get(v_x_216_, 0);
v_val_222_ = lean_ctor_get(v_x_217_, 0);
v___x_223_ = l_Lean_instBEqNamePart_beq(v_val_221_, v_val_222_);
return v___x_223_;
}
else
{
uint8_t v___x_220_; 
v___x_220_ = 0;
return v___x_220_;
}
}
else
{
if (!lean_is_scalar(v_x_217_))
{
uint8_t v___x_219_; 
v___x_219_ = 0;
return v___x_219_;
}
else
{
uint8_t v___x_218_; 
v___x_218_ = 1;
return v___x_218_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0___boxed(lean_object* v_x_224_, lean_object* v_x_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(v_x_224_, v_x_225_);
lean_dec(v_x_225_);
lean_dec(v_x_224_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg(lean_object* v_stop_235_, lean_object* v_start_236_, lean_object* v___x_237_, lean_object* v_comps_238_, lean_object* v_range_239_, lean_object* v_b_240_, lean_object* v_i_241_){
_start:
{
lean_object* v_stop_242_; lean_object* v_step_243_; uint8_t v___x_244_; 
v_stop_242_ = lean_ctor_get(v_range_239_, 1);
v_step_243_ = lean_ctor_get(v_range_239_, 2);
v___x_244_ = lean_nat_dec_lt(v_i_241_, v_stop_242_);
if (v___x_244_ == 0)
{
lean_dec(v_i_241_);
lean_dec(v_start_236_);
lean_inc_ref(v_b_240_);
return v_b_240_;
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; lean_object* v___y_252_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_245_ = lean_box(0);
v___x_246_ = lean_box(0);
v___x_247_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__0));
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_unsigned_to_nat(3u);
v___x_250_ = lean_nat_dec_le(v___x_249_, v___x_237_);
v___x_267_ = lean_array_get_size(v_comps_238_);
v___x_268_ = lean_nat_dec_lt(v_i_241_, v___x_267_);
if (v___x_268_ == 0)
{
v___y_252_ = v___x_245_;
goto v___jp_251_;
}
else
{
lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_269_ = lean_array_fget_borrowed(v_comps_238_, v_i_241_);
lean_inc(v___x_269_);
v___x_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
v___y_252_ = v___x_270_;
goto v___jp_251_;
}
v___jp_251_:
{
lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_253_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__2));
v___x_254_ = l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(v___y_252_, v___x_253_);
lean_dec(v___y_252_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; 
v___x_255_ = lean_nat_add(v_i_241_, v_step_243_);
lean_dec(v_i_241_);
v_b_240_ = v___x_247_;
v_i_241_ = v___x_255_;
goto _start;
}
else
{
lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_257_ = lean_nat_add(v_i_241_, v___x_248_);
lean_dec(v_i_241_);
v___x_258_ = lean_nat_dec_lt(v___x_257_, v_stop_235_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec(v___x_257_);
v___x_259_ = lean_box(v___x_258_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v_start_236_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___x_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v___x_246_);
return v___x_262_;
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; 
lean_dec(v_start_236_);
v___x_263_ = lean_box(v___x_250_);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v___x_257_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
v___x_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
v___x_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_265_);
lean_ctor_set(v___x_266_, 1, v___x_246_);
return v___x_266_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___boxed(lean_object* v_stop_271_, lean_object* v_start_272_, lean_object* v___x_273_, lean_object* v_comps_274_, lean_object* v_range_275_, lean_object* v_b_276_, lean_object* v_i_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg(v_stop_271_, v_start_272_, v___x_273_, v_comps_274_, v_range_275_, v_b_276_, v_i_277_);
lean_dec_ref(v_b_276_);
lean_dec_ref(v_range_275_);
lean_dec_ref(v_comps_274_);
lean_dec(v___x_273_);
lean_dec(v_stop_271_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate(lean_object* v_comps_284_, lean_object* v_start_285_, lean_object* v_stop_286_){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___y_290_; uint8_t v___x_312_; 
v___x_287_ = lean_unsigned_to_nat(3u);
v___x_288_ = lean_nat_sub(v_stop_286_, v_start_285_);
v___x_312_ = lean_nat_dec_le(v___x_287_, v___x_288_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_314_; 
lean_dec(v___x_288_);
lean_dec(v_stop_286_);
v___x_313_ = lean_box(v___x_312_);
v___x_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_314_, 0, v_start_285_);
lean_ctor_set(v___x_314_, 1, v___x_313_);
return v___x_314_;
}
else
{
lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_315_ = lean_array_get_size(v_comps_284_);
v___x_316_ = lean_nat_dec_lt(v_start_285_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; 
v___x_317_ = lean_box(0);
v___y_290_ = v___x_317_;
goto v___jp_289_;
}
else
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = lean_array_fget_borrowed(v_comps_284_, v_start_285_);
lean_inc(v___x_318_);
v___x_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
v___y_290_ = v___x_319_;
goto v___jp_289_;
}
}
v___jp_289_:
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__2));
v___x_292_ = l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(v___y_290_, v___x_291_);
lean_dec(v___y_290_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; 
lean_dec(v___x_288_);
lean_dec(v_stop_286_);
v___x_293_ = lean_box(v___x_292_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v_start_285_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
return v___x_294_;
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v_fst_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_310_; 
v___x_295_ = lean_unsigned_to_nat(1u);
v___x_296_ = lean_nat_add(v_start_285_, v___x_295_);
lean_inc(v_stop_286_);
lean_inc(v___x_296_);
v___x_297_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
lean_ctor_set(v___x_297_, 1, v_stop_286_);
lean_ctor_set(v___x_297_, 2, v___x_295_);
v___x_298_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__0));
lean_inc(v_start_285_);
v___x_299_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg(v_stop_286_, v_start_285_, v___x_288_, v_comps_284_, v___x_297_, v___x_298_, v___x_296_);
lean_dec_ref_known(v___x_297_, 3);
lean_dec(v___x_288_);
lean_dec(v_stop_286_);
v_fst_300_ = lean_ctor_get(v___x_299_, 0);
v_isSharedCheck_310_ = !lean_is_exclusive(v___x_299_);
if (v_isSharedCheck_310_ == 0)
{
lean_object* v_unused_311_; 
v_unused_311_ = lean_ctor_get(v___x_299_, 1);
lean_dec(v_unused_311_);
v___x_302_ = v___x_299_;
v_isShared_303_ = v_isSharedCheck_310_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_fst_300_);
lean_dec(v___x_299_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_310_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
if (!lean_is_scalar(v_fst_300_))
{
lean_object* v_val_309_; 
lean_del_object(v___x_302_);
lean_dec(v_start_285_);
v_val_309_ = lean_ctor_get(v_fst_300_, 0);
lean_inc(v_val_309_);
lean_dec_ref_known(v_fst_300_, 1);
return v_val_309_;
}
else
{
uint8_t v___x_304_; lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_304_ = 0;
v___x_305_ = lean_box(v___x_304_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v___x_305_);
lean_ctor_set(v___x_302_, 0, v_start_285_);
v___x_307_ = v___x_302_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_start_285_);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___boxed(lean_object* v_comps_320_, lean_object* v_start_321_, lean_object* v_stop_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate(v_comps_320_, v_start_321_, v_stop_322_);
lean_dec_ref(v_comps_320_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1(lean_object* v_stop_324_, lean_object* v_start_325_, lean_object* v___x_326_, lean_object* v_comps_327_, lean_object* v_range_328_, lean_object* v_b_329_, lean_object* v_i_330_, lean_object* v_hs_331_, lean_object* v_hl_332_){
_start:
{
lean_object* v___x_333_; 
v___x_333_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg(v_stop_324_, v_start_325_, v___x_326_, v_comps_327_, v_range_328_, v_b_329_, v_i_330_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___boxed(lean_object* v_stop_334_, lean_object* v_start_335_, lean_object* v___x_336_, lean_object* v_comps_337_, lean_object* v_range_338_, lean_object* v_b_339_, lean_object* v_i_340_, lean_object* v_hs_341_, lean_object* v_hl_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1(v_stop_334_, v_start_335_, v___x_336_, v_comps_337_, v_range_338_, v_b_339_, v_i_340_, v_hs_341_, v_hl_342_);
lean_dec_ref(v_b_339_);
lean_dec_ref(v_range_338_);
lean_dec_ref(v_comps_337_);
lean_dec(v___x_336_);
lean_dec(v_stop_334_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg(lean_object* v___x_344_, lean_object* v_comps_345_, lean_object* v_range_346_, lean_object* v_b_347_, lean_object* v_i_348_){
_start:
{
lean_object* v_stop_349_; lean_object* v_step_350_; lean_object* v_a_352_; uint8_t v___x_355_; 
v_stop_349_ = lean_ctor_get(v_range_346_, 1);
v_step_350_ = lean_ctor_get(v_range_346_, 2);
v___x_355_ = lean_nat_dec_lt(v_i_348_, v_stop_349_);
if (v___x_355_ == 0)
{
lean_dec(v_i_348_);
lean_inc(v_b_347_);
return v_b_347_;
}
else
{
lean_object* v___x_356_; lean_object* v___y_358_; lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_363_ = lean_array_get_size(v_comps_345_);
v___x_364_ = lean_nat_dec_lt(v_i_348_, v___x_363_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; 
v___x_365_ = lean_box(0);
v___y_358_ = v___x_365_;
goto v___jp_357_;
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = lean_array_fget_borrowed(v_comps_345_, v_i_348_);
lean_inc(v___x_366_);
v___x_367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
v___y_358_ = v___x_367_;
goto v___jp_357_;
}
v___jp_357_:
{
lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_359_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__1___redArg___closed__2));
v___x_360_ = l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(v___y_358_, v___x_359_);
lean_dec(v___y_358_);
if (v___x_360_ == 0)
{
v_a_352_ = v_b_347_;
goto v___jp_351_;
}
else
{
lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_361_ = lean_nat_add(v_i_348_, v___x_356_);
v___x_362_ = lean_nat_dec_lt(v___x_361_, v___x_344_);
if (v___x_362_ == 0)
{
lean_dec(v___x_361_);
v_a_352_ = v_b_347_;
goto v___jp_351_;
}
else
{
lean_dec(v_i_348_);
return v___x_361_;
}
}
}
}
v___jp_351_:
{
lean_object* v___x_353_; 
v___x_353_ = lean_nat_add(v_i_348_, v_step_350_);
lean_dec(v_i_348_);
v_b_347_ = v_a_352_;
v_i_348_ = v___x_353_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg___boxed(lean_object* v___x_368_, lean_object* v_comps_369_, lean_object* v_range_370_, lean_object* v_b_371_, lean_object* v_i_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg(v___x_368_, v_comps_369_, v_range_370_, v_b_371_, v_i_372_);
lean_dec(v_b_371_);
lean_dec_ref(v_range_370_);
lean_dec_ref(v_comps_369_);
lean_dec(v___x_368_);
return v_res_373_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0_spec__0(lean_object* v_a_374_, lean_object* v_as_375_, size_t v_i_376_, size_t v_stop_377_){
_start:
{
uint8_t v___x_378_; 
v___x_378_ = lean_usize_dec_eq(v_i_376_, v_stop_377_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_379_ = lean_array_uget_borrowed(v_as_375_, v_i_376_);
v___x_380_ = lean_string_dec_eq(v_a_374_, v___x_379_);
if (v___x_380_ == 0)
{
size_t v___x_381_; size_t v___x_382_; 
v___x_381_ = ((size_t)1ULL);
v___x_382_ = lean_usize_add(v_i_376_, v___x_381_);
v_i_376_ = v___x_382_;
goto _start;
}
else
{
return v___x_380_;
}
}
else
{
uint8_t v___x_384_; 
v___x_384_ = 0;
return v___x_384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0_spec__0___boxed(lean_object* v_a_385_, lean_object* v_as_386_, lean_object* v_i_387_, lean_object* v_stop_388_){
_start:
{
size_t v_i_boxed_389_; size_t v_stop_boxed_390_; uint8_t v_res_391_; lean_object* v_r_392_; 
v_i_boxed_389_ = lean_unbox_usize(v_i_387_);
lean_dec(v_i_387_);
v_stop_boxed_390_ = lean_unbox_usize(v_stop_388_);
lean_dec(v_stop_388_);
v_res_391_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0_spec__0(v_a_385_, v_as_386_, v_i_boxed_389_, v_stop_boxed_390_);
lean_dec_ref(v_as_386_);
lean_dec_ref(v_a_385_);
v_r_392_ = lean_box(v_res_391_);
return v_r_392_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0(lean_object* v_as_393_, lean_object* v_a_394_){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_395_ = lean_unsigned_to_nat(0u);
v___x_396_ = lean_array_get_size(v_as_393_);
v___x_397_ = lean_nat_dec_lt(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
return v___x_397_;
}
else
{
size_t v___x_398_; size_t v___x_399_; uint8_t v___x_400_; 
v___x_398_ = ((size_t)0ULL);
v___x_399_ = lean_usize_of_nat(v___x_396_);
v___x_400_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0_spec__0(v_a_394_, v_as_393_, v___x_398_, v___x_399_);
return v___x_400_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0___boxed(lean_object* v_as_401_, lean_object* v_a_402_){
_start:
{
uint8_t v_res_403_; lean_object* v_r_404_; 
v_res_403_ = l_Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0(v_as_401_, v_a_402_);
lean_dec_ref(v_a_402_);
lean_dec_ref(v_as_401_);
v_r_404_ = lean_box(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg(lean_object* v_comps_405_, lean_object* v_range_406_, lean_object* v_b_407_, lean_object* v_i_408_){
_start:
{
lean_object* v_stop_409_; lean_object* v_step_410_; lean_object* v_a_412_; uint8_t v___x_415_; 
v_stop_409_ = lean_ctor_get(v_range_406_, 1);
v_step_410_ = lean_ctor_get(v_range_406_, 2);
v___x_415_ = lean_nat_dec_lt(v_i_408_, v_stop_409_);
if (v___x_415_ == 0)
{
lean_dec(v_i_408_);
return v_b_407_;
}
else
{
lean_object* v_fst_416_; lean_object* v_snd_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_441_; 
v_fst_416_ = lean_ctor_get(v_b_407_, 0);
v_snd_417_ = lean_ctor_get(v_b_407_, 1);
v_isSharedCheck_441_ = !lean_is_exclusive(v_b_407_);
if (v_isSharedCheck_441_ == 0)
{
v___x_419_ = v_b_407_;
v_isShared_420_ = v_isSharedCheck_441_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_snd_417_);
lean_inc(v_fst_416_);
lean_dec(v_b_407_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_441_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_421_ = l_Lean_instInhabitedNamePart_default;
v___x_422_ = lean_array_get_borrowed(v___x_421_, v_comps_405_, v_i_408_);
lean_inc(v___x_422_);
v___x_423_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix(v___x_422_);
if (!lean_is_scalar(v___x_423_))
{
lean_object* v_val_432_; uint8_t v___x_433_; 
v_val_432_ = lean_ctor_get(v___x_423_, 0);
lean_inc(v_val_432_);
lean_dec_ref_known(v___x_423_, 1);
v___x_433_ = l_Array_contains___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__0(v_snd_417_, v_val_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_436_; 
v___x_434_ = lean_array_push(v_snd_417_, v_val_432_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v___x_434_);
v___x_436_ = v___x_419_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_fst_416_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v___x_434_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
v_a_412_ = v___x_436_;
goto v___jp_411_;
}
}
else
{
lean_object* v___x_439_; 
lean_dec(v_val_432_);
if (v_isShared_420_ == 0)
{
v___x_439_ = v___x_419_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_fst_416_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v_snd_417_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
v_a_412_ = v___x_439_;
goto v___jp_411_;
}
}
}
else
{
uint8_t v___x_424_; 
lean_inc(v___x_422_);
v___x_424_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isSpecIndex(v___x_422_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___x_427_; 
lean_inc(v___x_422_);
v___x_425_ = lean_array_push(v_fst_416_, v___x_422_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 0, v___x_425_);
v___x_427_ = v___x_419_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_425_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v_snd_417_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
v_a_412_ = v___x_427_;
goto v___jp_411_;
}
}
else
{
lean_object* v___x_430_; 
if (v_isShared_420_ == 0)
{
v___x_430_ = v___x_419_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_fst_416_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_snd_417_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
v_a_412_ = v___x_430_;
goto v___jp_411_;
}
}
}
}
}
v___jp_411_:
{
lean_object* v___x_413_; 
v___x_413_ = lean_nat_add(v_i_408_, v_step_410_);
lean_dec(v_i_408_);
v_b_407_ = v_a_412_;
v_i_408_ = v___x_413_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg___boxed(lean_object* v_comps_442_, lean_object* v_range_443_, lean_object* v_b_444_, lean_object* v_i_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg(v_comps_442_, v_range_443_, v_b_444_, v_i_445_);
lean_dec_ref(v_range_443_);
lean_dec_ref(v_comps_442_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext(lean_object* v_comps_451_){
_start:
{
lean_object* v_begin___453_; lean_object* v_begin___469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___y_473_; uint8_t v___x_479_; 
v_begin___469_ = lean_unsigned_to_nat(0u);
v___x_470_ = lean_unsigned_to_nat(3u);
v___x_471_ = lean_array_get_size(v_comps_451_);
v___x_479_ = lean_nat_dec_le(v___x_470_, v___x_471_);
if (v___x_479_ == 0)
{
v_begin___453_ = v_begin___469_;
goto v___jp_452_;
}
else
{
uint8_t v___x_480_; 
v___x_480_ = lean_nat_dec_lt(v_begin___469_, v___x_471_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; 
v___x_481_ = lean_box(0);
v___y_473_ = v___x_481_;
goto v___jp_472_;
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_array_fget_borrowed(v_comps_451_, v_begin___469_);
lean_inc(v___x_482_);
v___x_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
v___y_473_ = v___x_483_;
goto v___jp_472_;
}
}
v___jp_452_:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v_fst_459_; lean_object* v_snd_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_468_; 
v___x_454_ = lean_array_get_size(v_comps_451_);
v___x_455_ = lean_unsigned_to_nat(1u);
lean_inc(v_begin___453_);
v___x_456_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_456_, 0, v_begin___453_);
lean_ctor_set(v___x_456_, 1, v___x_454_);
lean_ctor_set(v___x_456_, 2, v___x_455_);
v___x_457_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___closed__1));
v___x_458_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg(v_comps_451_, v___x_456_, v___x_457_, v_begin___453_);
lean_dec_ref_known(v___x_456_, 3);
v_fst_459_ = lean_ctor_get(v___x_458_, 0);
v_snd_460_ = lean_ctor_get(v___x_458_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_468_ == 0)
{
v___x_462_ = v___x_458_;
v_isShared_463_ = v_isSharedCheck_468_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_snd_460_);
lean_inc(v_fst_459_);
lean_dec(v___x_458_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_468_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_464_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts(v_fst_459_);
lean_dec(v_fst_459_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 0, v___x_464_);
v___x_466_ = v___x_462_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_snd_460_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
v___jp_472_:
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate___closed__2));
v___x_475_ = l_instBEqOption_beq___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate_spec__0(v___y_473_, v___x_474_);
lean_dec(v___y_473_);
if (v___x_475_ == 0)
{
v_begin___453_ = v_begin___469_;
goto v___jp_452_;
}
else
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v___x_471_);
lean_ctor_set(v___x_477_, 2, v___x_476_);
v___x_478_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg(v___x_471_, v_comps_451_, v___x_477_, v_begin___469_, v___x_476_);
lean_dec_ref_known(v___x_477_, 3);
v_begin___453_ = v___x_478_;
goto v___jp_452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext___boxed(lean_object* v_comps_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext(v_comps_484_);
lean_dec_ref(v_comps_484_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1(lean_object* v_comps_486_, lean_object* v_range_487_, lean_object* v_b_488_, lean_object* v_i_489_, lean_object* v_hs_490_, lean_object* v_hl_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___redArg(v_comps_486_, v_range_487_, v_b_488_, v_i_489_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1___boxed(lean_object* v_comps_493_, lean_object* v_range_494_, lean_object* v_b_495_, lean_object* v_i_496_, lean_object* v_hs_497_, lean_object* v_hl_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__1(v_comps_493_, v_range_494_, v_b_495_, v_i_496_, v_hs_497_, v_hl_498_);
lean_dec_ref(v_range_494_);
lean_dec_ref(v_comps_493_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2(lean_object* v___x_500_, lean_object* v_comps_501_, lean_object* v_range_502_, lean_object* v_b_503_, lean_object* v_i_504_, lean_object* v_hs_505_, lean_object* v_hl_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___redArg(v___x_500_, v_comps_501_, v_range_502_, v_b_503_, v_i_504_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2___boxed(lean_object* v___x_508_, lean_object* v_comps_509_, lean_object* v_range_510_, lean_object* v_b_511_, lean_object* v_i_512_, lean_object* v_hs_513_, lean_object* v_hl_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext_spec__2(v___x_508_, v_comps_509_, v_range_510_, v_b_511_, v_i_512_, v_hs_513_, v_hl_514_);
lean_dec(v_b_511_);
lean_dec_ref(v_range_510_);
lean_dec_ref(v_comps_509_);
lean_dec(v___x_508_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg(lean_object* v___x_519_, lean_object* v_range_520_, lean_object* v_b_521_, lean_object* v_i_522_){
_start:
{
lean_object* v_stop_523_; lean_object* v_step_524_; uint8_t v___x_525_; 
v_stop_523_ = lean_ctor_get(v_range_520_, 1);
v_step_524_ = lean_ctor_get(v_range_520_, 2);
v___x_525_ = lean_nat_dec_lt(v_i_522_, v_stop_523_);
if (v___x_525_ == 0)
{
lean_dec(v_i_522_);
lean_inc(v_b_521_);
return v_b_521_;
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_526_ = l_Lean_instInhabitedNamePart_default;
v___x_527_ = lean_array_get_borrowed(v___x_526_, v___x_519_, v_i_522_);
v___x_528_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__1));
v___x_529_ = l_Lean_instBEqNamePart_beq(v___x_527_, v___x_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; 
v___x_530_ = lean_nat_add(v_i_522_, v_step_524_);
lean_dec(v_i_522_);
v_i_522_ = v___x_530_;
goto _start;
}
else
{
lean_object* v___x_532_; 
v___x_532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_532_, 0, v_i_522_);
return v___x_532_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___boxed(lean_object* v___x_533_, lean_object* v_range_534_, lean_object* v_b_535_, lean_object* v_i_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg(v___x_533_, v_range_534_, v_b_535_, v_i_536_);
lean_dec(v_b_535_);
lean_dec_ref(v_range_534_);
lean_dec_ref(v___x_533_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__5(lean_object* v___x_538_, lean_object* v_as_539_, size_t v_sz_540_, size_t v_i_541_, lean_object* v_b_542_){
_start:
{
lean_object* v_a_544_; uint8_t v___x_548_; 
v___x_548_ = lean_usize_dec_lt(v_i_541_, v_sz_540_);
if (v___x_548_ == 0)
{
return v_b_542_;
}
else
{
lean_object* v_a_549_; lean_object* v___x_550_; lean_object* v_name_553_; lean_object* v_flags_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v_a_549_ = lean_array_uget_borrowed(v_as_539_, v_i_541_);
v___x_550_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_processSpecContext(v_a_549_);
v_name_553_ = lean_ctor_get(v___x_550_, 0);
v_flags_554_ = lean_ctor_get(v___x_550_, 1);
v___x_555_ = lean_unsigned_to_nat(0u);
v___x_556_ = lean_string_utf8_byte_size(v_name_553_);
v___x_557_ = lean_nat_dec_eq(v___x_556_, v___x_555_);
if (v___x_557_ == 0)
{
goto v___jp_551_;
}
else
{
uint8_t v_skipNext_558_; 
v_skipNext_558_ = lean_nat_dec_eq(v___x_538_, v___x_555_);
if (v_skipNext_558_ == 0)
{
lean_object* v___x_559_; uint8_t v___x_560_; 
v___x_559_ = lean_array_get_size(v_flags_554_);
v___x_560_ = lean_nat_dec_eq(v___x_559_, v___x_555_);
if (v___x_560_ == 0)
{
goto v___jp_551_;
}
else
{
lean_dec_ref(v___x_550_);
v_a_544_ = v_b_542_;
goto v___jp_543_;
}
}
else
{
goto v___jp_551_;
}
}
v___jp_551_:
{
lean_object* v___x_552_; 
v___x_552_ = lean_array_push(v_b_542_, v___x_550_);
v_a_544_ = v___x_552_;
goto v___jp_543_;
}
}
v___jp_543_:
{
size_t v___x_545_; size_t v___x_546_; 
v___x_545_ = ((size_t)1ULL);
v___x_546_ = lean_usize_add(v_i_541_, v___x_545_);
v_i_541_ = v___x_546_;
v_b_542_ = v_a_544_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__5___boxed(lean_object* v___x_561_, lean_object* v_as_562_, lean_object* v_sz_563_, lean_object* v_i_564_, lean_object* v_b_565_){
_start:
{
size_t v_sz_boxed_566_; size_t v_i_boxed_567_; lean_object* v_res_568_; 
v_sz_boxed_566_ = lean_unbox_usize(v_sz_563_);
lean_dec(v_sz_563_);
v_i_boxed_567_ = lean_unbox_usize(v_i_564_);
lean_dec(v_i_564_);
v_res_568_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__5(v___x_561_, v_as_562_, v_sz_boxed_566_, v_i_boxed_567_, v_b_565_);
lean_dec_ref(v_as_562_);
lean_dec(v___x_561_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg(lean_object* v_range_570_, lean_object* v_b_571_, lean_object* v_i_572_){
_start:
{
lean_object* v_stop_573_; lean_object* v_step_574_; lean_object* v_a_576_; uint8_t v___x_579_; 
v_stop_573_ = lean_ctor_get(v_range_570_, 1);
v_step_574_ = lean_ctor_get(v_range_570_, 2);
v___x_579_ = lean_nat_dec_lt(v_i_572_, v_stop_573_);
if (v___x_579_ == 0)
{
lean_dec(v_i_572_);
lean_inc_ref(v_b_571_);
return v_b_571_;
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = l_Lean_instInhabitedNamePart_default;
v___x_581_ = lean_array_get_borrowed(v___x_580_, v_b_571_, v_i_572_);
if (lean_obj_tag(v___x_581_) == 0)
{
lean_object* v_s_582_; lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v_s_582_ = lean_ctor_get(v___x_581_, 0);
v___x_583_ = lean_string_utf8_byte_size(v_s_582_);
v___x_584_ = lean_unsigned_to_nat(2u);
v___x_585_ = lean_nat_dec_le(v___x_584_, v___x_583_);
if (v___x_585_ == 0)
{
v_a_576_ = v_b_571_;
goto v___jp_575_;
}
else
{
lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_587_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg___closed__0));
v___x_588_ = lean_string_memcmp(v_s_582_, v___x_587_, v___x_586_, v___x_586_, v___x_584_);
if (v___x_588_ == 0)
{
v_a_576_ = v_b_571_;
goto v___jp_575_;
}
else
{
lean_object* v___x_589_; 
v___x_589_ = l_Array_extract___redArg(v_b_571_, v___x_586_, v_i_572_);
return v___x_589_;
}
}
}
else
{
v_a_576_ = v_b_571_;
goto v___jp_575_;
}
}
v___jp_575_:
{
lean_object* v___x_577_; 
v___x_577_ = lean_nat_add(v_i_572_, v_step_574_);
lean_dec(v_i_572_);
v_b_571_ = v_a_576_;
v_i_572_ = v___x_577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg___boxed(lean_object* v_range_590_, lean_object* v_b_591_, lean_object* v_i_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg(v_range_590_, v_b_591_, v_i_592_);
lean_dec_ref(v_b_591_);
lean_dec_ref(v_range_590_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg(lean_object* v___x_599_, lean_object* v___x_600_, lean_object* v_range_601_, lean_object* v_b_602_, lean_object* v_i_603_){
_start:
{
lean_object* v_stop_604_; lean_object* v_step_605_; lean_object* v_a_607_; uint8_t v___x_610_; 
v_stop_604_ = lean_ctor_get(v_range_601_, 1);
v_step_605_ = lean_ctor_get(v_range_601_, 2);
v___x_610_ = lean_nat_dec_lt(v_i_603_, v_stop_604_);
if (v___x_610_ == 0)
{
lean_dec(v_i_603_);
return v_b_602_;
}
else
{
lean_object* v_snd_611_; lean_object* v_snd_612_; lean_object* v_fst_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_709_; 
v_snd_611_ = lean_ctor_get(v_b_602_, 1);
lean_inc(v_snd_611_);
v_snd_612_ = lean_ctor_get(v_snd_611_, 1);
lean_inc(v_snd_612_);
v_fst_613_ = lean_ctor_get(v_b_602_, 0);
v_isSharedCheck_709_ = !lean_is_exclusive(v_b_602_);
if (v_isSharedCheck_709_ == 0)
{
lean_object* v_unused_710_; 
v_unused_710_ = lean_ctor_get(v_b_602_, 1);
lean_dec(v_unused_710_);
v___x_615_ = v_b_602_;
v_isShared_616_ = v_isSharedCheck_709_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_fst_613_);
lean_dec(v_b_602_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_709_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v_fst_617_; lean_object* v___x_619_; uint8_t v_isShared_620_; uint8_t v_isSharedCheck_707_; 
v_fst_617_ = lean_ctor_get(v_snd_611_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v_snd_611_);
if (v_isSharedCheck_707_ == 0)
{
lean_object* v_unused_708_; 
v_unused_708_ = lean_ctor_get(v_snd_611_, 1);
lean_dec(v_unused_708_);
v___x_619_ = v_snd_611_;
v_isShared_620_ = v_isSharedCheck_707_;
goto v_resetjp_618_;
}
else
{
lean_inc(v_fst_617_);
lean_dec(v_snd_611_);
v___x_619_ = lean_box(0);
v_isShared_620_ = v_isSharedCheck_707_;
goto v_resetjp_618_;
}
v_resetjp_618_:
{
lean_object* v_fst_621_; lean_object* v_snd_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_706_; 
v_fst_621_ = lean_ctor_get(v_snd_612_, 0);
v_snd_622_ = lean_ctor_get(v_snd_612_, 1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_snd_612_);
if (v_isSharedCheck_706_ == 0)
{
v___x_624_ = v_snd_612_;
v_isShared_625_ = v_isSharedCheck_706_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_snd_622_);
lean_inc(v_fst_621_);
lean_dec(v_snd_612_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_706_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_626_ = lean_unsigned_to_nat(0u);
v___x_627_ = lean_unbox(v_snd_622_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_659_; uint8_t v___x_660_; 
v___x_628_ = l_Lean_instInhabitedNamePart_default;
v___x_629_ = lean_array_get_borrowed(v___x_628_, v___x_599_, v_i_603_);
v___x_659_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg___closed__1));
v___x_660_ = l_Lean_instBEqNamePart_beq(v___x_629_, v___x_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; uint8_t v_cont_664_; lean_object* v_entries_666_; lean_object* v_currentCtx_667_; 
v___x_661_ = lean_box(0);
v___x_662_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__0));
v___x_663_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__1));
v_cont_664_ = l_Lean_instBEqNamePart_beq(v___x_629_, v___x_663_);
if (v_cont_664_ == 0)
{
if (lean_obj_tag(v___x_629_) == 0)
{
lean_object* v_s_672_; lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v___x_675_; 
v_s_672_ = lean_ctor_get(v___x_629_, 0);
v___x_673_ = lean_string_utf8_byte_size(v_s_672_);
v___x_674_ = lean_unsigned_to_nat(5u);
v___x_675_ = lean_nat_dec_le(v___x_674_, v___x_673_);
if (v___x_675_ == 0)
{
goto v___jp_630_;
}
else
{
uint8_t v___x_676_; 
v___x_676_ = lean_string_memcmp(v_s_672_, v___x_662_, v___x_626_, v___x_626_, v___x_674_);
if (v___x_676_ == 0)
{
goto v___jp_630_;
}
else
{
lean_del_object(v___x_624_);
lean_del_object(v___x_619_);
lean_del_object(v___x_615_);
if (lean_obj_tag(v_fst_617_) == 1)
{
lean_object* v_val_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v_val_677_ = lean_ctor_get(v_fst_617_, 0);
lean_inc(v_val_677_);
lean_dec_ref_known(v_fst_617_, 1);
v___x_678_ = lean_array_push(v_fst_613_, v_val_677_);
v___x_679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_679_, 0, v_fst_621_);
lean_ctor_set(v___x_679_, 1, v_snd_622_);
v___x_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_680_, 0, v___x_661_);
lean_ctor_set(v___x_680_, 1, v___x_679_);
v___x_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_681_, 0, v___x_678_);
lean_ctor_set(v___x_681_, 1, v___x_680_);
v_a_607_ = v___x_681_;
goto v___jp_606_;
}
else
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_682_, 0, v_fst_621_);
lean_ctor_set(v___x_682_, 1, v_snd_622_);
v___x_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_683_, 0, v_fst_617_);
lean_ctor_set(v___x_683_, 1, v___x_682_);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v_fst_613_);
lean_ctor_set(v___x_684_, 1, v___x_683_);
v_a_607_ = v___x_684_;
goto v___jp_606_;
}
}
}
}
else
{
goto v___jp_630_;
}
}
else
{
lean_del_object(v___x_624_);
lean_dec(v_snd_622_);
lean_del_object(v___x_619_);
lean_del_object(v___x_615_);
if (lean_obj_tag(v_fst_617_) == 1)
{
lean_object* v_val_685_; lean_object* v___x_686_; 
v_val_685_ = lean_ctor_get(v_fst_617_, 0);
lean_inc(v_val_685_);
lean_dec_ref_known(v_fst_617_, 1);
v___x_686_ = lean_array_push(v_fst_613_, v_val_685_);
v_entries_666_ = v___x_686_;
v_currentCtx_667_ = v___x_661_;
goto v___jp_665_;
}
else
{
v_entries_666_ = v_fst_613_;
v_currentCtx_667_ = v_fst_617_;
goto v___jp_665_;
}
}
v___jp_665_:
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_668_ = lean_box(v_cont_664_);
v___x_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_669_, 0, v_fst_621_);
lean_ctor_set(v___x_669_, 1, v___x_668_);
v___x_670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_670_, 0, v_currentCtx_667_);
lean_ctor_set(v___x_670_, 1, v___x_669_);
v___x_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_671_, 0, v_entries_666_);
lean_ctor_set(v___x_671_, 1, v___x_670_);
v_a_607_ = v___x_671_;
goto v___jp_606_;
}
}
else
{
lean_object* v_entries_688_; 
lean_del_object(v___x_624_);
lean_del_object(v___x_619_);
lean_del_object(v___x_615_);
if (lean_obj_tag(v_fst_617_) == 1)
{
lean_object* v_val_693_; lean_object* v___x_694_; 
v_val_693_ = lean_ctor_get(v_fst_617_, 0);
lean_inc(v_val_693_);
lean_dec_ref_known(v_fst_617_, 1);
v___x_694_ = lean_array_push(v_fst_613_, v_val_693_);
v_entries_688_ = v___x_694_;
goto v___jp_687_;
}
else
{
lean_dec(v_fst_617_);
v_entries_688_ = v_fst_613_;
goto v___jp_687_;
}
v___jp_687_:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_689_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___closed__2));
v___x_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_690_, 0, v_fst_621_);
lean_ctor_set(v___x_690_, 1, v_snd_622_);
v___x_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_691_, 0, v___x_689_);
lean_ctor_set(v___x_691_, 1, v___x_690_);
v___x_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_692_, 0, v_entries_688_);
lean_ctor_set(v___x_692_, 1, v___x_691_);
v_a_607_ = v___x_692_;
goto v___jp_606_;
}
}
v___jp_630_:
{
if (!lean_is_scalar(v_fst_617_))
{
lean_object* v_val_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_658_; 
v_val_641_ = lean_ctor_get(v_fst_617_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v_fst_617_);
if (v_isSharedCheck_658_ == 0)
{
v___x_643_ = v_fst_617_;
v_isShared_644_ = v_isSharedCheck_658_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_val_641_);
lean_dec(v_fst_617_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_658_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_645_; lean_object* v___x_647_; 
lean_inc(v___x_629_);
v___x_645_ = lean_array_push(v_val_641_, v___x_629_);
if (v_isShared_644_ == 0)
{
lean_ctor_set(v___x_643_, 0, v___x_645_);
v___x_647_ = v___x_643_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_645_);
v___x_647_ = v_reuseFailAlloc_657_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
lean_object* v___x_649_; 
if (v_isShared_625_ == 0)
{
v___x_649_ = v___x_624_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_fst_621_);
lean_ctor_set(v_reuseFailAlloc_656_, 1, v_snd_622_);
v___x_649_ = v_reuseFailAlloc_656_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
lean_object* v___x_651_; 
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 1, v___x_649_);
lean_ctor_set(v___x_619_, 0, v___x_647_);
v___x_651_ = v___x_619_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v___x_649_);
v___x_651_ = v_reuseFailAlloc_655_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
lean_object* v___x_653_; 
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 1, v___x_651_);
v___x_653_ = v___x_615_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_fst_613_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v___x_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
v_a_607_ = v___x_653_;
goto v___jp_606_;
}
}
}
}
}
}
else
{
lean_object* v___x_631_; lean_object* v___x_633_; 
lean_inc(v___x_629_);
v___x_631_ = lean_array_push(v_fst_621_, v___x_629_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 0, v___x_631_);
v___x_633_ = v___x_624_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_snd_622_);
v___x_633_ = v_reuseFailAlloc_640_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
lean_object* v___x_635_; 
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 1, v___x_633_);
v___x_635_ = v___x_619_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_fst_617_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v___x_633_);
v___x_635_ = v_reuseFailAlloc_639_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_637_; 
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 1, v___x_635_);
v___x_637_ = v___x_615_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_fst_613_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
v_a_607_ = v___x_637_;
goto v___jp_606_;
}
}
}
}
}
}
else
{
uint8_t v_skipNext_695_; lean_object* v___x_696_; lean_object* v___x_698_; 
lean_dec(v_snd_622_);
v_skipNext_695_ = lean_nat_dec_eq(v___x_600_, v___x_626_);
v___x_696_ = lean_box(v_skipNext_695_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 1, v___x_696_);
v___x_698_ = v___x_624_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_fst_621_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v___x_696_);
v___x_698_ = v_reuseFailAlloc_705_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_700_; 
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 1, v___x_698_);
v___x_700_ = v___x_619_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_fst_617_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_698_);
v___x_700_ = v_reuseFailAlloc_704_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
lean_object* v___x_702_; 
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 1, v___x_700_);
v___x_702_ = v___x_615_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_fst_613_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v___x_700_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
v_a_607_ = v___x_702_;
goto v___jp_606_;
}
}
}
}
}
}
}
}
v___jp_606_:
{
lean_object* v___x_608_; 
v___x_608_ = lean_nat_add(v_i_603_, v_step_605_);
lean_dec(v_i_603_);
v_b_602_ = v_a_607_;
v_i_603_ = v___x_608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg___boxed(lean_object* v___x_711_, lean_object* v___x_712_, lean_object* v_range_713_, lean_object* v_b_714_, lean_object* v_i_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg(v___x_711_, v___x_712_, v_range_713_, v_b_714_, v_i_715_);
lean_dec_ref(v_range_713_);
lean_dec(v___x_712_);
lean_dec_ref(v___x_711_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg(lean_object* v___x_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_snd_719_; lean_object* v_fst_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_777_; 
v_snd_719_ = lean_ctor_get(v_a_718_, 1);
v_fst_720_ = lean_ctor_get(v_a_718_, 0);
v_isSharedCheck_777_ = !lean_is_exclusive(v_a_718_);
if (v_isSharedCheck_777_ == 0)
{
v___x_722_ = v_a_718_;
v_isShared_723_ = v_isSharedCheck_777_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_snd_719_);
lean_inc(v_fst_720_);
lean_dec(v_a_718_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_777_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v_fst_724_; lean_object* v_snd_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_776_; 
v_fst_724_ = lean_ctor_get(v_snd_719_, 0);
v_snd_725_ = lean_ctor_get(v_snd_719_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v_snd_719_);
if (v_isSharedCheck_776_ == 0)
{
v___x_727_ = v_snd_719_;
v_isShared_728_ = v_isSharedCheck_776_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_snd_725_);
lean_inc(v_fst_724_);
lean_dec(v_snd_719_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_776_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
uint8_t v___x_736_; 
v___x_736_ = lean_unbox(v_snd_725_);
if (v___x_736_ == 0)
{
goto v___jp_729_;
}
else
{
lean_object* v___x_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_737_ = lean_unsigned_to_nat(0u);
v___x_738_ = lean_array_get_size(v_fst_720_);
v___x_739_ = lean_nat_dec_eq(v___x_738_, v___x_737_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
lean_del_object(v___x_727_);
lean_del_object(v___x_722_);
v___x_740_ = l_Lean_instInhabitedNamePart_default;
v___x_741_ = lean_unsigned_to_nat(1u);
v___x_742_ = lean_nat_sub(v___x_738_, v___x_741_);
v___x_743_ = lean_array_get_borrowed(v___x_740_, v_fst_720_, v___x_742_);
lean_dec(v___x_742_);
lean_inc(v___x_743_);
v___x_744_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix(v___x_743_);
if (!lean_is_scalar(v___x_744_))
{
lean_object* v_val_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v_val_770_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_val_770_);
lean_dec_ref_known(v___x_744_, 1);
v___x_771_ = lean_array_push(v_fst_724_, v_val_770_);
v___x_772_ = lean_array_pop(v_fst_720_);
v___x_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_773_, 0, v___x_771_);
lean_ctor_set(v___x_773_, 1, v_snd_725_);
v___x_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_772_);
lean_ctor_set(v___x_774_, 1, v___x_773_);
v_a_718_ = v___x_774_;
goto _start;
}
else
{
uint8_t v_skipNext_745_; 
v_skipNext_745_ = lean_nat_dec_eq(v___x_717_, v___x_737_);
if (lean_obj_tag(v___x_743_) == 1)
{
lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_746_ = lean_unsigned_to_nat(2u);
v___x_747_ = lean_nat_dec_le(v___x_746_, v___x_738_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
lean_dec(v_snd_725_);
v___x_748_ = lean_box(v___x_747_);
v___x_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_749_, 0, v_fst_724_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
v___x_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_750_, 0, v_fst_720_);
lean_ctor_set(v___x_750_, 1, v___x_749_);
v_a_718_ = v___x_750_;
goto _start;
}
else
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_752_ = lean_nat_sub(v___x_738_, v___x_746_);
v___x_753_ = lean_array_get_borrowed(v___x_740_, v_fst_720_, v___x_752_);
lean_dec(v___x_752_);
lean_inc(v___x_753_);
v___x_754_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_matchSuffix(v___x_753_);
if (!lean_is_scalar(v___x_754_))
{
lean_object* v_val_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v_val_759_ = lean_ctor_get(v___x_754_, 0);
lean_inc(v_val_759_);
lean_dec_ref_known(v___x_754_, 1);
v___x_760_ = lean_array_push(v_fst_724_, v_val_759_);
v___x_761_ = lean_array_pop(v_fst_720_);
v___x_762_ = lean_array_pop(v___x_761_);
v___x_763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_763_, 0, v___x_760_);
lean_ctor_set(v___x_763_, 1, v_snd_725_);
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_762_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
v_a_718_ = v___x_764_;
goto _start;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
lean_dec(v_snd_725_);
v___x_755_ = lean_box(v_skipNext_745_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v_fst_724_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_757_, 0, v_fst_720_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v_a_718_ = v___x_757_;
goto _start;
}
}
}
else
{
lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
lean_dec(v_snd_725_);
v___x_766_ = lean_box(v_skipNext_745_);
v___x_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_767_, 0, v_fst_724_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
v___x_768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_768_, 0, v_fst_720_);
lean_ctor_set(v___x_768_, 1, v___x_767_);
v_a_718_ = v___x_768_;
goto _start;
}
}
}
else
{
goto v___jp_729_;
}
}
v___jp_729_:
{
lean_object* v___x_731_; 
if (v_isShared_728_ == 0)
{
v___x_731_ = v___x_727_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_fst_724_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_snd_725_);
v___x_731_ = v_reuseFailAlloc_735_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v___x_733_; 
if (v_isShared_723_ == 0)
{
lean_ctor_set(v___x_722_, 1, v___x_731_);
v___x_733_ = v___x_722_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v_fst_720_);
lean_ctor_set(v_reuseFailAlloc_734_, 1, v___x_731_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
return v___x_733_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg___boxed(lean_object* v___x_778_, lean_object* v_a_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg(v___x_778_, v_a_779_);
lean_dec(v___x_778_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1(lean_object* v_as_786_, size_t v_sz_787_, size_t v_i_788_, lean_object* v_b_789_){
_start:
{
lean_object* v_a_791_; uint8_t v___x_795_; 
v___x_795_ = lean_usize_dec_lt(v_i_788_, v_sz_787_);
if (v___x_795_ == 0)
{
return v_b_789_;
}
else
{
lean_object* v_a_796_; lean_object* v_name_797_; lean_object* v_flags_798_; lean_object* v___y_800_; lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
v_a_796_ = lean_array_uget_borrowed(v_as_786_, v_i_788_);
v_name_797_ = lean_ctor_get(v_a_796_, 0);
v_flags_798_ = lean_ctor_get(v_a_796_, 1);
v___x_818_ = lean_string_utf8_byte_size(v_name_797_);
v___x_819_ = lean_unsigned_to_nat(0u);
v___x_820_ = lean_nat_dec_eq(v___x_818_, v___x_819_);
if (v___x_820_ == 0)
{
lean_inc_ref(v_name_797_);
v___y_800_ = v_name_797_;
goto v___jp_799_;
}
else
{
lean_object* v___x_821_; 
v___x_821_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__4));
v___y_800_ = v___x_821_;
goto v___jp_799_;
}
v___jp_799_:
{
lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
v___x_801_ = lean_array_get_size(v_flags_798_);
v___x_802_ = lean_unsigned_to_nat(0u);
v___x_803_ = lean_nat_dec_eq(v___x_801_, v___x_802_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_804_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__0));
v___x_805_ = lean_string_append(v_b_789_, v___x_804_);
v___x_806_ = lean_string_append(v___x_805_, v___y_800_);
lean_dec_ref(v___y_800_);
v___x_807_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__1));
v___x_808_ = lean_string_append(v___x_806_, v___x_807_);
v___x_809_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__2));
lean_inc_ref(v_flags_798_);
v___x_810_ = lean_array_to_list(v_flags_798_);
v___x_811_ = l_String_intercalate(v___x_809_, v___x_810_);
v___x_812_ = lean_string_append(v___x_808_, v___x_811_);
lean_dec_ref(v___x_811_);
v___x_813_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__3));
v___x_814_ = lean_string_append(v___x_812_, v___x_813_);
v_a_791_ = v___x_814_;
goto v___jp_790_;
}
else
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_815_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__0));
v___x_816_ = lean_string_append(v_b_789_, v___x_815_);
v___x_817_ = lean_string_append(v___x_816_, v___y_800_);
lean_dec_ref(v___y_800_);
v_a_791_ = v___x_817_;
goto v___jp_790_;
}
}
}
v___jp_790_:
{
size_t v___x_792_; size_t v___x_793_; 
v___x_792_ = ((size_t)1ULL);
v___x_793_ = lean_usize_add(v_i_788_, v___x_792_);
v_i_788_ = v___x_793_;
v_b_789_ = v_a_791_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___boxed(lean_object* v_as_822_, lean_object* v_sz_823_, lean_object* v_i_824_, lean_object* v_b_825_){
_start:
{
size_t v_sz_boxed_826_; size_t v_i_boxed_827_; lean_object* v_res_828_; 
v_sz_boxed_826_ = lean_unbox_usize(v_sz_823_);
lean_dec(v_sz_823_);
v_i_boxed_827_ = lean_unbox_usize(v_i_824_);
lean_dec(v_i_824_);
v_res_828_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1(v_as_822_, v_sz_boxed_826_, v_i_boxed_827_, v_b_825_);
lean_dec_ref(v_as_822_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts(lean_object* v_components_837_){
_start:
{
lean_object* v___y_839_; lean_object* v_result_840_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_861_; lean_object* v_parts_862_; lean_object* v_specEntries_863_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v_entries_873_; uint8_t v_skipNext_878_; 
v___x_844_ = lean_array_get_size(v_components_837_);
v___x_845_ = lean_unsigned_to_nat(0u);
v_skipNext_878_ = lean_nat_dec_eq(v___x_844_, v___x_845_);
if (v_skipNext_878_ == 0)
{
lean_object* v___x_879_; lean_object* v_fst_880_; lean_object* v_snd_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_936_; 
v___x_879_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripPrivate(v_components_837_, v___x_845_, v___x_844_);
v_fst_880_ = lean_ctor_get(v___x_879_, 0);
v_snd_881_ = lean_ctor_get(v___x_879_, 1);
v_isSharedCheck_936_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_936_ == 0)
{
v___x_883_ = v___x_879_;
v_isShared_884_ = v_isSharedCheck_936_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_snd_881_);
lean_inc(v_fst_880_);
lean_dec(v___x_879_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_936_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v_parts_885_; lean_object* v_flags_886_; lean_object* v___x_887_; lean_object* v___x_889_; 
v_parts_885_ = l_Array_extract___redArg(v_components_837_, v_fst_880_, v___x_844_);
v_flags_886_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__1));
v___x_887_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__2));
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 1, v___x_887_);
lean_ctor_set(v___x_883_, 0, v_parts_885_);
v___x_889_ = v___x_883_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_parts_885_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v___x_887_);
v___x_889_ = v_reuseFailAlloc_935_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_890_; lean_object* v_fst_891_; lean_object* v_snd_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_934_; 
v___x_890_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg(v___x_844_, v___x_889_);
v_fst_891_ = lean_ctor_get(v___x_890_, 0);
v_snd_892_ = lean_ctor_get(v___x_890_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v___x_890_);
if (v_isSharedCheck_934_ == 0)
{
v___x_894_ = v___x_890_;
v_isShared_895_ = v_isSharedCheck_934_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_snd_892_);
lean_inc(v_fst_891_);
lean_dec(v___x_890_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_934_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v_flags_897_; uint8_t v___x_929_; 
v___x_929_ = lean_unbox(v_snd_881_);
lean_dec(v_snd_881_);
if (v___x_929_ == 0)
{
lean_object* v_fst_930_; 
v_fst_930_ = lean_ctor_get(v_snd_892_, 0);
lean_inc(v_fst_930_);
lean_dec(v_snd_892_);
v_flags_897_ = v_fst_930_;
goto v___jp_896_;
}
else
{
lean_object* v_fst_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v_fst_931_ = lean_ctor_get(v_snd_892_, 0);
lean_inc(v_fst_931_);
lean_dec(v_snd_892_);
v___x_932_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__3));
v___x_933_ = lean_array_push(v_fst_931_, v___x_932_);
v_flags_897_ = v___x_933_;
goto v___jp_896_;
}
v___jp_896_:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_898_ = lean_array_get_size(v_fst_891_);
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_900_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_900_, 0, v___x_845_);
lean_ctor_set(v___x_900_, 1, v___x_898_);
lean_ctor_set(v___x_900_, 2, v___x_899_);
v___x_901_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg(v___x_900_, v_fst_891_, v___x_845_);
lean_dec(v_fst_891_);
lean_dec_ref_known(v___x_900_, 3);
v___x_902_ = lean_box(0);
v___x_903_ = lean_array_get_size(v___x_901_);
v___x_904_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_904_, 0, v___x_845_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
lean_ctor_set(v___x_904_, 2, v___x_899_);
v___x_905_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg(v___x_901_, v___x_904_, v___x_902_, v___x_845_);
lean_dec_ref_known(v___x_904_, 3);
if (lean_obj_tag(v___x_905_) == 1)
{
lean_object* v_val_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_913_; 
v_val_906_ = lean_ctor_get(v___x_905_, 0);
lean_inc_n(v_val_906_, 2);
lean_dec_ref_known(v___x_905_, 1);
v___x_907_ = l_Array_extract___redArg(v___x_901_, v___x_845_, v_val_906_);
v___x_908_ = l_Array_extract___redArg(v___x_901_, v_val_906_, v___x_903_);
lean_dec_ref(v___x_901_);
v___x_909_ = lean_array_get_size(v___x_908_);
v___x_910_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_910_, 0, v___x_845_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
lean_ctor_set(v___x_910_, 2, v___x_899_);
v___x_911_ = lean_box(v_skipNext_878_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 1, v___x_911_);
lean_ctor_set(v___x_894_, 0, v_flags_886_);
v___x_913_ = v___x_894_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_flags_886_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v___x_911_);
v___x_913_ = v_reuseFailAlloc_928_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v_snd_917_; lean_object* v_snd_918_; lean_object* v_fst_919_; 
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_902_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v_flags_886_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg(v___x_908_, v___x_844_, v___x_910_, v___x_915_, v___x_845_);
lean_dec_ref_known(v___x_910_, 3);
lean_dec_ref(v___x_908_);
v_snd_917_ = lean_ctor_get(v___x_916_, 1);
v_snd_918_ = lean_ctor_get(v_snd_917_, 1);
lean_inc(v_snd_918_);
v_fst_919_ = lean_ctor_get(v_snd_917_, 0);
if (lean_obj_tag(v_fst_919_) == 1)
{
lean_object* v_fst_920_; lean_object* v_fst_921_; lean_object* v_val_922_; lean_object* v___x_923_; uint8_t v___x_924_; 
lean_inc_ref(v_fst_919_);
v_fst_920_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_fst_920_);
lean_dec_ref(v___x_916_);
v_fst_921_ = lean_ctor_get(v_snd_918_, 0);
lean_inc(v_fst_921_);
lean_dec(v_snd_918_);
v_val_922_ = lean_ctor_get(v_fst_919_, 0);
lean_inc(v_val_922_);
lean_dec_ref_known(v_fst_919_, 1);
v___x_923_ = lean_array_get_size(v_val_922_);
v___x_924_ = lean_nat_dec_eq(v___x_923_, v___x_845_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; 
v___x_925_ = lean_array_push(v_fst_920_, v_val_922_);
v___y_869_ = v_fst_921_;
v___y_870_ = v_flags_897_;
v___y_871_ = v___x_907_;
v___y_872_ = v_flags_886_;
v_entries_873_ = v___x_925_;
goto v___jp_868_;
}
else
{
lean_dec(v_val_922_);
v___y_869_ = v_fst_921_;
v___y_870_ = v_flags_897_;
v___y_871_ = v___x_907_;
v___y_872_ = v_flags_886_;
v_entries_873_ = v_fst_920_;
goto v___jp_868_;
}
}
else
{
lean_object* v_fst_926_; lean_object* v_fst_927_; 
v_fst_926_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_fst_926_);
lean_dec_ref(v___x_916_);
v_fst_927_ = lean_ctor_get(v_snd_918_, 0);
lean_inc(v_fst_927_);
lean_dec(v_snd_918_);
v___y_869_ = v_fst_927_;
v___y_870_ = v_flags_897_;
v___y_871_ = v___x_907_;
v___y_872_ = v_flags_886_;
v_entries_873_ = v_fst_926_;
goto v___jp_868_;
}
}
}
else
{
lean_dec(v___x_905_);
lean_del_object(v___x_894_);
v___y_861_ = v_flags_897_;
v_parts_862_ = v___x_901_;
v_specEntries_863_ = v_flags_886_;
goto v___jp_860_;
}
}
}
}
}
}
else
{
lean_object* v___x_937_; 
v___x_937_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0));
return v___x_937_;
}
v___jp_838_:
{
size_t v_sz_841_; size_t v___x_842_; lean_object* v___x_843_; 
v_sz_841_ = lean_array_size(v___y_839_);
v___x_842_ = ((size_t)0ULL);
v___x_843_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1(v___y_839_, v_sz_841_, v___x_842_, v_result_840_);
lean_dec_ref(v___y_839_);
return v___x_843_;
}
v___jp_846_:
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = lean_array_get_size(v___y_847_);
v___x_851_ = lean_nat_dec_eq(v___x_850_, v___x_845_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_852_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___closed__0));
v___x_853_ = lean_string_append(v___y_849_, v___x_852_);
v___x_854_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__2));
v___x_855_ = lean_array_to_list(v___y_847_);
v___x_856_ = l_String_intercalate(v___x_854_, v___x_855_);
v___x_857_ = lean_string_append(v___x_853_, v___x_856_);
lean_dec_ref(v___x_856_);
v___x_858_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__3));
v___x_859_ = lean_string_append(v___x_857_, v___x_858_);
v___y_839_ = v___y_848_;
v_result_840_ = v___x_859_;
goto v___jp_838_;
}
else
{
lean_dec_ref(v___y_847_);
v___y_839_ = v___y_848_;
v_result_840_ = v___y_849_;
goto v___jp_838_;
}
}
v___jp_860_:
{
lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_864_ = lean_array_get_size(v_parts_862_);
v___x_865_ = lean_nat_dec_eq(v___x_864_, v___x_845_);
if (v___x_865_ == 0)
{
lean_object* v___x_866_; 
v___x_866_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts(v_parts_862_);
lean_dec_ref(v_parts_862_);
v___y_847_ = v___y_861_;
v___y_848_ = v_specEntries_863_;
v___y_849_ = v___x_866_;
goto v___jp_846_;
}
else
{
lean_object* v___x_867_; 
lean_dec_ref(v_parts_862_);
v___x_867_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__1___closed__4));
v___y_847_ = v___y_861_;
v___y_848_ = v_specEntries_863_;
v___y_849_ = v___x_867_;
goto v___jp_846_;
}
}
v___jp_868_:
{
size_t v_sz_874_; size_t v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v_sz_874_ = lean_array_size(v_entries_873_);
v___x_875_ = ((size_t)0ULL);
v___x_876_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__5(v___x_844_, v_entries_873_, v_sz_874_, v___x_875_, v___y_872_);
lean_dec_ref(v_entries_873_);
v___x_877_ = l_Array_append___redArg(v___y_871_, v___y_869_);
lean_dec(v___y_869_);
v___y_861_ = v___y_870_;
v_parts_862_ = v___x_877_;
v_specEntries_863_ = v___x_876_;
goto v___jp_860_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts___boxed(lean_object* v_components_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts(v_components_938_);
lean_dec_ref(v_components_938_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0(lean_object* v___x_940_, lean_object* v_inst_941_, lean_object* v_a_942_){
_start:
{
lean_object* v___x_943_; 
v___x_943_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___redArg(v___x_940_, v_a_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0___boxed(lean_object* v___x_944_, lean_object* v_inst_945_, lean_object* v_a_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__0(v___x_944_, v_inst_945_, v_a_946_);
lean_dec(v___x_944_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2(lean_object* v_range_948_, lean_object* v_b_949_, lean_object* v_i_950_, lean_object* v_hs_951_, lean_object* v_hl_952_){
_start:
{
lean_object* v___x_953_; 
v___x_953_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___redArg(v_range_948_, v_b_949_, v_i_950_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2___boxed(lean_object* v_range_954_, lean_object* v_b_955_, lean_object* v_i_956_, lean_object* v_hs_957_, lean_object* v_hl_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__2(v_range_954_, v_b_955_, v_i_956_, v_hs_957_, v_hl_958_);
lean_dec_ref(v_b_955_);
lean_dec_ref(v_range_954_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3(lean_object* v___x_960_, lean_object* v_range_961_, lean_object* v_b_962_, lean_object* v_i_963_, lean_object* v_hs_964_, lean_object* v_hl_965_){
_start:
{
lean_object* v___x_966_; 
v___x_966_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___redArg(v___x_960_, v_range_961_, v_b_962_, v_i_963_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3___boxed(lean_object* v___x_967_, lean_object* v_range_968_, lean_object* v_b_969_, lean_object* v_i_970_, lean_object* v_hs_971_, lean_object* v_hl_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__3(v___x_967_, v_range_968_, v_b_969_, v_i_970_, v_hs_971_, v_hl_972_);
lean_dec(v_b_969_);
lean_dec_ref(v_range_968_);
lean_dec_ref(v___x_967_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4(lean_object* v___x_974_, lean_object* v___x_975_, lean_object* v_range_976_, lean_object* v_b_977_, lean_object* v_i_978_, lean_object* v_hs_979_, lean_object* v_hl_980_){
_start:
{
lean_object* v___x_981_; 
v___x_981_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___redArg(v___x_974_, v___x_975_, v_range_976_, v_b_977_, v_i_978_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4___boxed(lean_object* v___x_982_, lean_object* v___x_983_, lean_object* v_range_984_, lean_object* v_b_985_, lean_object* v_i_986_, lean_object* v_hs_987_, lean_object* v_hl_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts_spec__4(v___x_982_, v___x_983_, v_range_984_, v_b_985_, v_i_986_, v_hs_987_, v_hl_988_);
lean_dec_ref(v_range_984_);
lean_dec(v___x_983_);
lean_dec_ref(v___x_982_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(lean_object* v_body_990_){
_start:
{
lean_object* v_name_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v_name_991_ = l_Lean_Name_demangle(v_body_990_);
v___x_992_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_nameToNameParts(v_name_991_);
lean_dec(v_name_991_);
v___x_993_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_postprocessNameParts(v___x_992_);
lean_dec_ref(v___x_992_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody___boxed(lean_object* v_body_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(v_body_994_);
lean_dec_ref(v_body_994_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg(lean_object* v_s_999_, lean_object* v___x_1000_, lean_object* v_a_1001_, lean_object* v_b_1002_){
_start:
{
uint8_t v_decide_1003_; 
v_decide_1003_ = lean_nat_dec_eq(v_a_1001_, v___x_1000_);
if (v_decide_1003_ == 0)
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint32_t v___x_1007_; uint32_t v___x_1008_; uint8_t v___x_1009_; 
lean_dec_ref(v_b_1002_);
v___x_1004_ = lean_box(0);
v___x_1005_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___closed__0));
v___x_1006_ = lean_string_utf8_next_fast(v_s_999_, v_a_1001_);
v___x_1007_ = lean_string_utf8_get_fast(v_s_999_, v_a_1001_);
v___x_1008_ = 95;
v___x_1009_ = lean_uint32_dec_eq(v___x_1007_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_dec(v_a_1001_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
else
{
lean_object* v___x_1011_; uint8_t v_decide_1012_; 
v___x_1011_ = lean_unsigned_to_nat(0u);
v_decide_1012_ = lean_nat_dec_eq(v_a_1001_, v___x_1011_);
if (v_decide_1012_ == 0)
{
lean_object* v___x_1013_; uint8_t v_decide_1014_; 
v___x_1013_ = lean_string_utf8_byte_size(v_s_999_);
v_decide_1014_ = lean_nat_dec_eq(v___x_1006_, v___x_1013_);
if (v_decide_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1015_ = lean_string_utf8_extract_fast(v_s_999_, v___x_1011_, v_a_1001_);
lean_dec(v_a_1001_);
v___x_1016_ = l_Lean_Name_demangle_x3f(v___x_1015_);
if (lean_obj_tag(v___x_1016_) == 1)
{
lean_object* v_val_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1039_; 
v_val_1017_ = lean_ctor_get(v___x_1016_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_1016_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1019_ = v___x_1016_;
v_isShared_1020_ = v_isSharedCheck_1039_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_val_1017_);
lean_dec(v___x_1016_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1039_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
if (lean_obj_tag(v_val_1017_) == 1)
{
lean_object* v_pre_1021_; 
v_pre_1021_ = lean_ctor_get(v_val_1017_, 0);
lean_inc(v_pre_1021_);
lean_dec_ref_known(v_val_1017_, 2);
if (lean_obj_tag(v_pre_1021_) == 0)
{
lean_object* v___x_1022_; lean_object* v___y_1024_; lean_object* v___x_1032_; 
v___x_1022_ = lean_string_utf8_extract_fast(v_s_999_, v___x_1006_, v___x_1013_);
v___x_1032_ = l_Lean_Name_demangle_x3f(v___x_1022_);
if (!lean_is_scalar(v___x_1032_))
{
lean_object* v___x_1034_; 
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = l_Lean_Name_demangle(v___x_1015_);
if (lean_obj_tag(v___x_1034_) == 1)
{
lean_object* v_pre_1035_; 
v_pre_1035_ = lean_ctor_get(v___x_1034_, 0);
if (lean_obj_tag(v_pre_1035_) == 0)
{
lean_object* v_str_1036_; 
lean_dec_ref(v___x_1015_);
v_str_1036_ = lean_ctor_get(v___x_1034_, 1);
lean_inc_ref(v_str_1036_);
lean_dec_ref_known(v___x_1034_, 2);
v___y_1024_ = v_str_1036_;
goto v___jp_1023_;
}
else
{
lean_dec_ref_known(v___x_1034_, 2);
v___y_1024_ = v___x_1015_;
goto v___jp_1023_;
}
}
else
{
lean_dec(v___x_1034_);
v___y_1024_ = v___x_1015_;
goto v___jp_1023_;
}
}
else
{
lean_dec_ref(v___x_1022_);
lean_del_object(v___x_1019_);
lean_dec_ref(v___x_1015_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
v___jp_1023_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1028_; 
v___x_1025_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(v___x_1022_);
lean_dec_ref(v___x_1022_);
v___x_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
lean_ctor_set(v___x_1026_, 1, v___y_1024_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 0, v___x_1026_);
v___x_1028_ = v___x_1019_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1026_);
v___x_1028_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
lean_ctor_set(v___x_1029_, 1, v___x_1004_);
v___x_1030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
return v___x_1030_;
}
}
}
else
{
lean_dec(v_pre_1021_);
lean_del_object(v___x_1019_);
lean_dec_ref(v___x_1015_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
}
else
{
lean_del_object(v___x_1019_);
lean_dec(v_val_1017_);
lean_dec_ref(v___x_1015_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1016_);
lean_dec_ref(v___x_1015_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
}
else
{
lean_dec(v_a_1001_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
}
else
{
lean_dec(v_a_1001_);
v_a_1001_ = v___x_1006_;
v_b_1002_ = v___x_1005_;
goto _start;
}
}
}
else
{
lean_object* v___x_1043_; 
lean_dec(v_a_1001_);
v___x_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1043_, 0, v_b_1002_);
return v___x_1043_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___boxed(lean_object* v_s_1044_, lean_object* v___x_1045_, lean_object* v_a_1046_, lean_object* v_b_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg(v_s_1044_, v___x_1045_, v_a_1046_, v_b_1047_);
lean_dec(v___x_1045_);
lean_dec_ref(v_s_1044_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg(lean_object* v_s_1049_){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1050_ = lean_unsigned_to_nat(0u);
v___x_1051_ = lean_string_utf8_byte_size(v_s_1049_);
v___x_1052_ = lean_box(0);
v___x_1053_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg___closed__0));
v___x_1054_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg(v_s_1049_, v___x_1051_, v___x_1050_, v___x_1053_);
if (!lean_is_scalar(v___x_1054_))
{
lean_object* v_val_1055_; lean_object* v_fst_1056_; 
v_val_1055_ = lean_ctor_get(v___x_1054_, 0);
lean_inc(v_val_1055_);
lean_dec_ref_known(v___x_1054_, 1);
v_fst_1056_ = lean_ctor_get(v_val_1055_, 0);
lean_inc(v_fst_1056_);
lean_dec(v_val_1055_);
if (!lean_is_scalar(v_fst_1056_))
{
return v_fst_1056_;
}
else
{
return v___x_1052_;
}
}
else
{
return v___x_1052_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg___boxed(lean_object* v_s_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg(v_s_1057_);
lean_dec_ref(v_s_1057_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0(lean_object* v_s_1059_, lean_object* v___x_1060_, lean_object* v___x_1061_, lean_object* v_inst_1062_, lean_object* v_R_1063_, lean_object* v_a_1064_, lean_object* v_b_1065_, lean_object* v_c_1066_){
_start:
{
lean_object* v___x_1067_; 
v___x_1067_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___redArg(v_s_1059_, v___x_1060_, v_a_1064_, v_b_1065_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0___boxed(lean_object* v_s_1068_, lean_object* v___x_1069_, lean_object* v___x_1070_, lean_object* v_inst_1071_, lean_object* v_R_1072_, lean_object* v_a_1073_, lean_object* v_b_1074_, lean_object* v_c_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg_spec__0(v_s_1068_, v___x_1069_, v___x_1070_, v_inst_1071_, v_R_1072_, v_a_1073_, v_b_1074_, v_c_1075_);
lean_dec_ref(v___x_1070_);
lean_dec(v___x_1069_);
lean_dec_ref(v_s_1068_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg(lean_object* v_s_1077_, lean_object* v___x_1078_, lean_object* v___x_1079_, lean_object* v_a_1080_, lean_object* v_b_1081_){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_box(0);
switch(lean_obj_tag(v_a_1080_))
{
case 0:
{
lean_object* v_pos_1083_; lean_object* v___x_1084_; 
v_pos_1083_ = lean_ctor_get(v_a_1080_, 0);
lean_inc(v_pos_1083_);
lean_dec_ref_known(v_a_1080_, 1);
v___x_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1084_, 0, v_pos_1083_);
return v___x_1084_;
}
case 1:
{
lean_object* v_pos_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1094_; 
v_pos_1085_ = lean_ctor_get(v_a_1080_, 0);
v_isSharedCheck_1094_ = !lean_is_exclusive(v_a_1080_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1087_ = v_a_1080_;
v_isShared_1088_ = v_isSharedCheck_1094_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_pos_1085_);
lean_dec(v_a_1080_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1094_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1089_ = lean_string_utf8_next_fast(v_s_1077_, v_pos_1085_);
lean_dec(v_pos_1085_);
if (v_isShared_1088_ == 0)
{
lean_ctor_set_tag(v___x_1087_, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1089_);
v___x_1091_ = v___x_1087_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
v_a_1080_ = v___x_1091_;
v_b_1081_ = v___x_1082_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_1095_; lean_object* v_table_1096_; lean_object* v_stackPos_1097_; lean_object* v_needlePos_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1149_; 
v_needle_1095_ = lean_ctor_get(v_a_1080_, 0);
v_table_1096_ = lean_ctor_get(v_a_1080_, 1);
v_stackPos_1097_ = lean_ctor_get(v_a_1080_, 2);
v_needlePos_1098_ = lean_ctor_get(v_a_1080_, 3);
v_isSharedCheck_1149_ = !lean_is_exclusive(v_a_1080_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1100_ = v_a_1080_;
v_isShared_1101_ = v_isSharedCheck_1149_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_needlePos_1098_);
lean_inc(v_stackPos_1097_);
lean_inc(v_table_1096_);
lean_inc(v_needle_1095_);
lean_dec(v_a_1080_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1149_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v_str_1102_; lean_object* v_startInclusive_1103_; lean_object* v_endExclusive_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v___x_1108_; 
v_str_1102_ = lean_ctor_get(v_needle_1095_, 0);
v_startInclusive_1103_ = lean_ctor_get(v_needle_1095_, 1);
v_endExclusive_1104_ = lean_ctor_get(v_needle_1095_, 2);
v___x_1105_ = lean_nat_sub(v_stackPos_1097_, v_needlePos_1098_);
v___x_1106_ = lean_nat_sub(v_endExclusive_1104_, v_startInclusive_1103_);
v___x_1107_ = lean_nat_add(v___x_1105_, v___x_1106_);
v___x_1108_ = lean_nat_dec_le(v___x_1107_, v___x_1079_);
lean_dec(v___x_1107_);
if (v___x_1108_ == 0)
{
uint8_t v___x_1109_; 
lean_dec(v___x_1106_);
lean_del_object(v___x_1100_);
lean_dec(v_needlePos_1098_);
lean_dec(v_stackPos_1097_);
lean_dec_ref(v_table_1096_);
lean_dec_ref(v_needle_1095_);
v___x_1109_ = lean_nat_dec_lt(v___x_1105_, v___x_1079_);
lean_dec(v___x_1105_);
if (v___x_1109_ == 0)
{
lean_inc(v_b_1081_);
return v_b_1081_;
}
else
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_box(3);
v_a_1080_ = v___x_1110_;
v_b_1081_ = v___x_1082_;
goto _start;
}
}
else
{
uint8_t v_stackByte_1112_; lean_object* v___x_1113_; uint8_t v_patByte_1114_; uint8_t v___x_1115_; 
lean_dec(v___x_1105_);
lean_inc(v_stackPos_1097_);
v_stackByte_1112_ = lean_string_get_byte_fast(v_s_1077_, v_stackPos_1097_);
v___x_1113_ = lean_nat_add(v_startInclusive_1103_, v_needlePos_1098_);
v_patByte_1114_ = lean_string_get_byte_fast(v_str_1102_, v___x_1113_);
v___x_1115_ = lean_uint8_dec_eq(v_stackByte_1112_, v_patByte_1114_);
if (v___x_1115_ == 0)
{
lean_object* v___x_1116_; uint8_t v_decide_1117_; 
lean_dec(v___x_1106_);
v___x_1116_ = lean_unsigned_to_nat(0u);
v_decide_1117_ = lean_nat_dec_eq(v_needlePos_1098_, v___x_1116_);
if (v_decide_1117_ == 0)
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v_newNeedlePos_1120_; uint8_t v___x_1121_; 
v___x_1118_ = lean_unsigned_to_nat(1u);
v___x_1119_ = lean_nat_sub(v_needlePos_1098_, v___x_1118_);
lean_dec(v_needlePos_1098_);
v_newNeedlePos_1120_ = lean_array_fget_borrowed(v_table_1096_, v___x_1119_);
lean_dec(v___x_1119_);
v___x_1121_ = lean_nat_dec_eq(v_newNeedlePos_1120_, v___x_1116_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1123_; 
lean_inc(v_newNeedlePos_1120_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 3, v_newNeedlePos_1120_);
v___x_1123_ = v___x_1100_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_needle_1095_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_table_1096_);
lean_ctor_set(v_reuseFailAlloc_1125_, 2, v_stackPos_1097_);
lean_ctor_set(v_reuseFailAlloc_1125_, 3, v_newNeedlePos_1120_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
v_a_1080_ = v___x_1123_;
v_b_1081_ = v___x_1082_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_1126_; lean_object* v___x_1128_; 
v_nextStackPos_1126_ = l_String_Slice_posGE___redArg(v___x_1078_, v_stackPos_1097_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 3, v___x_1116_);
lean_ctor_set(v___x_1100_, 2, v_nextStackPos_1126_);
v___x_1128_ = v___x_1100_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v_needle_1095_);
lean_ctor_set(v_reuseFailAlloc_1130_, 1, v_table_1096_);
lean_ctor_set(v_reuseFailAlloc_1130_, 2, v_nextStackPos_1126_);
lean_ctor_set(v_reuseFailAlloc_1130_, 3, v___x_1116_);
v___x_1128_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
v_a_1080_ = v___x_1128_;
v_b_1081_ = v___x_1082_;
goto _start;
}
}
}
else
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v_nextStackPos_1133_; lean_object* v___x_1135_; 
lean_dec(v_needlePos_1098_);
v___x_1131_ = lean_unsigned_to_nat(1u);
v___x_1132_ = lean_nat_add(v_stackPos_1097_, v___x_1131_);
lean_dec(v_stackPos_1097_);
v_nextStackPos_1133_ = l_String_Slice_posGE___redArg(v___x_1078_, v___x_1132_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 3, v___x_1116_);
lean_ctor_set(v___x_1100_, 2, v_nextStackPos_1133_);
v___x_1135_ = v___x_1100_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_needle_1095_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v_table_1096_);
lean_ctor_set(v_reuseFailAlloc_1137_, 2, v_nextStackPos_1133_);
lean_ctor_set(v_reuseFailAlloc_1137_, 3, v___x_1116_);
v___x_1135_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
v_a_1080_ = v___x_1135_;
v_b_1081_ = v___x_1082_;
goto _start;
}
}
}
else
{
lean_object* v___x_1138_; lean_object* v_nextStackPos_1139_; lean_object* v_nextNeedlePos_1140_; uint8_t v_decide_1141_; 
v___x_1138_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1139_ = lean_nat_add(v_stackPos_1097_, v___x_1138_);
lean_dec(v_stackPos_1097_);
v_nextNeedlePos_1140_ = lean_nat_add(v_needlePos_1098_, v___x_1138_);
lean_dec(v_needlePos_1098_);
v_decide_1141_ = lean_nat_dec_eq(v_nextNeedlePos_1140_, v___x_1106_);
lean_dec(v___x_1106_);
if (v_decide_1141_ == 0)
{
lean_object* v___x_1143_; 
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 3, v_nextNeedlePos_1140_);
lean_ctor_set(v___x_1100_, 2, v_nextStackPos_1139_);
v___x_1143_ = v___x_1100_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_needle_1095_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_table_1096_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_nextStackPos_1139_);
lean_ctor_set(v_reuseFailAlloc_1145_, 3, v_nextNeedlePos_1140_);
v___x_1143_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
v_a_1080_ = v___x_1143_;
goto _start;
}
}
else
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
lean_del_object(v___x_1100_);
lean_dec_ref(v_table_1096_);
lean_dec_ref(v_needle_1095_);
v___x_1146_ = lean_nat_sub(v_nextStackPos_1139_, v_nextNeedlePos_1140_);
lean_dec(v_nextNeedlePos_1140_);
lean_dec(v_nextStackPos_1139_);
v___x_1147_ = l_String_Slice_pos_x21(v___x_1078_, v___x_1146_);
lean_dec(v___x_1146_);
v___x_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
return v___x_1148_;
}
}
}
}
}
case 3:
{
lean_inc(v_b_1081_);
return v_b_1081_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg___boxed(lean_object* v_s_1150_, lean_object* v___x_1151_, lean_object* v___x_1152_, lean_object* v_a_1153_, lean_object* v_b_1154_){
_start:
{
lean_object* v_res_1155_; 
v_res_1155_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg(v_s_1150_, v___x_1151_, v___x_1152_, v_a_1153_, v_b_1154_);
lean_dec(v_b_1154_);
lean_dec(v___x_1152_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_s_1150_);
return v_res_1155_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__2(void){
_start:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1161_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__1));
v___x_1162_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1161_);
return v___x_1162_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__3(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v___x_1163_ = lean_unsigned_to_nat(0u);
v___x_1164_ = lean_obj_once(&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__2, &l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__2_once, _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__2);
v___x_1165_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__1));
v___x_1166_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set(v___x_1166_, 1, v___x_1164_);
lean_ctor_set(v___x_1166_, 2, v___x_1163_);
lean_ctor_set(v___x_1166_, 3, v___x_1163_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix(lean_object* v_s_1167_){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1168_ = lean_unsigned_to_nat(0u);
v___x_1169_ = lean_string_utf8_byte_size(v_s_1167_);
lean_inc_ref(v_s_1167_);
v___x_1170_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1170_, 0, v_s_1167_);
lean_ctor_set(v___x_1170_, 1, v___x_1168_);
lean_ctor_set(v___x_1170_, 2, v___x_1169_);
v___x_1171_ = lean_obj_once(&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__3, &l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__3_once, _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix___closed__3);
v___x_1172_ = lean_box(0);
v___x_1173_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg(v_s_1167_, v___x_1170_, v___x_1169_, v___x_1171_, v___x_1172_);
lean_dec_ref_known(v___x_1170_, 3);
if (!lean_is_scalar(v___x_1173_))
{
lean_object* v_val_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v_val_1176_ = lean_ctor_get(v___x_1173_, 0);
lean_inc(v_val_1176_);
lean_dec_ref_known(v___x_1173_, 1);
v___x_1177_ = lean_string_utf8_extract_fast(v_s_1167_, v___x_1168_, v_val_1176_);
v___x_1178_ = lean_string_utf8_extract_fast(v_s_1167_, v_val_1176_, v___x_1169_);
lean_dec(v_val_1176_);
lean_dec_ref(v_s_1167_);
v___x_1179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1177_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
return v___x_1179_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0));
v___x_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1175_, 0, v_s_1167_);
lean_ctor_set(v___x_1175_, 1, v___x_1174_);
return v___x_1175_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0(lean_object* v_s_1180_, lean_object* v___x_1181_, lean_object* v___x_1182_, lean_object* v_inst_1183_, lean_object* v_R_1184_, lean_object* v_a_1185_, lean_object* v_b_1186_, lean_object* v_c_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg(v_s_1180_, v___x_1181_, v___x_1182_, v_a_1185_, v_b_1186_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___boxed(lean_object* v_s_1189_, lean_object* v___x_1190_, lean_object* v___x_1191_, lean_object* v_inst_1192_, lean_object* v_R_1193_, lean_object* v_a_1194_, lean_object* v_b_1195_, lean_object* v_c_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0(v_s_1189_, v___x_1190_, v___x_1191_, v_inst_1192_, v_R_1193_, v_a_1194_, v_b_1195_, v_c_1196_);
lean_dec(v_b_1195_);
lean_dec(v___x_1191_);
lean_dec_ref(v___x_1190_);
lean_dec_ref(v_s_1189_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore(lean_object* v_s_1209_){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1325_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__10));
lean_inc_ref(v_s_1209_);
v___x_1326_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1325_);
if (lean_obj_tag(v___x_1326_) == 1)
{
lean_object* v_val_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1340_; 
v_val_1327_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1329_ = v___x_1326_;
v_isShared_1330_ = v_isSharedCheck_1340_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_val_1327_);
lean_dec(v___x_1326_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1340_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; uint8_t v___x_1333_; 
v___x_1331_ = lean_string_utf8_byte_size(v_val_1327_);
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = lean_nat_dec_eq(v___x_1331_, v___x_1332_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1338_; 
lean_dec_ref(v_s_1209_);
v___x_1334_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__9));
v___x_1335_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(v_val_1327_);
lean_dec(v_val_1327_);
v___x_1336_ = lean_string_append(v___x_1334_, v___x_1335_);
lean_dec_ref(v___x_1335_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 0, v___x_1336_);
v___x_1338_ = v___x_1329_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
else
{
lean_del_object(v___x_1329_);
lean_dec(v_val_1327_);
goto v___jp_1303_;
}
}
}
else
{
lean_dec(v___x_1326_);
goto v___jp_1303_;
}
v___jp_1210_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__0));
v___x_1212_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1211_);
if (lean_obj_tag(v___x_1212_) == 1)
{
lean_object* v_val_1213_; lean_object* v___x_1214_; 
v_val_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_val_1213_);
lean_dec_ref_known(v___x_1212_, 1);
v___x_1214_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg(v_val_1213_);
lean_dec(v_val_1213_);
if (lean_obj_tag(v___x_1214_) == 1)
{
lean_object* v_val_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1229_; 
v_val_1215_ = lean_ctor_get(v___x_1214_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1217_ = v___x_1214_;
v_isShared_1218_ = v_isSharedCheck_1229_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_val_1215_);
lean_dec(v___x_1214_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1229_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v_fst_1219_; lean_object* v_snd_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1227_; 
v_fst_1219_ = lean_ctor_get(v_val_1215_, 0);
lean_inc(v_fst_1219_);
v_snd_1220_ = lean_ctor_get(v_val_1215_, 1);
lean_inc(v_snd_1220_);
lean_dec(v_val_1215_);
v___x_1221_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__1));
v___x_1222_ = lean_string_append(v_fst_1219_, v___x_1221_);
v___x_1223_ = lean_string_append(v___x_1222_, v_snd_1220_);
lean_dec(v_snd_1220_);
v___x_1224_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__2));
v___x_1225_ = lean_string_append(v___x_1223_, v___x_1224_);
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 0, v___x_1225_);
v___x_1227_ = v___x_1217_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v___x_1225_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
else
{
lean_object* v___x_1230_; 
lean_dec(v___x_1214_);
v___x_1230_ = lean_box(0);
return v___x_1230_;
}
}
else
{
lean_object* v___x_1231_; 
lean_dec(v___x_1212_);
v___x_1231_ = lean_box(0);
return v___x_1231_;
}
}
v___jp_1232_:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1233_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__3));
lean_inc_ref(v_s_1209_);
v___x_1234_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1233_);
if (lean_obj_tag(v___x_1234_) == 1)
{
lean_object* v_val_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1246_; 
v_val_1235_ = lean_ctor_get(v___x_1234_, 0);
v_isSharedCheck_1246_ = !lean_is_exclusive(v___x_1234_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1237_ = v___x_1234_;
v_isShared_1238_ = v_isSharedCheck_1246_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_val_1235_);
lean_dec(v___x_1234_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1246_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; uint8_t v___x_1241_; 
v___x_1239_ = lean_string_utf8_byte_size(v_val_1235_);
v___x_1240_ = lean_unsigned_to_nat(0u);
v___x_1241_ = lean_nat_dec_eq(v___x_1239_, v___x_1240_);
if (v___x_1241_ == 0)
{
lean_object* v___x_1242_; lean_object* v___x_1244_; 
lean_dec_ref(v_s_1209_);
v___x_1242_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(v_val_1235_);
lean_dec(v_val_1235_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 0, v___x_1242_);
v___x_1244_ = v___x_1237_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1242_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
else
{
lean_del_object(v___x_1237_);
lean_dec(v_val_1235_);
goto v___jp_1210_;
}
}
}
else
{
lean_dec(v___x_1234_);
goto v___jp_1210_;
}
}
v___jp_1247_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__4));
lean_inc_ref(v_s_1209_);
v___x_1249_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1248_);
if (lean_obj_tag(v___x_1249_) == 1)
{
lean_object* v_val_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1263_; 
v_val_1250_ = lean_ctor_get(v___x_1249_, 0);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1249_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1252_ = v___x_1249_;
v_isShared_1253_ = v_isSharedCheck_1263_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_val_1250_);
lean_dec(v___x_1249_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1263_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; 
v___x_1254_ = lean_string_utf8_byte_size(v_val_1250_);
v___x_1255_ = lean_unsigned_to_nat(0u);
v___x_1256_ = lean_nat_dec_eq(v___x_1254_, v___x_1255_);
if (v___x_1256_ == 0)
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1261_; 
lean_dec_ref(v_s_1209_);
v___x_1257_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__5));
v___x_1258_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(v_val_1250_);
lean_dec(v_val_1250_);
v___x_1259_ = lean_string_append(v___x_1257_, v___x_1258_);
lean_dec_ref(v___x_1258_);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v___x_1259_);
v___x_1261_ = v___x_1252_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v___x_1259_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
else
{
lean_del_object(v___x_1252_);
lean_dec(v_val_1250_);
goto v___jp_1232_;
}
}
}
else
{
lean_dec(v___x_1249_);
goto v___jp_1232_;
}
}
v___jp_1264_:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1265_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__6));
lean_inc_ref(v_s_1209_);
v___x_1266_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1265_);
if (lean_obj_tag(v___x_1266_) == 1)
{
lean_object* v_val_1267_; lean_object* v___x_1268_; 
v_val_1267_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_val_1267_);
lean_dec_ref_known(v___x_1266_, 1);
v___x_1268_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg(v_val_1267_);
lean_dec(v_val_1267_);
if (lean_obj_tag(v___x_1268_) == 1)
{
lean_object* v_val_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1285_; 
lean_dec_ref(v_s_1209_);
v_val_1269_ = lean_ctor_get(v___x_1268_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1268_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1271_ = v___x_1268_;
v_isShared_1272_ = v_isSharedCheck_1285_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_val_1269_);
lean_dec(v___x_1268_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1285_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v_fst_1273_; lean_object* v_snd_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1283_; 
v_fst_1273_ = lean_ctor_get(v_val_1269_, 0);
lean_inc(v_fst_1273_);
v_snd_1274_ = lean_ctor_get(v_val_1269_, 1);
lean_inc(v_snd_1274_);
lean_dec(v_val_1269_);
v___x_1275_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__5));
v___x_1276_ = lean_string_append(v___x_1275_, v_fst_1273_);
lean_dec(v_fst_1273_);
v___x_1277_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__1));
v___x_1278_ = lean_string_append(v___x_1276_, v___x_1277_);
v___x_1279_ = lean_string_append(v___x_1278_, v_snd_1274_);
lean_dec(v_snd_1274_);
v___x_1280_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__2));
v___x_1281_ = lean_string_append(v___x_1279_, v___x_1280_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 0, v___x_1281_);
v___x_1283_ = v___x_1271_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1281_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
else
{
lean_dec(v___x_1268_);
goto v___jp_1247_;
}
}
else
{
lean_dec(v___x_1266_);
goto v___jp_1247_;
}
}
v___jp_1286_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__7));
lean_inc_ref(v_s_1209_);
v___x_1288_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1287_);
if (lean_obj_tag(v___x_1288_) == 1)
{
lean_object* v_val_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1302_; 
v_val_1289_ = lean_ctor_get(v___x_1288_, 0);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1302_ == 0)
{
v___x_1291_ = v___x_1288_;
v_isShared_1292_ = v_isSharedCheck_1302_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_val_1289_);
lean_dec(v___x_1288_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1302_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1293_ = lean_string_utf8_byte_size(v_val_1289_);
v___x_1294_ = lean_unsigned_to_nat(0u);
v___x_1295_ = lean_nat_dec_eq(v___x_1293_, v___x_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1300_; 
lean_dec_ref(v_s_1209_);
v___x_1296_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__5));
v___x_1297_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleBody(v_val_1289_);
lean_dec(v_val_1289_);
v___x_1298_ = lean_string_append(v___x_1296_, v___x_1297_);
lean_dec_ref(v___x_1297_);
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v___x_1298_);
v___x_1300_ = v___x_1291_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v___x_1298_);
v___x_1300_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
return v___x_1300_;
}
}
else
{
lean_del_object(v___x_1291_);
lean_dec(v_val_1289_);
goto v___jp_1264_;
}
}
}
else
{
lean_dec(v___x_1288_);
goto v___jp_1264_;
}
}
v___jp_1303_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__8));
lean_inc_ref(v_s_1209_);
v___x_1305_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_s_1209_, v___x_1304_);
if (lean_obj_tag(v___x_1305_) == 1)
{
lean_object* v_val_1306_; lean_object* v___x_1307_; 
v_val_1306_ = lean_ctor_get(v___x_1305_, 0);
lean_inc(v_val_1306_);
lean_dec_ref_known(v___x_1305_, 1);
v___x_1307_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleWithPkg(v_val_1306_);
lean_dec(v_val_1306_);
if (lean_obj_tag(v___x_1307_) == 1)
{
lean_object* v_val_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1324_; 
lean_dec_ref(v_s_1209_);
v_val_1308_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1310_ = v___x_1307_;
v_isShared_1311_ = v_isSharedCheck_1324_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_val_1308_);
lean_dec(v___x_1307_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1324_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_fst_1312_; lean_object* v_snd_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1322_; 
v_fst_1312_ = lean_ctor_get(v_val_1308_, 0);
lean_inc(v_fst_1312_);
v_snd_1313_ = lean_ctor_get(v_val_1308_, 1);
lean_inc(v_snd_1313_);
lean_dec(v_val_1308_);
v___x_1314_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__9));
v___x_1315_ = lean_string_append(v___x_1314_, v_fst_1312_);
lean_dec(v_fst_1312_);
v___x_1316_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__1));
v___x_1317_ = lean_string_append(v___x_1315_, v___x_1316_);
v___x_1318_ = lean_string_append(v___x_1317_, v_snd_1313_);
lean_dec(v_snd_1313_);
v___x_1319_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore___closed__2));
v___x_1320_ = lean_string_append(v___x_1318_, v___x_1319_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 0, v___x_1320_);
v___x_1322_ = v___x_1310_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1320_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
}
else
{
lean_dec(v___x_1307_);
goto v___jp_1286_;
}
}
else
{
lean_dec(v___x_1305_);
goto v___jp_1286_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_Demangle_demangleSymbol(lean_object* v_symbol_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; uint8_t v___x_1353_; 
v___x_1351_ = lean_string_utf8_byte_size(v_symbol_1350_);
v___x_1352_ = lean_unsigned_to_nat(0u);
v___x_1353_ = lean_nat_dec_eq(v___x_1351_, v___x_1352_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; lean_object* v_fst_1355_; lean_object* v_snd_1356_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1354_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix(v_symbol_1350_);
v_fst_1355_ = lean_ctor_get(v___x_1354_, 0);
lean_inc_n(v_fst_1355_, 2);
v_snd_1356_ = lean_ctor_get(v___x_1354_, 1);
lean_inc(v_snd_1356_);
lean_dec_ref(v___x_1354_);
v___x_1381_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__5));
v___x_1382_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_dropPrefix_x3f(v_fst_1355_, v___x_1381_);
if (lean_obj_tag(v___x_1382_) == 1)
{
lean_object* v_val_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1403_; 
v_val_1383_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1403_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1403_ == 0)
{
v___x_1385_ = v___x_1382_;
v_isShared_1386_ = v_isSharedCheck_1403_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_val_1383_);
lean_dec(v___x_1382_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1403_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
uint8_t v___x_1387_; 
lean_inc(v_val_1383_);
v___x_1387_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_isAllDigits(v_val_1383_);
if (v___x_1387_ == 0)
{
lean_del_object(v___x_1385_);
lean_dec(v_val_1383_);
goto v___jp_1357_;
}
else
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v_r_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; 
lean_dec(v_fst_1355_);
v___x_1388_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__6));
v___x_1389_ = lean_string_append(v___x_1388_, v_val_1383_);
lean_dec(v_val_1383_);
v___x_1390_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__7));
v_r_1391_ = lean_string_append(v___x_1389_, v___x_1390_);
v___x_1392_ = lean_string_utf8_byte_size(v_snd_1356_);
v___x_1393_ = lean_nat_dec_eq(v___x_1392_, v___x_1352_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1398_; 
v___x_1394_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__1));
v___x_1395_ = lean_string_append(v_r_1391_, v___x_1394_);
v___x_1396_ = lean_string_append(v___x_1395_, v_snd_1356_);
lean_dec(v_snd_1356_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 0, v___x_1396_);
v___x_1398_ = v___x_1385_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1396_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
else
{
lean_object* v___x_1401_; 
lean_dec(v_snd_1356_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 0, v_r_1391_);
v___x_1401_ = v___x_1385_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v_r_1391_);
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
}
else
{
lean_dec(v___x_1382_);
goto v___jp_1357_;
}
v___jp_1357_:
{
lean_object* v___x_1358_; uint8_t v___x_1359_; 
v___x_1358_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__0));
v___x_1359_ = lean_string_dec_eq(v_fst_1355_, v___x_1358_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1360_; 
v___x_1360_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_demangleCore(v_fst_1355_);
if (!lean_is_scalar(v___x_1360_))
{
lean_object* v_val_1361_; lean_object* v___x_1362_; uint8_t v___x_1363_; 
v_val_1361_ = lean_ctor_get(v___x_1360_, 0);
v___x_1362_ = lean_string_utf8_byte_size(v_snd_1356_);
v___x_1363_ = lean_nat_dec_eq(v___x_1362_, v___x_1352_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1373_; 
lean_inc(v_val_1361_);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1360_);
if (v_isSharedCheck_1373_ == 0)
{
lean_object* v_unused_1374_; 
v_unused_1374_ = lean_ctor_get(v___x_1360_, 0);
lean_dec(v_unused_1374_);
v___x_1365_ = v___x_1360_;
v_isShared_1366_ = v_isSharedCheck_1373_;
goto v_resetjp_1364_;
}
else
{
lean_dec(v___x_1360_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1373_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1371_; 
v___x_1367_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__1));
v___x_1368_ = lean_string_append(v_val_1361_, v___x_1367_);
v___x_1369_ = lean_string_append(v___x_1368_, v_snd_1356_);
lean_dec(v_snd_1356_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 0, v___x_1369_);
v___x_1371_ = v___x_1365_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1369_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
else
{
lean_dec(v_snd_1356_);
return v___x_1360_;
}
}
else
{
lean_dec(v_snd_1356_);
return v___x_1360_;
}
}
else
{
lean_object* v___x_1375_; uint8_t v___x_1376_; 
lean_dec(v_fst_1355_);
v___x_1375_ = lean_string_utf8_byte_size(v_snd_1356_);
v___x_1376_ = lean_nat_dec_eq(v___x_1375_, v___x_1352_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1377_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__2));
v___x_1378_ = lean_string_append(v___x_1377_, v_snd_1356_);
lean_dec(v_snd_1356_);
v___x_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1378_);
return v___x_1379_;
}
else
{
lean_object* v___x_1380_; 
lean_dec(v_snd_1356_);
v___x_1380_ = ((lean_object*)(l_Lean_Name_Demangle_demangleSymbol___closed__4));
return v___x_1380_;
}
}
}
}
else
{
lean_object* v___x_1404_; 
lean_dec_ref(v_symbol_1350_);
v___x_1404_ = lean_box(0);
return v___x_1404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile(lean_object* v_s_1405_, lean_object* v_pos_1406_, lean_object* v_pred_1407_){
_start:
{
lean_object* v___x_1408_; uint8_t v_decide_1409_; 
v___x_1408_ = lean_string_utf8_byte_size(v_s_1405_);
v_decide_1409_ = lean_nat_dec_eq(v_pos_1406_, v___x_1408_);
if (v_decide_1409_ == 0)
{
uint32_t v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; uint8_t v___x_1413_; 
v___x_1410_ = lean_string_utf8_get_fast(v_s_1405_, v_pos_1406_);
v___x_1411_ = lean_box_uint32(v___x_1410_);
lean_inc_ref(v_pred_1407_);
v___x_1412_ = lean_apply_1(v_pred_1407_, v___x_1411_);
v___x_1413_ = lean_unbox(v___x_1412_);
if (v___x_1413_ == 0)
{
lean_dec_ref(v_pred_1407_);
return v_pos_1406_;
}
else
{
lean_object* v___x_1414_; 
v___x_1414_ = lean_string_utf8_next_fast(v_s_1405_, v_pos_1406_);
lean_dec(v_pos_1406_);
v_pos_1406_ = v___x_1414_;
goto _start;
}
}
else
{
lean_dec_ref(v_pred_1407_);
return v_pos_1406_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile___boxed(lean_object* v_s_1416_, lean_object* v_pos_1417_, lean_object* v_pred_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile(v_s_1416_, v_pos_1417_, v_pred_1418_);
lean_dec_ref(v_s_1416_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082(lean_object* v_s_1420_, lean_object* v_p_u2081_1421_, lean_object* v_p_u2082_1422_){
_start:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1423_ = lean_unsigned_to_nat(0u);
v___x_1424_ = lean_string_utf8_extract_fast(v_s_1420_, v___x_1423_, v_p_u2081_1421_);
v___x_1425_ = lean_string_utf8_extract_fast(v_s_1420_, v_p_u2081_1421_, v_p_u2082_1422_);
v___x_1426_ = lean_string_utf8_byte_size(v_s_1420_);
v___x_1427_ = lean_string_utf8_extract_fast(v_s_1420_, v_p_u2082_1422_, v___x_1426_);
v___x_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1425_);
lean_ctor_set(v___x_1428_, 1, v___x_1427_);
v___x_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1424_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082___boxed(lean_object* v_s_1430_, lean_object* v_p_u2081_1431_, lean_object* v_p_u2082_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082(v_s_1430_, v_p_u2081_1431_, v_p_u2082_1432_);
lean_dec(v_p_u2082_1432_);
lean_dec(v_p_u2081_1431_);
lean_dec_ref(v_s_1430_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg(lean_object* v___x_1434_, lean_object* v___x_1435_, lean_object* v_line_1436_, lean_object* v_a_1437_, lean_object* v_b_1438_){
_start:
{
lean_object* v___x_1439_; uint8_t v_decide_1440_; 
v___x_1439_ = lean_nat_sub(v___x_1434_, v___x_1435_);
v_decide_1440_ = lean_nat_dec_eq(v_a_1437_, v___x_1439_);
lean_dec(v___x_1439_);
if (v_decide_1440_ == 0)
{
lean_object* v___x_1441_; uint32_t v___x_1442_; uint32_t v___x_1443_; uint8_t v___x_1444_; 
v___x_1441_ = lean_nat_add(v___x_1435_, v_a_1437_);
v___x_1442_ = lean_string_utf8_get_fast(v_line_1436_, v___x_1441_);
v___x_1443_ = 43;
v___x_1444_ = lean_uint32_dec_eq(v___x_1442_, v___x_1443_);
if (v___x_1444_ == 0)
{
uint32_t v___x_1445_; uint8_t v___x_1446_; 
v___x_1445_ = 41;
v___x_1446_ = lean_uint32_dec_eq(v___x_1442_, v___x_1445_);
if (v___x_1446_ == 0)
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
lean_dec(v_a_1437_);
v___x_1447_ = lean_box(0);
v___x_1448_ = lean_string_utf8_next_fast(v_line_1436_, v___x_1441_);
lean_dec(v___x_1441_);
v___x_1449_ = lean_nat_sub(v___x_1448_, v___x_1435_);
v_a_1437_ = v___x_1449_;
v_b_1438_ = v___x_1447_;
goto _start;
}
else
{
lean_object* v___x_1451_; 
lean_dec(v___x_1441_);
v___x_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1451_, 0, v_a_1437_);
return v___x_1451_;
}
}
else
{
lean_object* v___x_1452_; 
lean_dec(v___x_1441_);
v___x_1452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1452_, 0, v_a_1437_);
return v___x_1452_;
}
}
else
{
lean_dec(v_a_1437_);
lean_inc(v_b_1438_);
return v_b_1438_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg___boxed(lean_object* v___x_1453_, lean_object* v___x_1454_, lean_object* v_line_1455_, lean_object* v_a_1456_, lean_object* v_b_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg(v___x_1453_, v___x_1454_, v_line_1455_, v_a_1456_, v_b_1457_);
lean_dec(v_b_1457_);
lean_dec_ref(v_line_1455_);
lean_dec(v___x_1454_);
lean_dec(v___x_1453_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg(lean_object* v___x_1459_, lean_object* v_line_1460_, lean_object* v_a_1461_, lean_object* v_b_1462_){
_start:
{
uint8_t v_decide_1463_; 
v_decide_1463_ = lean_nat_dec_eq(v_a_1461_, v___x_1459_);
if (v_decide_1463_ == 0)
{
uint32_t v___x_1464_; uint32_t v___x_1465_; uint8_t v___x_1466_; 
v___x_1464_ = lean_string_utf8_get_fast(v_line_1460_, v_a_1461_);
v___x_1465_ = 40;
v___x_1466_ = lean_uint32_dec_eq(v___x_1464_, v___x_1465_);
if (v___x_1466_ == 0)
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1467_ = lean_box(0);
v___x_1468_ = lean_string_utf8_next_fast(v_line_1460_, v_a_1461_);
lean_dec(v_a_1461_);
v_a_1461_ = v___x_1468_;
v_b_1462_ = v___x_1467_;
goto _start;
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1470_, 0, v_a_1461_);
return v___x_1470_;
}
}
else
{
lean_dec(v_a_1461_);
lean_inc(v_b_1462_);
return v_b_1462_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg___boxed(lean_object* v___x_1471_, lean_object* v_line_1472_, lean_object* v_a_1473_, lean_object* v_b_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg(v___x_1471_, v_line_1472_, v_a_1473_, v_b_1474_);
lean_dec(v_b_1474_);
lean_dec_ref(v_line_1472_);
lean_dec(v___x_1471_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux(lean_object* v_line_1476_){
_start:
{
lean_object* v_searcher_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
v_searcher_1477_ = lean_unsigned_to_nat(0u);
v___x_1478_ = lean_string_utf8_byte_size(v_line_1476_);
v___x_1479_ = lean_box(0);
v___x_1480_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg(v___x_1478_, v_line_1476_, v_searcher_1477_, v___x_1479_);
if (!lean_is_scalar(v___x_1480_))
{
lean_object* v_val_1481_; uint8_t v_decide_1482_; 
v_val_1481_ = lean_ctor_get(v___x_1480_, 0);
lean_inc(v_val_1481_);
lean_dec_ref_known(v___x_1480_, 1);
v_decide_1482_ = lean_nat_dec_eq(v_val_1481_, v___x_1478_);
if (v_decide_1482_ == 0)
{
lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1483_ = lean_string_utf8_next_fast(v_line_1476_, v_val_1481_);
lean_dec(v_val_1481_);
v___x_1484_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg(v___x_1478_, v___x_1483_, v_line_1476_, v_searcher_1477_, v___x_1479_);
if (!lean_is_scalar(v___x_1484_))
{
lean_object* v_val_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1495_; 
v_val_1485_ = lean_ctor_get(v___x_1484_, 0);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1484_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1487_ = v___x_1484_;
v_isShared_1488_ = v_isSharedCheck_1495_;
goto v_resetjp_1486_;
}
else
{
lean_inc(v_val_1485_);
lean_dec(v___x_1484_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1495_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1489_; uint8_t v_decide_1490_; 
v___x_1489_ = lean_nat_add(v___x_1483_, v_val_1485_);
lean_dec(v_val_1485_);
v_decide_1490_ = lean_nat_dec_eq(v___x_1489_, v___x_1483_);
if (v_decide_1490_ == 0)
{
lean_object* v___x_1491_; lean_object* v___x_1493_; 
v___x_1491_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082(v_line_1476_, v___x_1483_, v___x_1489_);
lean_dec(v___x_1489_);
if (v_isShared_1488_ == 0)
{
lean_ctor_set(v___x_1487_, 0, v___x_1491_);
v___x_1493_ = v___x_1487_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v___x_1491_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
else
{
lean_dec(v___x_1489_);
lean_del_object(v___x_1487_);
return v___x_1479_;
}
}
}
else
{
return v___x_1479_;
}
}
else
{
lean_dec(v_val_1481_);
return v___x_1479_;
}
}
else
{
return v___x_1479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux___boxed(lean_object* v_line_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux(v_line_1496_);
lean_dec_ref(v_line_1496_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0(lean_object* v___x_1498_, lean_object* v___x_1499_, lean_object* v_line_1500_, lean_object* v_inst_1501_, lean_object* v_R_1502_, lean_object* v_a_1503_, lean_object* v_b_1504_, lean_object* v_c_1505_){
_start:
{
lean_object* v___x_1506_; 
v___x_1506_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___redArg(v___x_1498_, v_line_1500_, v_a_1503_, v_b_1504_);
return v___x_1506_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0___boxed(lean_object* v___x_1507_, lean_object* v___x_1508_, lean_object* v_line_1509_, lean_object* v_inst_1510_, lean_object* v_R_1511_, lean_object* v_a_1512_, lean_object* v_b_1513_, lean_object* v_c_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__0(v___x_1507_, v___x_1508_, v_line_1509_, v_inst_1510_, v_R_1511_, v_a_1512_, v_b_1513_, v_c_1514_);
lean_dec(v_b_1513_);
lean_dec_ref(v_line_1509_);
lean_dec_ref(v___x_1508_);
lean_dec(v___x_1507_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1(lean_object* v___x_1516_, lean_object* v___x_1517_, lean_object* v___x_1518_, lean_object* v_line_1519_, lean_object* v_inst_1520_, lean_object* v_R_1521_, lean_object* v_a_1522_, lean_object* v_b_1523_, lean_object* v_c_1524_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___redArg(v___x_1516_, v___x_1517_, v_line_1519_, v_a_1522_, v_b_1523_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1___boxed(lean_object* v___x_1526_, lean_object* v___x_1527_, lean_object* v___x_1528_, lean_object* v_line_1529_, lean_object* v_inst_1530_, lean_object* v_R_1531_, lean_object* v_a_1532_, lean_object* v_b_1533_, lean_object* v_c_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux_spec__1(v___x_1526_, v___x_1527_, v___x_1528_, v_line_1529_, v_inst_1530_, v_R_1531_, v_a_1532_, v_b_1533_, v_c_1534_);
lean_dec(v_b_1533_);
lean_dec_ref(v_line_1529_);
lean_dec_ref(v___x_1528_);
lean_dec(v___x_1527_);
lean_dec(v___x_1526_);
return v_res_1535_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__0(uint32_t v_x_1536_){
_start:
{
uint32_t v___x_1547_; uint8_t v___x_1548_; 
v___x_1547_ = 48;
v___x_1548_ = lean_uint32_dec_le(v___x_1547_, v_x_1536_);
if (v___x_1548_ == 0)
{
goto v___jp_1542_;
}
else
{
uint32_t v___x_1549_; uint8_t v___x_1550_; 
v___x_1549_ = 57;
v___x_1550_ = lean_uint32_dec_le(v_x_1536_, v___x_1549_);
if (v___x_1550_ == 0)
{
goto v___jp_1542_;
}
else
{
return v___x_1550_;
}
}
v___jp_1537_:
{
uint32_t v___x_1538_; uint8_t v___x_1539_; 
v___x_1538_ = 65;
v___x_1539_ = lean_uint32_dec_le(v___x_1538_, v_x_1536_);
if (v___x_1539_ == 0)
{
return v___x_1539_;
}
else
{
uint32_t v___x_1540_; uint8_t v___x_1541_; 
v___x_1540_ = 70;
v___x_1541_ = lean_uint32_dec_le(v_x_1536_, v___x_1540_);
return v___x_1541_;
}
}
v___jp_1542_:
{
uint32_t v___x_1543_; uint8_t v___x_1544_; 
v___x_1543_ = 97;
v___x_1544_ = lean_uint32_dec_le(v___x_1543_, v_x_1536_);
if (v___x_1544_ == 0)
{
goto v___jp_1537_;
}
else
{
uint32_t v___x_1545_; uint8_t v___x_1546_; 
v___x_1545_ = 102;
v___x_1546_ = lean_uint32_dec_le(v_x_1536_, v___x_1545_);
if (v___x_1546_ == 0)
{
goto v___jp_1537_;
}
else
{
return v___x_1546_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__0___boxed(lean_object* v_x_1551_){
_start:
{
uint32_t v_x_2719__boxed_1552_; uint8_t v_res_1553_; lean_object* v_r_1554_; 
v_x_2719__boxed_1552_ = lean_unbox_uint32(v_x_1551_);
lean_dec(v_x_1551_);
v_res_1553_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__0(v_x_2719__boxed_1552_);
v_r_1554_ = lean_box(v_res_1553_);
return v_r_1554_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__1(uint32_t v_x_1555_){
_start:
{
uint32_t v___x_1556_; uint8_t v___x_1557_; 
v___x_1556_ = 32;
v___x_1557_ = lean_uint32_dec_eq(v_x_1555_, v___x_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__1___boxed(lean_object* v_x_1558_){
_start:
{
uint32_t v_x_2750__boxed_1559_; uint8_t v_res_1560_; lean_object* v_r_1561_; 
v_x_2750__boxed_1559_ = lean_unbox_uint32(v_x_1558_);
lean_dec(v_x_1558_);
v_res_1560_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___lam__1(v_x_2750__boxed_1559_);
v_r_1561_ = lean_box(v_res_1560_);
return v_r_1561_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg(lean_object* v___x_1562_, lean_object* v_line_1563_, lean_object* v___x_1564_, lean_object* v___x_1565_, lean_object* v_a_1566_, lean_object* v_b_1567_){
_start:
{
lean_object* v___x_1568_; 
v___x_1568_ = lean_box(0);
switch(lean_obj_tag(v_a_1566_))
{
case 0:
{
lean_object* v_pos_1569_; lean_object* v___x_1570_; 
v_pos_1569_ = lean_ctor_get(v_a_1566_, 0);
lean_inc(v_pos_1569_);
lean_dec_ref_known(v_a_1566_, 1);
v___x_1570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1570_, 0, v_pos_1569_);
return v___x_1570_;
}
case 1:
{
lean_object* v_pos_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1582_; 
v_pos_1571_ = lean_ctor_get(v_a_1566_, 0);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_a_1566_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1573_ = v_a_1566_;
v_isShared_1574_ = v_isSharedCheck_1582_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_pos_1571_);
lean_dec(v_a_1566_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1582_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
v___x_1575_ = lean_nat_add(v___x_1562_, v_pos_1571_);
lean_dec(v_pos_1571_);
v___x_1576_ = lean_string_utf8_next_fast(v_line_1563_, v___x_1575_);
lean_dec(v___x_1575_);
v___x_1577_ = lean_nat_sub(v___x_1576_, v___x_1562_);
if (v_isShared_1574_ == 0)
{
lean_ctor_set_tag(v___x_1573_, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1577_);
v___x_1579_ = v___x_1573_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v___x_1577_);
v___x_1579_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
v_a_1566_ = v___x_1579_;
v_b_1567_ = v___x_1568_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_1583_; lean_object* v_table_1584_; lean_object* v_stackPos_1585_; lean_object* v_needlePos_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1639_; 
v_needle_1583_ = lean_ctor_get(v_a_1566_, 0);
v_table_1584_ = lean_ctor_get(v_a_1566_, 1);
v_stackPos_1585_ = lean_ctor_get(v_a_1566_, 2);
v_needlePos_1586_ = lean_ctor_get(v_a_1566_, 3);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_a_1566_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1588_ = v_a_1566_;
v_isShared_1589_ = v_isSharedCheck_1639_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_needlePos_1586_);
lean_inc(v_stackPos_1585_);
lean_inc(v_table_1584_);
lean_inc(v_needle_1583_);
lean_dec(v_a_1566_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1639_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v_str_1590_; lean_object* v_startInclusive_1591_; lean_object* v_endExclusive_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
v_str_1590_ = lean_ctor_get(v_needle_1583_, 0);
v_startInclusive_1591_ = lean_ctor_get(v_needle_1583_, 1);
v_endExclusive_1592_ = lean_ctor_get(v_needle_1583_, 2);
v___x_1593_ = lean_nat_sub(v_stackPos_1585_, v_needlePos_1586_);
v___x_1594_ = lean_nat_sub(v_endExclusive_1592_, v_startInclusive_1591_);
v___x_1595_ = lean_nat_add(v___x_1593_, v___x_1594_);
v___x_1596_ = lean_nat_sub(v___x_1565_, v___x_1562_);
v___x_1597_ = lean_nat_dec_le(v___x_1595_, v___x_1596_);
lean_dec(v___x_1595_);
if (v___x_1597_ == 0)
{
uint8_t v___x_1598_; 
lean_dec(v___x_1594_);
lean_del_object(v___x_1588_);
lean_dec(v_needlePos_1586_);
lean_dec(v_stackPos_1585_);
lean_dec_ref(v_table_1584_);
lean_dec_ref(v_needle_1583_);
v___x_1598_ = lean_nat_dec_lt(v___x_1593_, v___x_1596_);
lean_dec(v___x_1596_);
lean_dec(v___x_1593_);
if (v___x_1598_ == 0)
{
lean_inc(v_b_1567_);
return v_b_1567_;
}
else
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_box(3);
v_a_1566_ = v___x_1599_;
v_b_1567_ = v___x_1568_;
goto _start;
}
}
else
{
lean_object* v___x_1601_; uint8_t v_stackByte_1602_; lean_object* v___x_1603_; uint8_t v_patByte_1604_; uint8_t v___x_1605_; 
lean_dec(v___x_1596_);
lean_dec(v___x_1593_);
v___x_1601_ = lean_nat_add(v___x_1562_, v_stackPos_1585_);
v_stackByte_1602_ = lean_string_get_byte_fast(v_line_1563_, v___x_1601_);
v___x_1603_ = lean_nat_add(v_startInclusive_1591_, v_needlePos_1586_);
v_patByte_1604_ = lean_string_get_byte_fast(v_str_1590_, v___x_1603_);
v___x_1605_ = lean_uint8_dec_eq(v_stackByte_1602_, v_patByte_1604_);
if (v___x_1605_ == 0)
{
lean_object* v___x_1606_; uint8_t v_decide_1607_; 
lean_dec(v___x_1594_);
v___x_1606_ = lean_unsigned_to_nat(0u);
v_decide_1607_ = lean_nat_dec_eq(v_needlePos_1586_, v___x_1606_);
if (v_decide_1607_ == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v_newNeedlePos_1610_; uint8_t v___x_1611_; 
v___x_1608_ = lean_unsigned_to_nat(1u);
v___x_1609_ = lean_nat_sub(v_needlePos_1586_, v___x_1608_);
lean_dec(v_needlePos_1586_);
v_newNeedlePos_1610_ = lean_array_fget_borrowed(v_table_1584_, v___x_1609_);
lean_dec(v___x_1609_);
v___x_1611_ = lean_nat_dec_eq(v_newNeedlePos_1610_, v___x_1606_);
if (v___x_1611_ == 0)
{
lean_object* v___x_1613_; 
lean_inc(v_newNeedlePos_1610_);
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 3, v_newNeedlePos_1610_);
v___x_1613_ = v___x_1588_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_needle_1583_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_table_1584_);
lean_ctor_set(v_reuseFailAlloc_1615_, 2, v_stackPos_1585_);
lean_ctor_set(v_reuseFailAlloc_1615_, 3, v_newNeedlePos_1610_);
v___x_1613_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
v_a_1566_ = v___x_1613_;
v_b_1567_ = v___x_1568_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_1616_; lean_object* v___x_1618_; 
v_nextStackPos_1616_ = l_String_Slice_posGE___redArg(v___x_1564_, v_stackPos_1585_);
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 3, v___x_1606_);
lean_ctor_set(v___x_1588_, 2, v_nextStackPos_1616_);
v___x_1618_ = v___x_1588_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v_needle_1583_);
lean_ctor_set(v_reuseFailAlloc_1620_, 1, v_table_1584_);
lean_ctor_set(v_reuseFailAlloc_1620_, 2, v_nextStackPos_1616_);
lean_ctor_set(v_reuseFailAlloc_1620_, 3, v___x_1606_);
v___x_1618_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
v_a_1566_ = v___x_1618_;
v_b_1567_ = v___x_1568_;
goto _start;
}
}
}
else
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v_nextStackPos_1623_; lean_object* v___x_1625_; 
lean_dec(v_needlePos_1586_);
v___x_1621_ = lean_unsigned_to_nat(1u);
v___x_1622_ = lean_nat_add(v_stackPos_1585_, v___x_1621_);
lean_dec(v_stackPos_1585_);
v_nextStackPos_1623_ = l_String_Slice_posGE___redArg(v___x_1564_, v___x_1622_);
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 3, v___x_1606_);
lean_ctor_set(v___x_1588_, 2, v_nextStackPos_1623_);
v___x_1625_ = v___x_1588_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_needle_1583_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_table_1584_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_nextStackPos_1623_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v___x_1606_);
v___x_1625_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
v_a_1566_ = v___x_1625_;
v_b_1567_ = v___x_1568_;
goto _start;
}
}
}
else
{
lean_object* v___x_1628_; lean_object* v_nextStackPos_1629_; lean_object* v_nextNeedlePos_1630_; uint8_t v_decide_1631_; 
v___x_1628_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1629_ = lean_nat_add(v_stackPos_1585_, v___x_1628_);
lean_dec(v_stackPos_1585_);
v_nextNeedlePos_1630_ = lean_nat_add(v_needlePos_1586_, v___x_1628_);
lean_dec(v_needlePos_1586_);
v_decide_1631_ = lean_nat_dec_eq(v_nextNeedlePos_1630_, v___x_1594_);
lean_dec(v___x_1594_);
if (v_decide_1631_ == 0)
{
lean_object* v___x_1633_; 
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 3, v_nextNeedlePos_1630_);
lean_ctor_set(v___x_1588_, 2, v_nextStackPos_1629_);
v___x_1633_ = v___x_1588_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_needle_1583_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_table_1584_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_nextStackPos_1629_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v_nextNeedlePos_1630_);
v___x_1633_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
v_a_1566_ = v___x_1633_;
goto _start;
}
}
else
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
lean_del_object(v___x_1588_);
lean_dec_ref(v_table_1584_);
lean_dec_ref(v_needle_1583_);
v___x_1636_ = lean_nat_sub(v_nextStackPos_1629_, v_nextNeedlePos_1630_);
lean_dec(v_nextNeedlePos_1630_);
lean_dec(v_nextStackPos_1629_);
v___x_1637_ = l_String_Slice_pos_x21(v___x_1564_, v___x_1636_);
lean_dec(v___x_1636_);
v___x_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
return v___x_1638_;
}
}
}
}
}
case 3:
{
lean_inc(v_b_1567_);
return v_b_1567_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg___boxed(lean_object* v___x_1640_, lean_object* v_line_1641_, lean_object* v___x_1642_, lean_object* v___x_1643_, lean_object* v_a_1644_, lean_object* v_b_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg(v___x_1640_, v_line_1641_, v___x_1642_, v___x_1643_, v_a_1644_, v_b_1645_);
lean_dec(v_b_1645_);
lean_dec(v___x_1643_);
lean_dec_ref(v___x_1642_);
lean_dec_ref(v_line_1641_);
lean_dec(v___x_1640_);
return v_res_1646_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__2(void){
_start:
{
lean_object* v___x_1652_; lean_object* v___x_1653_; 
v___x_1652_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__1));
v___x_1653_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1652_);
return v___x_1653_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__3(void){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1654_ = lean_unsigned_to_nat(0u);
v___x_1655_ = lean_obj_once(&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__2, &l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__2_once, _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__2);
v___x_1656_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__1));
v___x_1657_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
lean_ctor_set(v___x_1657_, 1, v___x_1655_);
lean_ctor_set(v___x_1657_, 2, v___x_1654_);
lean_ctor_set(v___x_1657_, 3, v___x_1654_);
return v___x_1657_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__8(void){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__7));
v___x_1666_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1665_);
return v___x_1666_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__9(void){
_start:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1667_ = lean_unsigned_to_nat(0u);
v___x_1668_ = lean_obj_once(&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__8, &l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__8_once, _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__8);
v___x_1669_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__7));
v___x_1670_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
lean_ctor_set(v___x_1670_, 1, v___x_1668_);
lean_ctor_set(v___x_1670_, 2, v___x_1667_);
lean_ctor_set(v___x_1670_, 3, v___x_1667_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS(lean_object* v_line_1671_){
_start:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1672_ = lean_unsigned_to_nat(0u);
v___x_1673_ = lean_string_utf8_byte_size(v_line_1671_);
lean_inc_ref(v_line_1671_);
v___x_1674_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1674_, 0, v_line_1671_);
lean_ctor_set(v___x_1674_, 1, v___x_1672_);
lean_ctor_set(v___x_1674_, 2, v___x_1673_);
v___x_1675_ = lean_obj_once(&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__3, &l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__3_once, _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__3);
v___x_1676_ = lean_box(0);
v___x_1677_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_stripColdSuffix_spec__0___redArg(v_line_1671_, v___x_1674_, v___x_1673_, v___x_1675_, v___x_1676_);
lean_dec_ref_known(v___x_1674_, 3);
if (!lean_is_scalar(v___x_1677_))
{
lean_object* v_val_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1703_; 
v_val_1678_ = lean_ctor_get(v___x_1677_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1677_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1680_ = v___x_1677_;
v_isShared_1681_ = v_isSharedCheck_1703_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_val_1678_);
lean_dec(v___x_1677_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1703_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
uint8_t v_decide_1682_; 
v_decide_1682_ = lean_nat_dec_eq(v_val_1678_, v___x_1673_);
if (v_decide_1682_ == 0)
{
lean_object* v___x_1683_; uint8_t v_decide_1684_; 
v___x_1683_ = lean_string_utf8_next_fast(v_line_1671_, v_val_1678_);
lean_dec(v_val_1678_);
v_decide_1684_ = lean_nat_dec_eq(v___x_1683_, v___x_1673_);
if (v_decide_1684_ == 0)
{
lean_object* v___f_1685_; lean_object* v___f_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___y_1691_; uint8_t v_decide_1697_; 
v___f_1685_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__4));
v___f_1686_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__5));
v___x_1687_ = lean_string_utf8_next_fast(v_line_1671_, v___x_1683_);
v___x_1688_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile(v_line_1671_, v___x_1687_, v___f_1685_);
v___x_1689_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_skipWhile(v_line_1671_, v___x_1688_, v___f_1686_);
v_decide_1697_ = lean_nat_dec_eq(v___x_1689_, v___x_1673_);
if (v_decide_1697_ == 0)
{
lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_inc(v___x_1689_);
lean_inc_ref(v_line_1671_);
v___x_1698_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1698_, 0, v_line_1671_);
lean_ctor_set(v___x_1698_, 1, v___x_1689_);
lean_ctor_set(v___x_1698_, 2, v___x_1673_);
v___x_1699_ = lean_obj_once(&l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__9, &l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__9_once, _init_l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS___closed__9);
v___x_1700_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg(v___x_1689_, v_line_1671_, v___x_1698_, v___x_1673_, v___x_1699_, v___x_1676_);
lean_dec_ref_known(v___x_1698_, 3);
if (!lean_is_scalar(v___x_1700_))
{
lean_object* v_val_1701_; lean_object* v___x_1702_; 
v_val_1701_ = lean_ctor_get(v___x_1700_, 0);
lean_inc(v_val_1701_);
lean_dec_ref_known(v___x_1700_, 1);
v___x_1702_ = lean_nat_add(v___x_1689_, v_val_1701_);
lean_dec(v_val_1701_);
v___y_1691_ = v___x_1702_;
goto v___jp_1690_;
}
else
{
v___y_1691_ = v___x_1673_;
goto v___jp_1690_;
}
}
else
{
lean_dec(v___x_1689_);
lean_del_object(v___x_1680_);
lean_dec_ref(v_line_1671_);
return v___x_1676_;
}
v___jp_1690_:
{
uint8_t v_decide_1692_; 
v_decide_1692_ = lean_nat_dec_eq(v___y_1691_, v___x_1689_);
if (v_decide_1692_ == 0)
{
lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1693_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_splitAt_u2082(v_line_1671_, v___x_1689_, v___y_1691_);
lean_dec(v___y_1691_);
lean_dec(v___x_1689_);
lean_dec_ref(v_line_1671_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 0, v___x_1693_);
v___x_1695_ = v___x_1680_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1693_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
else
{
lean_dec(v___y_1691_);
lean_dec(v___x_1689_);
lean_del_object(v___x_1680_);
lean_dec_ref(v_line_1671_);
return v___x_1676_;
}
}
}
else
{
lean_del_object(v___x_1680_);
lean_dec_ref(v_line_1671_);
return v___x_1676_;
}
}
else
{
lean_del_object(v___x_1680_);
lean_dec(v_val_1678_);
lean_dec_ref(v_line_1671_);
return v___x_1676_;
}
}
}
else
{
lean_dec_ref(v_line_1671_);
return v___x_1676_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0(lean_object* v___x_1704_, lean_object* v_line_1705_, lean_object* v___x_1706_, lean_object* v___x_1707_, lean_object* v_inst_1708_, lean_object* v_R_1709_, lean_object* v_a_1710_, lean_object* v_b_1711_, lean_object* v_c_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___redArg(v___x_1704_, v_line_1705_, v___x_1706_, v___x_1707_, v_a_1710_, v_b_1711_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0___boxed(lean_object* v___x_1714_, lean_object* v_line_1715_, lean_object* v___x_1716_, lean_object* v___x_1717_, lean_object* v_inst_1718_, lean_object* v_R_1719_, lean_object* v_a_1720_, lean_object* v_b_1721_, lean_object* v_c_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS_spec__0(v___x_1714_, v_line_1715_, v___x_1716_, v___x_1717_, v_inst_1718_, v_R_1719_, v_a_1720_, v_b_1721_, v_c_1722_);
lean_dec(v_b_1721_);
lean_dec(v___x_1717_);
lean_dec_ref(v___x_1716_);
lean_dec_ref(v_line_1715_);
lean_dec(v___x_1714_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol(lean_object* v_line_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryLinux(v_line_1724_);
if (!lean_is_scalar(v___x_1725_))
{
lean_dec_ref(v_line_1724_);
return v___x_1725_;
}
else
{
lean_object* v___x_1726_; 
v___x_1726_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol_tryMacOS(v_line_1724_);
return v___x_1726_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_Demangle_demangleBtLine(lean_object* v_line_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_extractSymbol(v_line_1727_);
if (!lean_is_scalar(v___x_1728_))
{
lean_object* v_val_1730_; lean_object* v_snd_1731_; lean_object* v_fst_1732_; lean_object* v_fst_1733_; lean_object* v_snd_1734_; lean_object* v___x_1735_; 
v_val_1730_ = lean_ctor_get(v___x_1728_, 0);
lean_inc(v_val_1730_);
lean_dec_ref_known(v___x_1728_, 1);
v_snd_1731_ = lean_ctor_get(v_val_1730_, 1);
lean_inc(v_snd_1731_);
v_fst_1732_ = lean_ctor_get(v_val_1730_, 0);
lean_inc(v_fst_1732_);
lean_dec(v_val_1730_);
v_fst_1733_ = lean_ctor_get(v_snd_1731_, 0);
lean_inc(v_fst_1733_);
v_snd_1734_ = lean_ctor_get(v_snd_1731_, 1);
lean_inc(v_snd_1734_);
lean_dec(v_snd_1731_);
v___x_1735_ = l_Lean_Name_Demangle_demangleSymbol(v_fst_1733_);
if (!lean_is_scalar(v___x_1735_))
{
lean_object* v_val_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1745_; 
v_val_1736_ = lean_ctor_get(v___x_1735_, 0);
v_isSharedCheck_1745_ = !lean_is_exclusive(v___x_1735_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1738_ = v___x_1735_;
v_isShared_1739_ = v_isSharedCheck_1745_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_val_1736_);
lean_dec(v___x_1735_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1745_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
v___x_1740_ = lean_string_append(v_fst_1732_, v_val_1736_);
lean_dec(v_val_1736_);
v___x_1741_ = lean_string_append(v___x_1740_, v_snd_1734_);
lean_dec(v_snd_1734_);
if (v_isShared_1739_ == 0)
{
lean_ctor_set(v___x_1738_, 0, v___x_1741_);
v___x_1743_ = v___x_1738_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1741_);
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
lean_dec(v_snd_1734_);
lean_dec(v_fst_1732_);
return v___x_1735_;
}
}
else
{
lean_object* v___x_1729_; 
v___x_1729_ = lean_box(0);
return v___x_1729_;
}
}
}
LEAN_EXPORT lean_object* lean_demangle_bt_line_cstr(lean_object* v_line_1746_){
_start:
{
lean_object* v___x_1747_; 
v___x_1747_ = l_Lean_Name_Demangle_demangleBtLine(v_line_1746_);
if (!lean_is_scalar(v___x_1747_))
{
lean_object* v_val_1749_; 
v_val_1749_ = lean_ctor_get(v___x_1747_, 0);
lean_inc(v_val_1749_);
lean_dec_ref_known(v___x_1747_, 1);
return v_val_1749_;
}
else
{
lean_object* v___x_1748_; 
v___x_1748_ = ((lean_object*)(l___private_Lean_Compiler_NameDemangling_0__Lean_Name_Demangle_formatNameParts___closed__0));
return v___x_1748_;
}
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_NameTrie(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_NameMangling(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_NameDemangling(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_NameTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NameMangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_NameDemangling(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Lean_Data_NameTrie(uint8_t builtin);
lean_object* initialize_Lean_Compiler_NameMangling(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_NameDemangling(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_NameTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_NameMangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NameDemangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_NameDemangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_NameDemangling(builtin);
}
#ifdef __cplusplus
}
#endif
