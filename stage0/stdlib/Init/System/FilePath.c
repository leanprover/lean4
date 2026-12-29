// Lean compiler output
// Module: Init.System.FilePath
// Imports: import Init.Data.String.Modify import Init.Data.String.Search import Init.Data.String.Iterate public import Init.Data.ToString.Basic import Init.Data.Iterators.Consumers.Collect import Init.System.Platform import Init.Data.String.Length import Init.Data.Iterators.Combinators.Take import Init.Data.Iterators.Consumers.Access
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
extern uint8_t l_System_Platform_isWindows;
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
uint64_t lean_string_hash(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x3f(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_instDecidableEqPos___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_next_x3f(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_next_x21(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
static const lean_string_object l_System_instInhabitedFilePath_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_System_instInhabitedFilePath_default___closed__0 = (const lean_object*)&l_System_instInhabitedFilePath_default___closed__0_value;
LEAN_EXPORT const lean_object* l_System_instInhabitedFilePath_default = (const lean_object*)&l_System_instInhabitedFilePath_default___closed__0_value;
LEAN_EXPORT const lean_object* l_System_instInhabitedFilePath = (const lean_object*)&l_System_instInhabitedFilePath_default___closed__0_value;
LEAN_EXPORT uint8_t l_System_instDecidableEqFilePath_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_instDecidableEqFilePath_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_System_instDecidableEqFilePath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_instDecidableEqFilePath___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_System_instHashableFilePath_hash(lean_object*);
LEAN_EXPORT lean_object* l_System_instHashableFilePath_hash___boxed(lean_object*);
static const lean_closure_object l_System_instHashableFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_instHashableFilePath_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_System_instHashableFilePath___closed__0 = (const lean_object*)&l_System_instHashableFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_System_instHashableFilePath = (const lean_object*)&l_System_instHashableFilePath___closed__0_value;
static const lean_string_object l_System_instReprFilePath___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "FilePath.mk "};
static const lean_object* l_System_instReprFilePath___lam__0___closed__0 = (const lean_object*)&l_System_instReprFilePath___lam__0___closed__0_value;
static const lean_ctor_object l_System_instReprFilePath___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_System_instReprFilePath___lam__0___closed__0_value)}};
static const lean_object* l_System_instReprFilePath___lam__0___closed__1 = (const lean_object*)&l_System_instReprFilePath___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_System_instReprFilePath___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_instReprFilePath___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_System_instReprFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_instReprFilePath___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_System_instReprFilePath___closed__0 = (const lean_object*)&l_System_instReprFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_System_instReprFilePath = (const lean_object*)&l_System_instReprFilePath___closed__0_value;
LEAN_EXPORT lean_object* l_System_instToStringFilePath___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_System_instToStringFilePath___lam__0___boxed(lean_object*);
static const lean_closure_object l_System_instToStringFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_instToStringFilePath___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_System_instToStringFilePath___closed__0 = (const lean_object*)&l_System_instToStringFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_System_instToStringFilePath = (const lean_object*)&l_System_instToStringFilePath___closed__0_value;
LEAN_EXPORT uint32_t l_System_FilePath_pathSeparator;
LEAN_EXPORT lean_object* l_System_FilePath_pathSeparators___closed__0___boxed__const__1;
static lean_once_cell_t l_System_FilePath_pathSeparators___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_System_FilePath_pathSeparators___closed__0;
LEAN_EXPORT lean_object* l_System_FilePath_pathSeparators___closed__1___boxed__const__1;
static lean_once_cell_t l_System_FilePath_pathSeparators___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_System_FilePath_pathSeparators___closed__1;
LEAN_EXPORT lean_object* l_System_FilePath_pathSeparators;
LEAN_EXPORT uint32_t l_System_FilePath_extSeparator;
static const lean_string_object l_System_FilePath_exeExtension___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "exe"};
static const lean_object* l_System_FilePath_exeExtension___closed__0 = (const lean_object*)&l_System_FilePath_exeExtension___closed__0_value;
LEAN_EXPORT lean_object* l_System_FilePath_exeExtension;
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__0 = (const lean_object*)&l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__0_value;
static const lean_array_object l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__1 = (const lean_object*)&l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00System_FilePath_normalize_spec__0(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00System_FilePath_normalize_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00System_FilePath_normalize_spec__1(lean_object*, lean_object*);
static lean_once_cell_t l_System_FilePath_normalize___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_System_FilePath_normalize___closed__0;
static lean_once_cell_t l_System_FilePath_normalize___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_System_FilePath_normalize___closed__1;
LEAN_EXPORT lean_object* l_System_FilePath_normalize(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00System_FilePath_isAbsolute_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00System_FilePath_isAbsolute_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_isAbsolute___closed__0___boxed__const__1;
static lean_once_cell_t l_System_FilePath_isAbsolute___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_System_FilePath_isAbsolute___closed__0;
LEAN_EXPORT uint8_t l_System_FilePath_isAbsolute(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_isAbsolute___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_System_FilePath_isRelative(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_isRelative___boxed(lean_object*);
static lean_once_cell_t l_System_FilePath_join___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_System_FilePath_join___closed__0;
LEAN_EXPORT lean_object* l_System_FilePath_join(lean_object*, lean_object*);
static const lean_closure_object l_System_FilePath_instDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_FilePath_join, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_System_FilePath_instDiv___closed__0 = (const lean_object*)&l_System_FilePath_instDiv___closed__0_value;
LEAN_EXPORT const lean_object* l_System_FilePath_instDiv = (const lean_object*)&l_System_FilePath_instDiv___closed__0_value;
LEAN_EXPORT const lean_object* l_System_FilePath_instHDivString = (const lean_object*)&l_System_FilePath_instDiv___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_afterRootDirectory(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_parent(lean_object*);
static const lean_string_object l_System_FilePath_fileName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_System_FilePath_fileName___closed__0 = (const lean_object*)&l_System_FilePath_fileName___closed__0_value;
static const lean_string_object l_System_FilePath_fileName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ".."};
static const lean_object* l_System_FilePath_fileName___closed__1 = (const lean_object*)&l_System_FilePath_fileName___closed__1_value;
LEAN_EXPORT lean_object* l_System_FilePath_fileName(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_stem(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_fileStem(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_extension(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_withFileName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_addExtension___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_withExtension___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__6 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__6_value;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__6_value)}};
static const lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__7 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_System_FilePath_components___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_System_FilePath_components___closed__0 = (const lean_object*)&l_System_FilePath_components___closed__0_value;
LEAN_EXPORT lean_object* l_System_FilePath_components(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_mkFilePath(lean_object*);
LEAN_EXPORT lean_object* l_System_instCoeStringFilePath___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_System_instCoeStringFilePath___lam__0___boxed(lean_object*);
static const lean_closure_object l_System_instCoeStringFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_instCoeStringFilePath___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_System_instCoeStringFilePath___closed__0 = (const lean_object*)&l_System_instCoeStringFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_System_instCoeStringFilePath = (const lean_object*)&l_System_instCoeStringFilePath___closed__0_value;
LEAN_EXPORT uint32_t l_System_SearchPath_separator;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_SearchPath_parse(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00System_SearchPath_toString_spec__0(lean_object*, lean_object*);
static lean_once_cell_t l_System_SearchPath_toString___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_System_SearchPath_toString___closed__0;
LEAN_EXPORT lean_object* l_System_SearchPath_toString(lean_object*);
LEAN_EXPORT uint8_t l_System_instDecidableEqFilePath_decEq(lean_object* v_x_4_, lean_object* v_x_5_){
_start:
{
uint8_t v___x_6_; 
v___x_6_ = lean_string_dec_eq(v_x_4_, v_x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_System_instDecidableEqFilePath_decEq___boxed(lean_object* v_x_7_, lean_object* v_x_8_){
_start:
{
uint8_t v_res_9_; lean_object* v_r_10_; 
v_res_9_ = l_System_instDecidableEqFilePath_decEq(v_x_7_, v_x_8_);
lean_dec_ref(v_x_8_);
lean_dec_ref(v_x_7_);
v_r_10_ = lean_box(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT uint8_t l_System_instDecidableEqFilePath(lean_object* v_x_11_, lean_object* v_x_12_){
_start:
{
uint8_t v___x_13_; 
v___x_13_ = lean_string_dec_eq(v_x_11_, v_x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_System_instDecidableEqFilePath___boxed(lean_object* v_x_14_, lean_object* v_x_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = l_System_instDecidableEqFilePath(v_x_14_, v_x_15_);
lean_dec_ref(v_x_15_);
lean_dec_ref(v_x_14_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint64_t l_System_instHashableFilePath_hash(lean_object* v_t_18_){
_start:
{
uint64_t v___x_19_; 
v___x_19_ = lean_string_hash(v_t_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_System_instHashableFilePath_hash___boxed(lean_object* v_t_20_){
_start:
{
uint64_t v_res_21_; lean_object* v_r_22_; 
v_res_21_ = l_System_instHashableFilePath_hash(v_t_20_);
lean_dec_ref(v_t_20_);
v_r_22_ = lean_box_uint64(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT lean_object* l_System_instReprFilePath___lam__0(lean_object* v_p_28_, lean_object* v___y_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_30_ = ((lean_object*)(l_System_instReprFilePath___lam__0___closed__1));
v___x_31_ = l_String_quote(v_p_28_);
v___x_32_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
v___x_33_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_30_);
lean_ctor_set(v___x_33_, 1, v___x_32_);
v___x_34_ = l_Repr_addAppParen(v___x_33_, v___y_29_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_System_instReprFilePath___lam__0___boxed(lean_object* v_p_35_, lean_object* v___y_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_System_instReprFilePath___lam__0(v_p_35_, v___y_36_);
lean_dec(v___y_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_System_instToStringFilePath___lam__0(lean_object* v_p_40_){
_start:
{
lean_inc_ref(v_p_40_);
return v_p_40_;
}
}
LEAN_EXPORT lean_object* l_System_instToStringFilePath___lam__0___boxed(lean_object* v_p_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l_System_instToStringFilePath___lam__0(v_p_41_);
lean_dec_ref(v_p_41_);
return v_res_42_;
}
}
static uint32_t _init_l_System_FilePath_pathSeparator(void){
_start:
{
uint8_t v___x_45_; 
v___x_45_ = l_System_Platform_isWindows;
if (v___x_45_ == 0)
{
uint32_t v___x_46_; 
v___x_46_ = 47;
return v___x_46_;
}
else
{
uint32_t v___x_47_; 
v___x_47_ = 92;
return v___x_47_;
}
}
}
static lean_object* _init_l_System_FilePath_pathSeparators___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_48_; lean_object* v___x_49_; 
v___x_48_ = 47;
v___x_49_ = lean_box_uint32(v___x_48_);
return v___x_49_;
}
}
static lean_object* _init_l_System_FilePath_pathSeparators___closed__0(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_50_ = lean_box(0);
v___x_51_ = l_System_FilePath_pathSeparators___closed__0___boxed__const__1;
v___x_52_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set(v___x_52_, 1, v___x_50_);
return v___x_52_;
}
}
static lean_object* _init_l_System_FilePath_pathSeparators___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_53_; lean_object* v___x_54_; 
v___x_53_ = 92;
v___x_54_ = lean_box_uint32(v___x_53_);
return v___x_54_;
}
}
static lean_object* _init_l_System_FilePath_pathSeparators___closed__1(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_55_ = lean_obj_once(&l_System_FilePath_pathSeparators___closed__0, &l_System_FilePath_pathSeparators___closed__0_once, _init_l_System_FilePath_pathSeparators___closed__0);
v___x_56_ = l_System_FilePath_pathSeparators___closed__1___boxed__const__1;
v___x_57_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_56_);
lean_ctor_set(v___x_57_, 1, v___x_55_);
return v___x_57_;
}
}
static lean_object* _init_l_System_FilePath_pathSeparators(void){
_start:
{
uint8_t v___x_58_; 
v___x_58_ = l_System_Platform_isWindows;
if (v___x_58_ == 0)
{
lean_object* v___x_59_; 
v___x_59_ = lean_obj_once(&l_System_FilePath_pathSeparators___closed__0, &l_System_FilePath_pathSeparators___closed__0_once, _init_l_System_FilePath_pathSeparators___closed__0);
return v___x_59_;
}
else
{
lean_object* v___x_60_; 
v___x_60_ = lean_obj_once(&l_System_FilePath_pathSeparators___closed__1, &l_System_FilePath_pathSeparators___closed__1_once, _init_l_System_FilePath_pathSeparators___closed__1);
return v___x_60_;
}
}
}
static uint32_t _init_l_System_FilePath_extSeparator(void){
_start:
{
uint32_t v___x_61_; 
v___x_61_ = 46;
return v___x_61_;
}
}
static lean_object* _init_l_System_FilePath_exeExtension(void){
_start:
{
uint8_t v___x_63_; 
v___x_63_ = l_System_Platform_isWindows;
if (v___x_63_ == 0)
{
lean_object* v___x_64_; 
v___x_64_ = ((lean_object*)(l_System_instInhabitedFilePath_default___closed__0));
return v___x_64_;
}
else
{
lean_object* v___x_65_; 
v___x_65_ = ((lean_object*)(l_System_FilePath_exeExtension___closed__0));
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg(lean_object* v___x_66_, lean_object* v___x_67_, lean_object* v_a_68_, lean_object* v_b_69_){
_start:
{
lean_object* v_countdown_70_; lean_object* v_inner_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_87_; 
v_countdown_70_ = lean_ctor_get(v_a_68_, 0);
v_inner_71_ = lean_ctor_get(v_a_68_, 1);
v_isSharedCheck_87_ = !lean_is_exclusive(v_a_68_);
if (v_isSharedCheck_87_ == 0)
{
v___x_73_ = v_a_68_;
v_isShared_74_ = v_isSharedCheck_87_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_inner_71_);
lean_inc(v_countdown_70_);
lean_dec(v_a_68_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_87_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_75_ = lean_unsigned_to_nat(1u);
v___x_76_ = lean_nat_dec_eq(v_countdown_70_, v___x_75_);
if (v___x_76_ == 0)
{
uint8_t v_decide_77_; 
v_decide_77_ = lean_nat_dec_eq(v_inner_71_, v___x_67_);
if (v_decide_77_ == 0)
{
lean_object* v___x_78_; uint32_t v___x_79_; lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_78_ = lean_string_utf8_next_fast(v___x_66_, v_inner_71_);
v___x_79_ = lean_string_utf8_get_fast(v___x_66_, v_inner_71_);
lean_dec(v_inner_71_);
v___x_80_ = lean_nat_sub(v_countdown_70_, v___x_75_);
lean_dec(v_countdown_70_);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___x_78_);
lean_ctor_set(v___x_73_, 0, v___x_80_);
v___x_82_ = v___x_73_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v___x_80_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v___x_78_);
v___x_82_ = v_reuseFailAlloc_86_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = lean_box_uint32(v___x_79_);
v___x_84_ = lean_array_push(v_b_69_, v___x_83_);
v_a_68_ = v___x_82_;
v_b_69_ = v___x_84_;
goto _start;
}
}
else
{
lean_del_object(v___x_73_);
lean_dec(v_inner_71_);
lean_dec(v_countdown_70_);
return v_b_69_;
}
}
else
{
lean_del_object(v___x_73_);
lean_dec(v_inner_71_);
lean_dec(v_countdown_70_);
return v_b_69_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg___boxed(lean_object* v___x_88_, lean_object* v___x_89_, lean_object* v_a_90_, lean_object* v_b_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg(v___x_88_, v___x_89_, v_a_90_, v_b_91_);
lean_dec(v___x_89_);
lean_dec_ref(v___x_88_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter(lean_object* v_p_98_){
_start:
{
uint8_t v___x_99_; 
v___x_99_ = l_System_Platform_isWindows;
if (v___x_99_ == 0)
{
return v_p_98_;
}
else
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_string_utf8_byte_size(v_p_98_);
v___x_102_ = ((lean_object*)(l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__0));
v___x_103_ = ((lean_object*)(l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter___closed__1));
v___x_104_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg(v_p_98_, v___x_101_, v___x_102_, v___x_103_);
v___x_105_ = lean_array_to_list(v___x_104_);
if (!lean_is_scalar(v___x_105_))
{
lean_object* v_tail_106_; 
v_tail_106_ = lean_ctor_get(v___x_105_, 1);
lean_inc(v_tail_106_);
if (!lean_is_scalar(v_tail_106_))
{
lean_object* v_head_107_; lean_object* v_head_108_; lean_object* v_tail_109_; uint32_t v___x_110_; uint32_t v___x_111_; uint8_t v___x_112_; 
v_head_107_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_head_107_);
lean_dec_ref_known(v___x_105_, 2);
v_head_108_ = lean_ctor_get(v_tail_106_, 0);
lean_inc(v_head_108_);
v_tail_109_ = lean_ctor_get(v_tail_106_, 1);
lean_inc(v_tail_109_);
lean_dec_ref_known(v_tail_106_, 2);
v___x_110_ = 58;
v___x_111_ = lean_unbox_uint32(v_head_108_);
lean_dec(v_head_108_);
v___x_112_ = lean_uint32_dec_eq(v___x_111_, v___x_110_);
if (v___x_112_ == 0)
{
lean_dec(v_tail_109_);
lean_dec(v_head_107_);
return v_p_98_;
}
else
{
if (!lean_is_scalar(v_tail_109_))
{
lean_dec_ref_known(v_tail_109_, 2);
lean_dec(v_head_107_);
return v_p_98_;
}
else
{
uint32_t v___x_113_; uint32_t v___x_114_; uint8_t v___x_115_; 
v___x_113_ = 97;
v___x_114_ = lean_unbox_uint32(v_head_107_);
v___x_115_ = lean_uint32_dec_le(v___x_113_, v___x_114_);
if (v___x_115_ == 0)
{
lean_dec(v_head_107_);
return v_p_98_;
}
else
{
uint32_t v___x_116_; uint32_t v___x_117_; uint8_t v___x_118_; 
v___x_116_ = 122;
v___x_117_ = lean_unbox_uint32(v_head_107_);
lean_dec(v_head_107_);
v___x_118_ = lean_uint32_dec_le(v___x_117_, v___x_116_);
if (v___x_118_ == 0)
{
return v_p_98_;
}
else
{
uint32_t v___x_119_; uint8_t v___x_120_; 
v___x_119_ = lean_string_utf8_get(v_p_98_, v___x_100_);
v___x_120_ = lean_uint32_dec_le(v___x_113_, v___x_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; 
v___x_121_ = lean_string_utf8_set(v_p_98_, v___x_100_, v___x_119_);
return v___x_121_;
}
else
{
uint8_t v___x_122_; 
v___x_122_ = lean_uint32_dec_le(v___x_119_, v___x_116_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; 
v___x_123_ = lean_string_utf8_set(v_p_98_, v___x_100_, v___x_119_);
return v___x_123_;
}
else
{
uint32_t v___x_124_; uint32_t v___x_125_; lean_object* v___x_126_; 
v___x_124_ = 4294967264;
v___x_125_ = lean_uint32_add(v___x_119_, v___x_124_);
v___x_126_ = lean_string_utf8_set(v_p_98_, v___x_100_, v___x_125_);
return v___x_126_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_105_, 2);
return v_p_98_;
}
}
else
{
return v_p_98_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0(lean_object* v___x_127_, lean_object* v___x_128_, lean_object* v___x_129_, lean_object* v_inst_130_, lean_object* v_R_131_, lean_object* v_a_132_, lean_object* v_b_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___redArg(v___x_128_, v___x_129_, v_a_132_, v_b_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0___boxed(lean_object* v___x_135_, lean_object* v___x_136_, lean_object* v___x_137_, lean_object* v_inst_138_, lean_object* v_R_139_, lean_object* v_a_140_, lean_object* v_b_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter_spec__0(v___x_135_, v___x_136_, v___x_137_, v_inst_138_, v_R_139_, v_a_140_, v_b_141_);
lean_dec(v___x_137_);
lean_dec_ref(v___x_136_);
lean_dec_ref(v___x_135_);
return v_res_142_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00System_FilePath_normalize_spec__0(uint32_t v_a_143_, lean_object* v_x_144_){
_start:
{
if (!lean_is_scalar(v_x_144_))
{
lean_object* v_head_146_; lean_object* v_tail_147_; uint32_t v___x_148_; uint8_t v___x_149_; 
v_head_146_ = lean_ctor_get(v_x_144_, 0);
v_tail_147_ = lean_ctor_get(v_x_144_, 1);
v___x_148_ = lean_unbox_uint32(v_head_146_);
v___x_149_ = lean_uint32_dec_eq(v_a_143_, v___x_148_);
if (v___x_149_ == 0)
{
v_x_144_ = v_tail_147_;
goto _start;
}
else
{
return v___x_149_;
}
}
else
{
uint8_t v___x_145_; 
v___x_145_ = 0;
return v___x_145_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00System_FilePath_normalize_spec__0___boxed(lean_object* v_a_151_, lean_object* v_x_152_){
_start:
{
uint32_t v_a_boxed_153_; uint8_t v_res_154_; lean_object* v_r_155_; 
v_a_boxed_153_ = lean_unbox_uint32(v_a_151_);
lean_dec(v_a_151_);
v_res_154_ = l_List_elem___at___00System_FilePath_normalize_spec__0(v_a_boxed_153_, v_x_152_);
lean_dec(v_x_152_);
v_r_155_ = lean_box(v_res_154_);
return v_r_155_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00System_FilePath_normalize_spec__1(lean_object* v_s_156_, lean_object* v_p_157_){
_start:
{
lean_object* v___y_159_; lean_object* v___y_160_; uint32_t v___y_164_; lean_object* v___x_176_; uint8_t v_decide_177_; 
v___x_176_ = lean_string_utf8_byte_size(v_s_156_);
v_decide_177_ = lean_nat_dec_eq(v_p_157_, v___x_176_);
if (v_decide_177_ == 0)
{
lean_object* v___x_178_; uint32_t v___x_179_; uint8_t v___x_180_; 
v___x_178_ = l_System_FilePath_pathSeparators;
v___x_179_ = lean_string_utf8_get_fast(v_s_156_, v_p_157_);
v___x_180_ = l_List_elem___at___00System_FilePath_normalize_spec__0(v___x_179_, v___x_178_);
if (v___x_180_ == 0)
{
v___y_164_ = v___x_179_;
goto v___jp_163_;
}
else
{
uint32_t v___x_181_; 
v___x_181_ = l_System_FilePath_pathSeparator;
v___y_164_ = v___x_181_;
goto v___jp_163_;
}
}
else
{
lean_dec(v_p_157_);
return v_s_156_;
}
v___jp_158_:
{
lean_object* v___x_161_; 
v___x_161_ = lean_nat_add(v_p_157_, v___y_160_);
lean_dec(v_p_157_);
v_s_156_ = v___y_159_;
v_p_157_ = v___x_161_;
goto _start;
}
v___jp_163_:
{
lean_object* v___x_165_; uint32_t v___x_166_; uint8_t v___x_167_; 
lean_inc(v_p_157_);
v___x_165_ = lean_string_utf8_set(v_s_156_, v_p_157_, v___y_164_);
v___x_166_ = 127;
v___x_167_ = lean_uint32_dec_le(v___y_164_, v___x_166_);
if (v___x_167_ == 0)
{
uint32_t v___x_168_; uint8_t v___x_169_; 
v___x_168_ = 2047;
v___x_169_ = lean_uint32_dec_le(v___y_164_, v___x_168_);
if (v___x_169_ == 0)
{
uint32_t v___x_170_; uint8_t v___x_171_; 
v___x_170_ = 65535;
v___x_171_ = lean_uint32_dec_le(v___y_164_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; 
v___x_172_ = lean_unsigned_to_nat(4u);
v___y_159_ = v___x_165_;
v___y_160_ = v___x_172_;
goto v___jp_158_;
}
else
{
lean_object* v___x_173_; 
v___x_173_ = lean_unsigned_to_nat(3u);
v___y_159_ = v___x_165_;
v___y_160_ = v___x_173_;
goto v___jp_158_;
}
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_unsigned_to_nat(2u);
v___y_159_ = v___x_165_;
v___y_160_ = v___x_174_;
goto v___jp_158_;
}
}
else
{
lean_object* v___x_175_; 
v___x_175_ = lean_unsigned_to_nat(1u);
v___y_159_ = v___x_165_;
v___y_160_ = v___x_175_;
goto v___jp_158_;
}
}
}
}
static lean_object* _init_l_System_FilePath_normalize___closed__0(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = l_System_FilePath_pathSeparators;
v___x_183_ = l_List_lengthTR___redArg(v___x_182_);
return v___x_183_;
}
}
static uint8_t _init_l_System_FilePath_normalize___closed__1(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_184_ = lean_unsigned_to_nat(1u);
v___x_185_ = lean_obj_once(&l_System_FilePath_normalize___closed__0, &l_System_FilePath_normalize___closed__0_once, _init_l_System_FilePath_normalize___closed__0);
v___x_186_ = lean_nat_dec_eq(v___x_185_, v___x_184_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_normalize(lean_object* v_p_187_){
_start:
{
lean_object* v_p_188_; uint8_t v___x_189_; 
v_p_188_ = l___private_Init_System_FilePath_0__System_FilePath_normalize_normalizeDriveLetter(v_p_187_);
v___x_189_ = lean_uint8_once(&l_System_FilePath_normalize___closed__1, &l_System_FilePath_normalize___closed__1_once, _init_l_System_FilePath_normalize___closed__1);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; lean_object* v_p_191_; 
v___x_190_ = lean_unsigned_to_nat(0u);
v_p_191_ = l_String_mapAux___at___00System_FilePath_normalize_spec__1(v_p_188_, v___x_190_);
return v_p_191_;
}
else
{
return v_p_188_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00System_FilePath_isAbsolute_spec__1(lean_object* v_x_192_, lean_object* v_x_193_){
_start:
{
if (!lean_is_scalar(v_x_192_))
{
if (!lean_is_scalar(v_x_193_))
{
lean_object* v_val_197_; lean_object* v_val_198_; uint32_t v___x_199_; uint32_t v___x_200_; uint8_t v___x_201_; 
v_val_197_ = lean_ctor_get(v_x_192_, 0);
v_val_198_ = lean_ctor_get(v_x_193_, 0);
v___x_199_ = lean_unbox_uint32(v_val_197_);
v___x_200_ = lean_unbox_uint32(v_val_198_);
v___x_201_ = lean_uint32_dec_eq(v___x_199_, v___x_200_);
return v___x_201_;
}
else
{
uint8_t v___x_196_; 
v___x_196_ = 0;
return v___x_196_;
}
}
else
{
if (!lean_is_scalar(v_x_193_))
{
uint8_t v___x_195_; 
v___x_195_ = 0;
return v___x_195_;
}
else
{
uint8_t v___x_194_; 
v___x_194_ = 1;
return v___x_194_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00System_FilePath_isAbsolute_spec__1___boxed(lean_object* v_x_202_, lean_object* v_x_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_instBEqOption_beq___at___00System_FilePath_isAbsolute_spec__1(v_x_202_, v_x_203_);
lean_dec(v_x_203_);
lean_dec(v_x_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(lean_object* v___x_206_, lean_object* v___x_207_, lean_object* v_a_208_, lean_object* v_b_209_){
_start:
{
lean_object* v_str_210_; lean_object* v_startInclusive_211_; lean_object* v_endExclusive_212_; lean_object* v___x_213_; uint8_t v_decide_214_; 
v_str_210_ = lean_ctor_get(v___x_207_, 0);
v_startInclusive_211_ = lean_ctor_get(v___x_207_, 1);
v_endExclusive_212_ = lean_ctor_get(v___x_207_, 2);
v___x_213_ = lean_nat_sub(v_endExclusive_212_, v_startInclusive_211_);
v_decide_214_ = lean_nat_dec_eq(v_a_208_, v___x_213_);
lean_dec(v___x_213_);
if (v_decide_214_ == 0)
{
lean_object* v_zero_215_; uint8_t v_isZero_216_; 
v_zero_215_ = lean_unsigned_to_nat(0u);
v_isZero_216_ = lean_nat_dec_eq(v_b_209_, v_zero_215_);
if (v_isZero_216_ == 1)
{
uint32_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
lean_dec(v_b_209_);
v___x_217_ = lean_string_utf8_get_fast(v___x_206_, v_a_208_);
lean_dec(v_a_208_);
v___x_218_ = lean_box_uint32(v___x_217_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
return v___x_219_;
}
else
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v_one_223_; lean_object* v_n_224_; 
v___x_220_ = lean_nat_add(v_startInclusive_211_, v_a_208_);
lean_dec(v_a_208_);
v___x_221_ = lean_string_utf8_next_fast(v_str_210_, v___x_220_);
lean_dec(v___x_220_);
v___x_222_ = lean_nat_sub(v___x_221_, v_startInclusive_211_);
v_one_223_ = lean_unsigned_to_nat(1u);
v_n_224_ = lean_nat_sub(v_b_209_, v_one_223_);
lean_dec(v_b_209_);
v_a_208_ = v___x_222_;
v_b_209_ = v_n_224_;
goto _start;
}
}
else
{
lean_object* v___x_226_; 
lean_dec(v_b_209_);
lean_dec(v_a_208_);
v___x_226_ = lean_box(0);
return v___x_226_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg___boxed(lean_object* v___x_227_, lean_object* v___x_228_, lean_object* v_a_229_, lean_object* v_b_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(v___x_227_, v___x_228_, v_a_229_, v_b_230_);
lean_dec_ref(v___x_228_);
lean_dec_ref(v___x_227_);
return v_res_231_;
}
}
static lean_object* _init_l_System_FilePath_isAbsolute___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_232_; lean_object* v___x_233_; 
v___x_232_ = 58;
v___x_233_ = lean_box_uint32(v___x_232_);
return v___x_233_;
}
}
static lean_object* _init_l_System_FilePath_isAbsolute___closed__0(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = l_System_FilePath_isAbsolute___closed__0___boxed__const__1;
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT uint8_t l_System_FilePath_isAbsolute(lean_object* v_p_236_){
_start:
{
lean_object* v___x_237_; uint32_t v___y_239_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v_decide_251_; 
v___x_237_ = l_System_FilePath_pathSeparators;
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_string_utf8_byte_size(v_p_236_);
v_decide_251_ = lean_nat_dec_eq(v___x_249_, v___x_250_);
if (v_decide_251_ == 0)
{
uint32_t v___x_252_; 
v___x_252_ = lean_string_utf8_get_fast(v_p_236_, v___x_249_);
v___y_239_ = v___x_252_;
goto v___jp_238_;
}
else
{
uint32_t v___x_253_; 
v___x_253_ = 65;
v___y_239_ = v___x_253_;
goto v___jp_238_;
}
v___jp_238_:
{
uint8_t v___x_240_; 
v___x_240_ = l_List_elem___at___00System_FilePath_normalize_spec__0(v___y_239_, v___x_237_);
if (v___x_240_ == 0)
{
uint8_t v___x_241_; 
v___x_241_ = l_System_Platform_isWindows;
if (v___x_241_ == 0)
{
lean_dec_ref(v_p_236_);
return v___x_241_;
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_242_ = lean_unsigned_to_nat(0u);
v___x_243_ = lean_string_utf8_byte_size(v_p_236_);
lean_inc_ref(v_p_236_);
v___x_244_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_244_, 0, v_p_236_);
lean_ctor_set(v___x_244_, 1, v___x_242_);
lean_ctor_set(v___x_244_, 2, v___x_243_);
v___x_245_ = lean_unsigned_to_nat(1u);
v___x_246_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(v_p_236_, v___x_244_, v___x_242_, v___x_245_);
lean_dec_ref_known(v___x_244_, 3);
lean_dec_ref(v_p_236_);
v___x_247_ = lean_obj_once(&l_System_FilePath_isAbsolute___closed__0, &l_System_FilePath_isAbsolute___closed__0_once, _init_l_System_FilePath_isAbsolute___closed__0);
v___x_248_ = l_instBEqOption_beq___at___00System_FilePath_isAbsolute_spec__1(v___x_246_, v___x_247_);
lean_dec(v___x_246_);
return v___x_248_;
}
}
else
{
lean_dec_ref(v_p_236_);
return v___x_240_;
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_isAbsolute___boxed(lean_object* v_p_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l_System_FilePath_isAbsolute(v_p_254_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0(lean_object* v___x_257_, lean_object* v___x_258_, lean_object* v_n_259_, lean_object* v_it_260_){
_start:
{
lean_object* v___x_261_; 
v___x_261_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(v___x_258_, v___x_257_, v_it_260_, v_n_259_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0___boxed(lean_object* v___x_262_, lean_object* v___x_263_, lean_object* v_n_264_, lean_object* v_it_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0(v___x_262_, v___x_263_, v_n_264_, v_it_265_);
lean_dec_ref(v___x_263_);
lean_dec_ref(v___x_262_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0(lean_object* v___x_267_, lean_object* v___x_268_, lean_object* v_inst_269_, lean_object* v_R_270_, lean_object* v_a_271_, lean_object* v_b_272_){
_start:
{
lean_object* v___x_273_; 
v___x_273_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(v___x_267_, v___x_268_, v_a_271_, v_b_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___boxed(lean_object* v___x_274_, lean_object* v___x_275_, lean_object* v_inst_276_, lean_object* v_R_277_, lean_object* v_a_278_, lean_object* v_b_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0(v___x_274_, v___x_275_, v_inst_276_, v_R_277_, v_a_278_, v_b_279_);
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_274_);
return v_res_280_;
}
}
LEAN_EXPORT uint8_t l_System_FilePath_isRelative(lean_object* v_p_281_){
_start:
{
uint8_t v___x_282_; 
v___x_282_ = l_System_FilePath_isAbsolute(v_p_281_);
if (v___x_282_ == 0)
{
uint8_t v___x_283_; 
v___x_283_ = 1;
return v___x_283_;
}
else
{
uint8_t v___x_284_; 
v___x_284_ = 0;
return v___x_284_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_isRelative___boxed(lean_object* v_p_285_){
_start:
{
uint8_t v_res_286_; lean_object* v_r_287_; 
v_res_286_ = l_System_FilePath_isRelative(v_p_285_);
v_r_287_ = lean_box(v_res_286_);
return v_r_287_;
}
}
static lean_object* _init_l_System_FilePath_join___closed__0(void){
_start:
{
uint32_t v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = l_System_FilePath_pathSeparator;
v___x_289_ = ((lean_object*)(l_System_instInhabitedFilePath_default___closed__0));
v___x_290_ = lean_string_push(v___x_289_, v___x_288_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_join(lean_object* v_p_291_, lean_object* v_sub_292_){
_start:
{
uint8_t v___x_293_; 
lean_inc_ref(v_sub_292_);
v___x_293_ = l_System_FilePath_isAbsolute(v_sub_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_294_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_295_ = lean_string_append(v_p_291_, v___x_294_);
v___x_296_ = lean_string_append(v___x_295_, v_sub_292_);
lean_dec_ref(v_sub_292_);
return v___x_296_;
}
else
{
lean_dec_ref(v_p_291_);
return v_sub_292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___redArg(lean_object* v_s_300_, lean_object* v_p_301_, lean_object* v_i_302_){
_start:
{
lean_object* v_zero_303_; uint8_t v_isZero_304_; 
v_zero_303_ = lean_unsigned_to_nat(0u);
v_isZero_304_ = lean_nat_dec_eq(v_i_302_, v_zero_303_);
if (v_isZero_304_ == 1)
{
lean_object* v___x_305_; 
lean_dec(v_i_302_);
lean_dec_ref(v_p_301_);
lean_dec_ref(v_s_300_);
v___x_305_ = lean_box(0);
return v___x_305_;
}
else
{
lean_object* v_one_306_; lean_object* v_n_307_; uint8_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v_one_306_ = lean_unsigned_to_nat(1u);
v_n_307_ = lean_nat_sub(v_i_302_, v_one_306_);
lean_dec(v_i_302_);
lean_inc(v_n_307_);
v___x_308_ = lean_string_get_byte_fast(v_s_300_, v_n_307_);
v___x_309_ = lean_box(v___x_308_);
lean_inc_ref(v_p_301_);
v___x_310_ = lean_apply_1(v_p_301_, v___x_309_);
v___x_311_ = lean_unbox(v___x_310_);
if (v___x_311_ == 0)
{
v_i_302_ = v_n_307_;
goto _start;
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
lean_dec_ref(v_p_301_);
v___x_313_ = lean_string_utf8_byte_size(v_s_300_);
v___x_314_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_314_, 0, v_s_300_);
lean_ctor_set(v___x_314_, 1, v_zero_303_);
lean_ctor_set(v___x_314_, 2, v___x_313_);
v___x_315_ = l_String_Slice_pos_x3f(v___x_314_, v_n_307_);
lean_dec_ref_known(v___x_314_, 3);
if (!lean_is_scalar(v___x_315_))
{
lean_object* v_val_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_324_; 
v_val_317_ = lean_ctor_get(v___x_315_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v___x_315_);
if (v_isSharedCheck_324_ == 0)
{
v___x_319_ = v___x_315_;
v_isShared_320_ = v_isSharedCheck_324_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_val_317_);
lean_dec(v___x_315_);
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
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_val_317_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
else
{
lean_object* v___x_316_; 
v___x_316_ = lean_box(0);
return v___x_316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go(lean_object* v_s_325_, lean_object* v_p_326_, lean_object* v_i_327_, lean_object* v_h_328_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___redArg(v_s_325_, v_p_326_, v_i_327_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii(lean_object* v_s_330_, lean_object* v_p_331_){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_string_utf8_byte_size(v_s_330_);
v___x_333_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___redArg(v_s_330_, v_p_331_, v___x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0___redArg(lean_object* v_s_334_, lean_object* v_i_335_){
_start:
{
lean_object* v_zero_336_; uint8_t v_isZero_337_; 
v_zero_336_ = lean_unsigned_to_nat(0u);
v_isZero_337_ = lean_nat_dec_eq(v_i_335_, v_zero_336_);
if (v_isZero_337_ == 1)
{
lean_object* v___x_338_; 
lean_dec(v_i_335_);
lean_dec_ref(v_s_334_);
v___x_338_ = lean_box(0);
return v___x_338_;
}
else
{
lean_object* v_one_339_; lean_object* v_n_340_; uint8_t v___x_354_; uint8_t v___x_355_; uint8_t v___x_356_; 
v_one_339_ = lean_unsigned_to_nat(1u);
v_n_340_ = lean_nat_sub(v_i_335_, v_one_339_);
lean_dec(v_i_335_);
lean_inc(v_n_340_);
v___x_354_ = lean_string_get_byte_fast(v_s_334_, v_n_340_);
v___x_355_ = 47;
v___x_356_ = lean_uint8_dec_eq(v___x_354_, v___x_355_);
if (v___x_356_ == 0)
{
uint8_t v___x_357_; 
v___x_357_ = l_System_Platform_isWindows;
if (v___x_357_ == 0)
{
v_i_335_ = v_n_340_;
goto _start;
}
else
{
uint8_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = 92;
v___x_360_ = lean_uint8_dec_eq(v___x_354_, v___x_359_);
if (v___x_360_ == 0)
{
v_i_335_ = v_n_340_;
goto _start;
}
else
{
goto v___jp_341_;
}
}
}
else
{
goto v___jp_341_;
}
v___jp_341_:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_342_ = lean_string_utf8_byte_size(v_s_334_);
v___x_343_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_343_, 0, v_s_334_);
lean_ctor_set(v___x_343_, 1, v_zero_336_);
lean_ctor_set(v___x_343_, 2, v___x_342_);
v___x_344_ = l_String_Slice_pos_x3f(v___x_343_, v_n_340_);
lean_dec_ref_known(v___x_343_, 3);
if (!lean_is_scalar(v___x_344_))
{
lean_object* v_val_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
v_val_346_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_344_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_val_346_);
lean_dec(v___x_344_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_val_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
else
{
lean_object* v___x_345_; 
v___x_345_ = lean_box(0);
return v___x_345_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(lean_object* v_p_362_){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_string_utf8_byte_size(v_p_362_);
v___x_364_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0___redArg(v_p_362_, v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0(lean_object* v_s_365_, lean_object* v_i_366_, lean_object* v_h_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0___redArg(v_s_365_, v_i_366_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_afterRootDirectory(lean_object* v_p_369_){
_start:
{
lean_object* v___x_370_; uint32_t v___y_372_; lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v_decide_386_; 
v___x_370_ = l_System_FilePath_pathSeparators;
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_385_ = lean_string_utf8_byte_size(v_p_369_);
v_decide_386_ = lean_nat_dec_eq(v___x_384_, v___x_385_);
if (v_decide_386_ == 0)
{
uint32_t v___x_387_; 
v___x_387_ = lean_string_utf8_get_fast(v_p_369_, v___x_384_);
v___y_372_ = v___x_387_;
goto v___jp_371_;
}
else
{
uint32_t v___x_388_; 
v___x_388_ = 65;
v___y_372_ = v___x_388_;
goto v___jp_371_;
}
v___jp_371_:
{
uint8_t v___x_373_; 
v___x_373_ = l_List_elem___at___00System_FilePath_normalize_spec__0(v___y_372_, v___x_370_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = lean_unsigned_to_nat(3u);
v___x_376_ = lean_string_utf8_byte_size(v_p_369_);
v___x_377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_377_, 0, v_p_369_);
lean_ctor_set(v___x_377_, 1, v___x_374_);
lean_ctor_set(v___x_377_, 2, v___x_376_);
v___x_378_ = l_String_Slice_Pos_nextn(v___x_377_, v___x_374_, v___x_375_);
lean_dec_ref_known(v___x_377_, 3);
return v___x_378_;
}
else
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_379_ = lean_unsigned_to_nat(0u);
v___x_380_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_string_utf8_byte_size(v_p_369_);
v___x_382_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_382_, 0, v_p_369_);
lean_ctor_set(v___x_382_, 1, v___x_379_);
lean_ctor_set(v___x_382_, 2, v___x_381_);
v___x_383_ = l_String_Slice_Pos_nextn(v___x_382_, v___x_379_, v___x_380_);
lean_dec_ref_known(v___x_382_, 3);
return v___x_383_;
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_parent(lean_object* v_p_389_){
_start:
{
lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v_lastSep_400_; lean_object* v___y_402_; 
lean_inc_ref(v_p_389_);
v_lastSep_400_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(v_p_389_);
if (!lean_is_scalar(v_lastSep_400_))
{
lean_object* v_val_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v_val_423_ = lean_ctor_get(v_lastSep_400_, 0);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_string_utf8_extract_fast(v_p_389_, v___x_424_, v_val_423_);
v___x_426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
v___y_402_ = v___x_426_;
goto v___jp_401_;
}
else
{
lean_object* v___x_422_; 
v___x_422_ = lean_box(0);
v___y_402_ = v___x_422_;
goto v___jp_401_;
}
v___jp_390_:
{
lean_object* v___x_395_; uint8_t v___x_396_; 
lean_inc(v___y_392_);
v___x_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_395_, 0, v___y_392_);
v___x_396_ = l_Option_instDecidableEq___redArg(v___y_393_, v___y_394_, v___x_395_);
if (v___x_396_ == 0)
{
lean_dec(v___y_392_);
lean_dec_ref(v_p_389_);
return v___y_391_;
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
lean_dec(v___y_391_);
v___x_397_ = lean_unsigned_to_nat(0u);
v___x_398_ = lean_string_utf8_extract_fast(v_p_389_, v___x_397_, v___y_392_);
lean_dec(v___y_392_);
lean_dec_ref(v_p_389_);
v___x_399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
return v___x_399_;
}
}
v___jp_401_:
{
uint8_t v___x_403_; 
lean_inc_ref(v_p_389_);
v___x_403_ = l_System_FilePath_isAbsolute(v_p_389_);
if (v___x_403_ == 0)
{
lean_dec(v_lastSep_400_);
lean_dec_ref(v_p_389_);
return v___y_402_;
}
else
{
lean_object* v_afterRootDirectory_404_; lean_object* v___x_405_; uint8_t v_decide_406_; 
lean_inc_ref(v_p_389_);
v_afterRootDirectory_404_ = l___private_Init_System_FilePath_0__System_FilePath_afterRootDirectory(v_p_389_);
v___x_405_ = lean_string_utf8_byte_size(v_p_389_);
v_decide_406_ = lean_nat_dec_eq(v_afterRootDirectory_404_, v___x_405_);
if (v_decide_406_ == 0)
{
lean_object* v___x_407_; 
lean_inc_ref(v_p_389_);
v___x_407_ = lean_alloc_closure((void*)(l_String_instDecidableEqPos___boxed), 3, 1);
lean_closure_set(v___x_407_, 0, v_p_389_);
if (!lean_is_scalar(v_lastSep_400_))
{
lean_object* v_val_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v_val_408_ = lean_ctor_get(v_lastSep_400_, 0);
lean_inc(v_val_408_);
lean_dec_ref_known(v_lastSep_400_, 1);
v___x_409_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_p_389_);
v___x_410_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_410_, 0, v_p_389_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
lean_ctor_set(v___x_410_, 2, v___x_405_);
v___x_411_ = l_String_Slice_Pos_next_x3f(v___x_410_, v_val_408_);
lean_dec(v_val_408_);
lean_dec_ref_known(v___x_410_, 3);
if (!lean_is_scalar(v___x_411_))
{
lean_object* v_val_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_420_; 
v_val_413_ = lean_ctor_get(v___x_411_, 0);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_420_ == 0)
{
v___x_415_ = v___x_411_;
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_val_413_);
lean_dec(v___x_411_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_val_413_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
v___y_391_ = v___y_402_;
v___y_392_ = v_afterRootDirectory_404_;
v___y_393_ = v___x_407_;
v___y_394_ = v___x_418_;
goto v___jp_390_;
}
}
}
else
{
lean_object* v___x_412_; 
v___x_412_ = lean_box(0);
v___y_391_ = v___y_402_;
v___y_392_ = v_afterRootDirectory_404_;
v___y_393_ = v___x_407_;
v___y_394_ = v___x_412_;
goto v___jp_390_;
}
}
else
{
v___y_391_ = v___y_402_;
v___y_392_ = v_afterRootDirectory_404_;
v___y_393_ = v___x_407_;
v___y_394_ = v_lastSep_400_;
goto v___jp_390_;
}
}
else
{
lean_object* v___x_421_; 
lean_dec(v_afterRootDirectory_404_);
lean_dec(v___y_402_);
lean_dec(v_lastSep_400_);
lean_dec_ref(v_p_389_);
v___x_421_ = lean_box(0);
return v___x_421_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_fileName(lean_object* v_p_429_){
_start:
{
lean_object* v___y_431_; lean_object* v___x_443_; 
lean_inc_ref(v_p_429_);
v___x_443_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(v_p_429_);
if (!lean_is_scalar(v___x_443_))
{
lean_object* v_val_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v_val_444_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_val_444_);
lean_dec_ref_known(v___x_443_, 1);
v___x_445_ = lean_unsigned_to_nat(0u);
v___x_446_ = lean_string_utf8_byte_size(v_p_429_);
lean_inc_ref(v_p_429_);
v___x_447_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_447_, 0, v_p_429_);
lean_ctor_set(v___x_447_, 1, v___x_445_);
lean_ctor_set(v___x_447_, 2, v___x_446_);
v___x_448_ = l_String_Slice_Pos_next_x21(v___x_447_, v_val_444_);
lean_dec(v_val_444_);
lean_dec_ref_known(v___x_447_, 3);
v___x_449_ = lean_string_utf8_extract_fast(v_p_429_, v___x_448_, v___x_446_);
lean_dec(v___x_448_);
lean_dec_ref(v_p_429_);
v___y_431_ = v___x_449_;
goto v___jp_430_;
}
else
{
v___y_431_ = v_p_429_;
goto v___jp_430_;
}
v___jp_430_:
{
lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_432_ = lean_string_utf8_byte_size(v___y_431_);
v___x_433_ = lean_unsigned_to_nat(0u);
v___x_434_ = lean_nat_dec_eq(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_435_ = ((lean_object*)(l_System_FilePath_fileName___closed__0));
v___x_436_ = lean_string_dec_eq(v___y_431_, v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; uint8_t v___x_438_; 
v___x_437_ = ((lean_object*)(l_System_FilePath_fileName___closed__1));
v___x_438_ = lean_string_dec_eq(v___y_431_, v___x_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; 
v___x_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_439_, 0, v___y_431_);
return v___x_439_;
}
else
{
lean_object* v___x_440_; 
lean_dec_ref(v___y_431_);
v___x_440_ = lean_box(0);
return v___x_440_;
}
}
else
{
lean_object* v___x_441_; 
lean_dec_ref(v___y_431_);
v___x_441_ = lean_box(0);
return v___x_441_;
}
}
else
{
lean_object* v___x_442_; 
lean_dec_ref(v___y_431_);
v___x_442_ = lean_box(0);
return v___x_442_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0___redArg(lean_object* v_s_450_, lean_object* v_i_451_){
_start:
{
lean_object* v_zero_452_; uint8_t v_isZero_453_; 
v_zero_452_ = lean_unsigned_to_nat(0u);
v_isZero_453_ = lean_nat_dec_eq(v_i_451_, v_zero_452_);
if (v_isZero_453_ == 1)
{
lean_object* v___x_454_; 
lean_dec(v_i_451_);
lean_dec_ref(v_s_450_);
v___x_454_ = lean_box(0);
return v___x_454_;
}
else
{
lean_object* v_one_455_; lean_object* v_n_456_; uint8_t v___x_457_; uint8_t v___x_458_; uint8_t v___x_459_; 
v_one_455_ = lean_unsigned_to_nat(1u);
v_n_456_ = lean_nat_sub(v_i_451_, v_one_455_);
lean_dec(v_i_451_);
lean_inc(v_n_456_);
v___x_457_ = lean_string_get_byte_fast(v_s_450_, v_n_456_);
v___x_458_ = 46;
v___x_459_ = lean_uint8_dec_eq(v___x_457_, v___x_458_);
if (v___x_459_ == 0)
{
v_i_451_ = v_n_456_;
goto _start;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_461_ = lean_string_utf8_byte_size(v_s_450_);
v___x_462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_462_, 0, v_s_450_);
lean_ctor_set(v___x_462_, 1, v_zero_452_);
lean_ctor_set(v___x_462_, 2, v___x_461_);
v___x_463_ = l_String_Slice_pos_x3f(v___x_462_, v_n_456_);
lean_dec_ref_known(v___x_462_, 3);
if (!lean_is_scalar(v___x_463_))
{
lean_object* v_val_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_472_; 
v_val_465_ = lean_ctor_get(v___x_463_, 0);
v_isSharedCheck_472_ = !lean_is_exclusive(v___x_463_);
if (v_isSharedCheck_472_ == 0)
{
v___x_467_ = v___x_463_;
v_isShared_468_ = v_isSharedCheck_472_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_val_465_);
lean_dec(v___x_463_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_472_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_470_; 
if (v_isShared_468_ == 0)
{
v___x_470_ = v___x_467_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_val_465_);
v___x_470_ = v_reuseFailAlloc_471_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
return v___x_470_;
}
}
}
else
{
lean_object* v___x_464_; 
v___x_464_ = lean_box(0);
return v___x_464_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_stem(lean_object* v_fname_473_){
_start:
{
lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_474_ = lean_string_utf8_byte_size(v_fname_473_);
lean_inc_ref(v_fname_473_);
v___x_475_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0___redArg(v_fname_473_, v___x_474_);
if (!lean_is_scalar(v___x_475_))
{
lean_object* v_val_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v_val_476_ = lean_ctor_get(v___x_475_, 0);
lean_inc(v_val_476_);
lean_dec_ref_known(v___x_475_, 1);
v___x_477_ = lean_unsigned_to_nat(0u);
v___x_478_ = lean_nat_dec_eq(v_val_476_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; 
v___x_479_ = lean_string_utf8_extract(v_fname_473_, v___x_477_, v_val_476_);
lean_dec(v_val_476_);
lean_dec_ref(v_fname_473_);
return v___x_479_;
}
else
{
lean_dec(v_val_476_);
return v_fname_473_;
}
}
else
{
return v_fname_473_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0(lean_object* v_s_480_, lean_object* v_i_481_, lean_object* v_h_482_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0___redArg(v_s_480_, v_i_481_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_fileStem(lean_object* v_p_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l_System_FilePath_fileName(v_p_484_);
if (!lean_is_scalar(v___x_485_))
{
lean_object* v_val_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_494_; 
v_val_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_494_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_494_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_494_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_val_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_494_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_490_; lean_object* v___x_492_; 
v___x_490_ = l___private_Init_System_FilePath_0__System_FilePath_stem(v_val_486_);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 0, v___x_490_);
v___x_492_ = v___x_488_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_490_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
return v___x_492_;
}
}
}
else
{
return v___x_485_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_extension(lean_object* v_p_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_System_FilePath_fileName(v_p_495_);
if (!lean_is_scalar(v___x_496_))
{
lean_object* v_val_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v_val_497_ = lean_ctor_get(v___x_496_, 0);
lean_inc_n(v_val_497_, 2);
lean_dec_ref_known(v___x_496_, 1);
v___x_498_ = lean_string_utf8_byte_size(v_val_497_);
v___x_499_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastAscii_go___at___00__private_Init_System_FilePath_0__System_FilePath_stem_spec__0___redArg(v_val_497_, v___x_498_);
if (!lean_is_scalar(v___x_499_))
{
lean_object* v_val_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_514_; 
v_val_501_ = lean_ctor_get(v___x_499_, 0);
v_isSharedCheck_514_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_514_ == 0)
{
v___x_503_ = v___x_499_;
v_isShared_504_ = v_isSharedCheck_514_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_val_501_);
lean_dec(v___x_499_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_514_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_nat_dec_eq(v_val_501_, v___x_505_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
v___x_507_ = lean_unsigned_to_nat(1u);
v___x_508_ = lean_nat_add(v_val_501_, v___x_507_);
lean_dec(v_val_501_);
v___x_509_ = lean_string_utf8_extract(v_val_497_, v___x_508_, v___x_498_);
lean_dec(v___x_508_);
lean_dec(v_val_497_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_509_);
v___x_511_ = v___x_503_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_509_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
else
{
lean_object* v___x_513_; 
lean_del_object(v___x_503_);
lean_dec(v_val_501_);
lean_dec(v_val_497_);
v___x_513_ = lean_box(0);
return v___x_513_;
}
}
}
else
{
lean_object* v___x_500_; 
lean_dec(v_val_497_);
v___x_500_ = lean_box(0);
return v___x_500_;
}
}
else
{
return v___x_496_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_withFileName(lean_object* v_p_515_, lean_object* v_fname_516_){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = l_System_FilePath_parent(v_p_515_);
if (!lean_is_scalar(v___x_517_))
{
lean_object* v_val_518_; lean_object* v___x_519_; 
v_val_518_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_val_518_);
lean_dec_ref_known(v___x_517_, 1);
v___x_519_ = l_System_FilePath_join(v_val_518_, v_fname_516_);
return v___x_519_;
}
else
{
return v_fname_516_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt(lean_object* v_ext_520_, lean_object* v_s_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_522_ = lean_string_utf8_byte_size(v_ext_520_);
v___x_523_ = lean_unsigned_to_nat(0u);
v___x_524_ = lean_nat_dec_eq(v___x_522_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_525_ = ((lean_object*)(l_System_FilePath_fileName___closed__0));
v___x_526_ = lean_string_append(v_s_521_, v___x_525_);
v___x_527_ = lean_string_append(v___x_526_, v_ext_520_);
return v___x_527_;
}
else
{
return v_s_521_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt___boxed(lean_object* v_ext_528_, lean_object* v_s_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt(v_ext_528_, v_s_529_);
lean_dec_ref(v_ext_528_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension(lean_object* v_p_531_, lean_object* v_ext_532_, uint8_t v_replace_533_){
_start:
{
lean_object* v___y_535_; lean_object* v___x_538_; 
lean_inc_ref(v_p_531_);
v___x_538_ = l_System_FilePath_fileName(v_p_531_);
if (!lean_is_scalar(v___x_538_))
{
lean_object* v_val_539_; lean_object* v___y_541_; 
v_val_539_ = lean_ctor_get(v___x_538_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v___x_538_, 1);
if (v_replace_533_ == 0)
{
lean_inc(v_val_539_);
v___y_541_ = v_val_539_;
goto v___jp_540_;
}
else
{
lean_object* v___x_555_; 
lean_inc(v_val_539_);
v___x_555_ = l___private_Init_System_FilePath_0__System_FilePath_stem(v_val_539_);
v___y_541_ = v___x_555_;
goto v___jp_540_;
}
v___jp_540_:
{
uint8_t v___x_542_; 
v___x_542_ = l_System_Platform_isWindows;
if (v___x_542_ == 0)
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v_dirSize_545_; lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_543_ = lean_string_utf8_byte_size(v_p_531_);
v___x_544_ = lean_string_utf8_byte_size(v_val_539_);
lean_dec(v_val_539_);
v_dirSize_545_ = lean_nat_sub(v___x_543_, v___x_544_);
v___x_546_ = lean_unsigned_to_nat(1u);
v___x_547_ = lean_nat_dec_eq(v_dirSize_545_, v___x_546_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; uint8_t v___x_549_; 
v___x_548_ = lean_string_utf8_byte_size(v___y_541_);
lean_dec_ref(v___y_541_);
v___x_549_ = lean_nat_dec_eq(v___x_548_, v___x_544_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = lean_nat_add(v_dirSize_545_, v___x_548_);
lean_dec(v_dirSize_545_);
v___x_552_ = lean_string_utf8_extract(v_p_531_, v___x_550_, v___x_551_);
lean_dec(v___x_551_);
lean_dec_ref(v_p_531_);
v___x_553_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt(v_ext_532_, v___x_552_);
return v___x_553_;
}
else
{
lean_object* v___x_554_; 
lean_dec(v_dirSize_545_);
v___x_554_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt(v_ext_532_, v_p_531_);
return v___x_554_;
}
}
else
{
lean_dec(v_dirSize_545_);
v___y_535_ = v___y_541_;
goto v___jp_534_;
}
}
else
{
lean_dec(v_val_539_);
v___y_535_ = v___y_541_;
goto v___jp_534_;
}
}
}
else
{
return v_p_531_;
}
v___jp_534_:
{
lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_536_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension_appendExt(v_ext_532_, v___y_535_);
v___x_537_ = l_System_FilePath_withFileName(v_p_531_, v___x_536_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_setExtension___boxed(lean_object* v_p_556_, lean_object* v_ext_557_, lean_object* v_replace_558_){
_start:
{
uint8_t v_replace_boxed_559_; lean_object* v_res_560_; 
v_replace_boxed_559_ = lean_unbox(v_replace_558_);
v_res_560_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension(v_p_556_, v_ext_557_, v_replace_boxed_559_);
lean_dec_ref(v_ext_557_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_addExtension(lean_object* v_p_561_, lean_object* v_ext_562_){
_start:
{
uint8_t v___x_563_; lean_object* v___x_564_; 
v___x_563_ = 0;
v___x_564_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension(v_p_561_, v_ext_562_, v___x_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_addExtension___boxed(lean_object* v_p_565_, lean_object* v_ext_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l_System_FilePath_addExtension(v_p_565_, v_ext_566_);
lean_dec_ref(v_ext_566_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_withExtension(lean_object* v_p_568_, lean_object* v_ext_569_){
_start:
{
uint8_t v___x_570_; lean_object* v___x_571_; 
v___x_570_ = 1;
v___x_571_ = l___private_Init_System_FilePath_0__System_FilePath_setExtension(v_p_568_, v_ext_569_, v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_withExtension___boxed(lean_object* v_p_572_, lean_object* v_ext_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_System_FilePath_withExtension(v_p_572_, v_ext_573_);
lean_dec_ref(v_ext_573_);
return v_res_574_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_575_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_576_ = lean_string_utf8_byte_size(v___x_575_);
return v___x_576_;
}
}
static uint8_t _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_577_ = lean_unsigned_to_nat(0u);
v___x_578_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0);
v___x_579_ = lean_nat_dec_eq(v___x_578_, v___x_577_);
return v___x_579_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_580_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0);
v___x_581_ = lean_unsigned_to_nat(0u);
v___x_582_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_583_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_583_, 0, v___x_582_);
lean_ctor_set(v___x_583_, 1, v___x_581_);
lean_ctor_set(v___x_583_, 2, v___x_580_);
return v___x_583_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2);
v___x_585_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_584_);
return v___x_585_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_587_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3);
v___x_588_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2);
v___x_589_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_589_, 0, v___x_588_);
lean_ctor_set(v___x_589_, 1, v___x_587_);
lean_ctor_set(v___x_589_, 2, v___x_586_);
lean_ctor_set(v___x_589_, 3, v___x_586_);
return v___x_589_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_590_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4);
v___x_591_ = lean_unsigned_to_nat(0u);
v___x_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
lean_ctor_set(v___x_592_, 1, v___x_590_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg(){
_start:
{
uint8_t v___x_599_; 
v___x_599_ = lean_uint8_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; 
v___x_600_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5);
return v___x_600_;
}
else
{
lean_object* v___x_601_; 
v___x_601_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__7));
return v___x_601_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___boxed(lean_object* v___dummy_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg();
return v_res_603_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0(void){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg();
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0(lean_object* v_s_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___boxed(lean_object* v_s_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0(v_s_607_);
lean_dec_ref(v_s_607_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(lean_object* v___x_609_, lean_object* v___x_610_, lean_object* v___x_611_, lean_object* v_a_612_, lean_object* v_b_613_){
_start:
{
lean_object* v_it_615_; lean_object* v_startInclusive_616_; lean_object* v_endExclusive_617_; 
if (!lean_is_scalar(v_a_612_))
{
lean_object* v_currPos_622_; lean_object* v_searcher_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_727_; 
v_currPos_622_ = lean_ctor_get(v_a_612_, 0);
v_searcher_623_ = lean_ctor_get(v_a_612_, 1);
v_isSharedCheck_727_ = !lean_is_exclusive(v_a_612_);
if (v_isSharedCheck_727_ == 0)
{
v___x_625_ = v_a_612_;
v_isShared_626_ = v_isSharedCheck_727_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_searcher_623_);
lean_inc(v_currPos_622_);
lean_dec(v_a_612_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_727_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v_it_628_; lean_object* v_it_634_; lean_object* v_startPos_635_; lean_object* v_endPos_636_; 
switch(lean_obj_tag(v_searcher_623_))
{
case 0:
{
lean_object* v_pos_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_661_; 
lean_del_object(v___x_625_);
v_pos_649_ = lean_ctor_get(v_searcher_623_, 0);
v_isSharedCheck_661_ = !lean_is_exclusive(v_searcher_623_);
if (v_isSharedCheck_661_ == 0)
{
v___x_651_ = v_searcher_623_;
v_isShared_652_ = v_isSharedCheck_661_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_pos_649_);
lean_dec(v_searcher_623_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_661_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v_startInclusive_653_; lean_object* v_endExclusive_654_; lean_object* v___x_655_; uint8_t v_decide_656_; 
v_startInclusive_653_ = lean_ctor_get(v___x_610_, 1);
v_endExclusive_654_ = lean_ctor_get(v___x_610_, 2);
v___x_655_ = lean_nat_sub(v_endExclusive_654_, v_startInclusive_653_);
v_decide_656_ = lean_nat_dec_eq(v_pos_649_, v___x_655_);
lean_dec(v___x_655_);
if (v_decide_656_ == 0)
{
lean_object* v___x_658_; 
lean_inc(v_pos_649_);
if (v_isShared_652_ == 0)
{
lean_ctor_set_tag(v___x_651_, 1);
v___x_658_ = v___x_651_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_pos_649_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_inc(v_pos_649_);
v_it_634_ = v___x_658_;
v_startPos_635_ = v_pos_649_;
v_endPos_636_ = v_pos_649_;
goto v___jp_633_;
}
}
else
{
lean_object* v___x_660_; 
lean_del_object(v___x_651_);
v___x_660_ = lean_box(3);
lean_inc(v_pos_649_);
v_it_634_ = v___x_660_;
v_startPos_635_ = v_pos_649_;
v_endPos_636_ = v_pos_649_;
goto v___jp_633_;
}
}
}
case 1:
{
lean_object* v_pos_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_670_; 
v_pos_662_ = lean_ctor_get(v_searcher_623_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v_searcher_623_);
if (v_isSharedCheck_670_ == 0)
{
v___x_664_ = v_searcher_623_;
v_isShared_665_ = v_isSharedCheck_670_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_pos_662_);
lean_dec(v_searcher_623_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_670_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_string_utf8_next_fast(v___x_609_, v_pos_662_);
lean_dec(v_pos_662_);
if (v_isShared_665_ == 0)
{
lean_ctor_set_tag(v___x_664_, 0);
lean_ctor_set(v___x_664_, 0, v___x_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_666_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
v_it_628_ = v___x_668_;
goto v___jp_627_;
}
}
}
case 2:
{
lean_object* v_needle_671_; lean_object* v_table_672_; lean_object* v_stackPos_673_; lean_object* v_needlePos_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_726_; 
v_needle_671_ = lean_ctor_get(v_searcher_623_, 0);
v_table_672_ = lean_ctor_get(v_searcher_623_, 1);
v_stackPos_673_ = lean_ctor_get(v_searcher_623_, 2);
v_needlePos_674_ = lean_ctor_get(v_searcher_623_, 3);
v_isSharedCheck_726_ = !lean_is_exclusive(v_searcher_623_);
if (v_isSharedCheck_726_ == 0)
{
v___x_676_ = v_searcher_623_;
v_isShared_677_ = v_isSharedCheck_726_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_needlePos_674_);
lean_inc(v_stackPos_673_);
lean_inc(v_table_672_);
lean_inc(v_needle_671_);
lean_dec(v_searcher_623_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_726_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v_str_678_; lean_object* v_startInclusive_679_; lean_object* v_endExclusive_680_; lean_object* v_basePos_681_; lean_object* v___x_682_; lean_object* v___x_683_; uint8_t v___x_684_; 
v_str_678_ = lean_ctor_get(v_needle_671_, 0);
v_startInclusive_679_ = lean_ctor_get(v_needle_671_, 1);
v_endExclusive_680_ = lean_ctor_get(v_needle_671_, 2);
v_basePos_681_ = lean_nat_sub(v_stackPos_673_, v_needlePos_674_);
v___x_682_ = lean_nat_sub(v_endExclusive_680_, v_startInclusive_679_);
v___x_683_ = lean_nat_add(v_basePos_681_, v___x_682_);
v___x_684_ = lean_nat_dec_le(v___x_683_, v___x_611_);
lean_dec(v___x_683_);
if (v___x_684_ == 0)
{
uint8_t v___x_685_; 
lean_dec(v___x_682_);
lean_del_object(v___x_676_);
lean_dec(v_needlePos_674_);
lean_dec(v_stackPos_673_);
lean_dec_ref(v_table_672_);
lean_dec_ref(v_needle_671_);
v___x_685_ = lean_nat_dec_lt(v_basePos_681_, v___x_611_);
lean_dec(v_basePos_681_);
if (v___x_685_ == 0)
{
lean_del_object(v___x_625_);
goto v___jp_647_;
}
else
{
lean_object* v___x_686_; 
v___x_686_ = lean_box(3);
v_it_628_ = v___x_686_;
goto v___jp_627_;
}
}
else
{
uint8_t v_stackByte_687_; lean_object* v___x_688_; uint8_t v_patByte_689_; uint8_t v___x_690_; 
lean_dec(v_basePos_681_);
lean_inc(v_stackPos_673_);
v_stackByte_687_ = lean_string_get_byte_fast(v___x_609_, v_stackPos_673_);
v___x_688_ = lean_nat_add(v_startInclusive_679_, v_needlePos_674_);
v_patByte_689_ = lean_string_get_byte_fast(v_str_678_, v___x_688_);
v___x_690_ = lean_uint8_dec_eq(v_stackByte_687_, v_patByte_689_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; uint8_t v_decide_692_; 
lean_dec(v___x_682_);
v___x_691_ = lean_unsigned_to_nat(0u);
v_decide_692_ = lean_nat_dec_eq(v_needlePos_674_, v___x_691_);
if (v_decide_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v_newNeedlePos_695_; uint8_t v___x_696_; 
v___x_693_ = lean_unsigned_to_nat(1u);
v___x_694_ = lean_nat_sub(v_needlePos_674_, v___x_693_);
lean_dec(v_needlePos_674_);
v_newNeedlePos_695_ = lean_array_fget_borrowed(v_table_672_, v___x_694_);
lean_dec(v___x_694_);
v___x_696_ = lean_nat_dec_eq(v_newNeedlePos_695_, v___x_691_);
if (v___x_696_ == 0)
{
lean_object* v___x_698_; 
lean_inc(v_newNeedlePos_695_);
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 3, v_newNeedlePos_695_);
v___x_698_ = v___x_676_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_needle_671_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_table_672_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_stackPos_673_);
lean_ctor_set(v_reuseFailAlloc_699_, 3, v_newNeedlePos_695_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
v_it_628_ = v___x_698_;
goto v___jp_627_;
}
}
else
{
lean_object* v_nextStackPos_700_; lean_object* v___x_702_; 
v_nextStackPos_700_ = l_String_Slice_posGE___redArg(v___x_610_, v_stackPos_673_);
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 3, v___x_691_);
lean_ctor_set(v___x_676_, 2, v_nextStackPos_700_);
v___x_702_ = v___x_676_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_needle_671_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_table_672_);
lean_ctor_set(v_reuseFailAlloc_703_, 2, v_nextStackPos_700_);
lean_ctor_set(v_reuseFailAlloc_703_, 3, v___x_691_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
v_it_628_ = v___x_702_;
goto v___jp_627_;
}
}
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v_nextStackPos_706_; lean_object* v___x_708_; 
lean_dec(v_needlePos_674_);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_add(v_stackPos_673_, v___x_704_);
lean_dec(v_stackPos_673_);
v_nextStackPos_706_ = l_String_Slice_posGE___redArg(v___x_610_, v___x_705_);
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 3, v___x_691_);
lean_ctor_set(v___x_676_, 2, v_nextStackPos_706_);
v___x_708_ = v___x_676_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_needle_671_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_table_672_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_nextStackPos_706_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v___x_691_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
v_it_628_ = v___x_708_;
goto v___jp_627_;
}
}
}
else
{
lean_object* v___x_710_; lean_object* v_nextStackPos_711_; lean_object* v_nextNeedlePos_712_; uint8_t v_decide_713_; 
lean_del_object(v___x_625_);
v___x_710_ = lean_unsigned_to_nat(1u);
v_nextStackPos_711_ = lean_nat_add(v_stackPos_673_, v___x_710_);
lean_dec(v_stackPos_673_);
v_nextNeedlePos_712_ = lean_nat_add(v_needlePos_674_, v___x_710_);
lean_dec(v_needlePos_674_);
v_decide_713_ = lean_nat_dec_eq(v_nextNeedlePos_712_, v___x_682_);
lean_dec(v___x_682_);
if (v_decide_713_ == 0)
{
lean_object* v___x_715_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 3, v_nextNeedlePos_712_);
lean_ctor_set(v___x_676_, 2, v_nextStackPos_711_);
v___x_715_ = v___x_676_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_needle_671_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_table_672_);
lean_ctor_set(v_reuseFailAlloc_718_, 2, v_nextStackPos_711_);
lean_ctor_set(v_reuseFailAlloc_718_, 3, v_nextNeedlePos_712_);
v___x_715_ = v_reuseFailAlloc_718_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
lean_object* v___x_716_; 
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v_currPos_622_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
v_a_612_ = v___x_716_;
goto _start;
}
}
else
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_724_; 
v___x_719_ = lean_nat_sub(v_nextStackPos_711_, v_nextNeedlePos_712_);
lean_dec(v_nextNeedlePos_712_);
v___x_720_ = l_String_Slice_pos_x21(v___x_610_, v___x_719_);
lean_dec(v___x_719_);
v___x_721_ = l_String_Slice_pos_x21(v___x_610_, v_nextStackPos_711_);
v___x_722_ = lean_unsigned_to_nat(0u);
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 3, v___x_722_);
lean_ctor_set(v___x_676_, 2, v_nextStackPos_711_);
v___x_724_ = v___x_676_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v_needle_671_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v_table_672_);
lean_ctor_set(v_reuseFailAlloc_725_, 2, v_nextStackPos_711_);
lean_ctor_set(v_reuseFailAlloc_725_, 3, v___x_722_);
v___x_724_ = v_reuseFailAlloc_725_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
v_it_634_ = v___x_724_;
v_startPos_635_ = v___x_720_;
v_endPos_636_ = v___x_721_;
goto v___jp_633_;
}
}
}
}
}
}
case 3:
{
lean_del_object(v___x_625_);
goto v___jp_647_;
}
default: LEAN_UNREACHABLE();
}
v___jp_627_:
{
lean_object* v___x_630_; 
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 1, v_it_628_);
v___x_630_ = v___x_625_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_currPos_622_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_it_628_);
v___x_630_ = v_reuseFailAlloc_632_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
v_a_612_ = v___x_630_;
goto _start;
}
}
v___jp_633_:
{
lean_object* v_slice_637_; lean_object* v_startInclusive_638_; lean_object* v_endExclusive_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_646_; 
v_slice_637_ = l_String_Slice_subslice_x21(v___x_610_, v_currPos_622_, v_startPos_635_);
v_startInclusive_638_ = lean_ctor_get(v_slice_637_, 0);
v_endExclusive_639_ = lean_ctor_get(v_slice_637_, 1);
v_isSharedCheck_646_ = !lean_is_exclusive(v_slice_637_);
if (v_isSharedCheck_646_ == 0)
{
v___x_641_ = v_slice_637_;
v_isShared_642_ = v_isSharedCheck_646_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_endExclusive_639_);
lean_inc(v_startInclusive_638_);
lean_dec(v_slice_637_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_646_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v_nextIt_644_; 
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 1, v_it_634_);
lean_ctor_set(v___x_641_, 0, v_endPos_636_);
v_nextIt_644_ = v___x_641_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v_endPos_636_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_it_634_);
v_nextIt_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
v_it_615_ = v_nextIt_644_;
v_startInclusive_616_ = v_startInclusive_638_;
v_endExclusive_617_ = v_endExclusive_639_;
goto v___jp_614_;
}
}
}
v___jp_647_:
{
lean_object* v___x_648_; 
v___x_648_ = lean_box(1);
lean_inc(v___x_611_);
v_it_615_ = v___x_648_;
v_startInclusive_616_ = v_currPos_622_;
v_endExclusive_617_ = v___x_611_;
goto v___jp_614_;
}
}
}
else
{
lean_dec(v___x_611_);
lean_dec_ref(v___x_609_);
return v_b_613_;
}
v___jp_614_:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
lean_inc_ref(v___x_609_);
v___x_618_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_618_, 0, v___x_609_);
lean_ctor_set(v___x_618_, 1, v_startInclusive_616_);
lean_ctor_set(v___x_618_, 2, v_endExclusive_617_);
v___x_619_ = l_String_Slice_toString(v___x_618_);
lean_dec_ref_known(v___x_618_, 3);
v___x_620_ = lean_array_push(v_b_613_, v___x_619_);
v_a_612_ = v_it_615_;
v_b_613_ = v___x_620_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg___boxed(lean_object* v___x_728_, lean_object* v___x_729_, lean_object* v___x_730_, lean_object* v_a_731_, lean_object* v_b_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(v___x_728_, v___x_729_, v___x_730_, v_a_731_, v_b_732_);
lean_dec_ref(v___x_729_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_components(lean_object* v_p_736_){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_737_ = l_System_FilePath_normalize(v_p_736_);
v___x_738_ = lean_unsigned_to_nat(0u);
v___x_739_ = lean_string_utf8_byte_size(v___x_737_);
lean_inc_ref(v___x_737_);
v___x_740_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_740_, 0, v___x_737_);
lean_ctor_set(v___x_740_, 1, v___x_738_);
lean_ctor_set(v___x_740_, 2, v___x_739_);
v___x_741_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0);
v___x_742_ = ((lean_object*)(l_System_FilePath_components___closed__0));
v___x_743_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(v___x_737_, v___x_740_, v___x_739_, v___x_741_, v___x_742_);
lean_dec_ref_known(v___x_740_, 3);
v___x_744_ = lean_array_to_list(v___x_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1(lean_object* v___x_745_, lean_object* v___x_746_, lean_object* v___x_747_, lean_object* v_inst_748_, lean_object* v_R_749_, lean_object* v_a_750_, lean_object* v_b_751_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(v___x_745_, v___x_746_, v___x_747_, v_a_750_, v_b_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___boxed(lean_object* v___x_753_, lean_object* v___x_754_, lean_object* v___x_755_, lean_object* v_inst_756_, lean_object* v_R_757_, lean_object* v_a_758_, lean_object* v_b_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1(v___x_753_, v___x_754_, v___x_755_, v_inst_756_, v_R_757_, v_a_758_, v_b_759_);
lean_dec_ref(v___x_754_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l_System_mkFilePath(lean_object* v_parts_761_){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_763_ = l_String_intercalate(v___x_762_, v_parts_761_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_System_instCoeStringFilePath___lam__0(lean_object* v_toString_764_){
_start:
{
lean_inc_ref(v_toString_764_);
return v_toString_764_;
}
}
LEAN_EXPORT lean_object* l_System_instCoeStringFilePath___lam__0___boxed(lean_object* v_toString_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_System_instCoeStringFilePath___lam__0(v_toString_765_);
lean_dec_ref(v_toString_765_);
return v_res_766_;
}
}
static uint32_t _init_l_System_SearchPath_separator(void){
_start:
{
uint8_t v___x_769_; 
v___x_769_ = l_System_Platform_isWindows;
if (v___x_769_ == 0)
{
uint32_t v___x_770_; 
v___x_770_ = 58;
return v___x_770_;
}
else
{
uint32_t v___x_771_; 
v___x_771_ = 59;
return v___x_771_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg(){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___closed__0));
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___boxed(lean_object* v___dummy_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg();
return v_res_777_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0(void){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg();
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0(lean_object* v_s_779_){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___boxed(lean_object* v_s_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0(v_s_781_);
lean_dec_ref(v_s_781_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(lean_object* v_s_783_, lean_object* v___x_784_, lean_object* v___x_785_, lean_object* v_a_786_, lean_object* v_b_787_){
_start:
{
lean_object* v_it_789_; lean_object* v_startInclusive_790_; lean_object* v_endExclusive_791_; 
if (!lean_is_scalar(v_a_786_))
{
lean_object* v_currPos_795_; lean_object* v_searcher_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_819_; 
v_currPos_795_ = lean_ctor_get(v_a_786_, 0);
v_searcher_796_ = lean_ctor_get(v_a_786_, 1);
v_isSharedCheck_819_ = !lean_is_exclusive(v_a_786_);
if (v_isSharedCheck_819_ == 0)
{
v___x_798_ = v_a_786_;
v_isShared_799_ = v_isSharedCheck_819_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_searcher_796_);
lean_inc(v_currPos_795_);
lean_dec(v_a_786_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_819_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
uint8_t v_decide_800_; 
v_decide_800_ = lean_nat_dec_eq(v_searcher_796_, v___x_785_);
if (v_decide_800_ == 0)
{
uint32_t v___x_801_; uint32_t v___x_802_; uint8_t v___x_803_; 
v___x_801_ = l_System_SearchPath_separator;
v___x_802_ = lean_string_utf8_get_fast(v_s_783_, v_searcher_796_);
v___x_803_ = lean_uint32_dec_eq(v___x_802_, v___x_801_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; lean_object* v___x_806_; 
v___x_804_ = lean_string_utf8_next_fast(v_s_783_, v_searcher_796_);
lean_dec(v_searcher_796_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 1, v___x_804_);
v___x_806_ = v___x_798_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_currPos_795_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v___x_804_);
v___x_806_ = v_reuseFailAlloc_808_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
v_a_786_ = v___x_806_;
goto _start;
}
}
else
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v_slice_812_; lean_object* v_nextIt_814_; 
v___x_809_ = lean_string_utf8_next_fast(v_s_783_, v_searcher_796_);
v___x_810_ = lean_nat_sub(v___x_809_, v_searcher_796_);
v___x_811_ = lean_nat_add(v_searcher_796_, v___x_810_);
lean_dec(v___x_810_);
v_slice_812_ = l_String_Slice_subslice_x21(v___x_784_, v_currPos_795_, v_searcher_796_);
lean_inc(v___x_811_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 1, v___x_811_);
lean_ctor_set(v___x_798_, 0, v___x_811_);
v_nextIt_814_ = v___x_798_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v___x_811_);
v_nextIt_814_ = v_reuseFailAlloc_817_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_object* v_startInclusive_815_; lean_object* v_endExclusive_816_; 
v_startInclusive_815_ = lean_ctor_get(v_slice_812_, 0);
lean_inc(v_startInclusive_815_);
v_endExclusive_816_ = lean_ctor_get(v_slice_812_, 1);
lean_inc(v_endExclusive_816_);
lean_dec_ref(v_slice_812_);
v_it_789_ = v_nextIt_814_;
v_startInclusive_790_ = v_startInclusive_815_;
v_endExclusive_791_ = v_endExclusive_816_;
goto v___jp_788_;
}
}
}
else
{
lean_object* v___x_818_; 
lean_del_object(v___x_798_);
lean_dec(v_searcher_796_);
v___x_818_ = lean_box(1);
lean_inc(v___x_785_);
v_it_789_ = v___x_818_;
v_startInclusive_790_ = v_currPos_795_;
v_endExclusive_791_ = v___x_785_;
goto v___jp_788_;
}
}
}
else
{
lean_dec(v___x_785_);
return v_b_787_;
}
v___jp_788_:
{
lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_792_ = lean_string_utf8_extract_fast(v_s_783_, v_startInclusive_790_, v_endExclusive_791_);
lean_dec(v_endExclusive_791_);
lean_dec(v_startInclusive_790_);
v___x_793_ = lean_array_push(v_b_787_, v___x_792_);
v_a_786_ = v_it_789_;
v_b_787_ = v___x_793_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg___boxed(lean_object* v_s_820_, lean_object* v___x_821_, lean_object* v___x_822_, lean_object* v_a_823_, lean_object* v_b_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(v_s_820_, v___x_821_, v___x_822_, v_a_823_, v_b_824_);
lean_dec_ref(v___x_821_);
lean_dec_ref(v_s_820_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_System_SearchPath_parse(lean_object* v_s_826_){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_827_ = lean_unsigned_to_nat(0u);
v___x_828_ = lean_string_utf8_byte_size(v_s_826_);
lean_inc_ref(v_s_826_);
v___x_829_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_829_, 0, v_s_826_);
lean_ctor_set(v___x_829_, 1, v___x_827_);
lean_ctor_set(v___x_829_, 2, v___x_828_);
v___x_830_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0);
v___x_831_ = ((lean_object*)(l_System_FilePath_components___closed__0));
v___x_832_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(v_s_826_, v___x_829_, v___x_828_, v___x_830_, v___x_831_);
lean_dec_ref_known(v___x_829_, 3);
lean_dec_ref(v_s_826_);
v___x_833_ = lean_array_to_list(v___x_832_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1(lean_object* v_s_834_, lean_object* v___x_835_, lean_object* v___x_836_, lean_object* v_inst_837_, lean_object* v_R_838_, lean_object* v_a_839_, lean_object* v_b_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(v_s_834_, v___x_835_, v___x_836_, v_a_839_, v_b_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___boxed(lean_object* v_s_842_, lean_object* v___x_843_, lean_object* v___x_844_, lean_object* v_inst_845_, lean_object* v_R_846_, lean_object* v_a_847_, lean_object* v_b_848_){
_start:
{
lean_object* v_res_849_; 
v_res_849_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1(v_s_842_, v___x_843_, v___x_844_, v_inst_845_, v_R_846_, v_a_847_, v_b_848_);
lean_dec_ref(v___x_843_);
lean_dec_ref(v_s_842_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00System_SearchPath_toString_spec__0(lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
if (!lean_is_scalar(v_a_850_))
{
lean_object* v_head_853_; lean_object* v_tail_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_862_; 
v_head_853_ = lean_ctor_get(v_a_850_, 0);
v_tail_854_ = lean_ctor_get(v_a_850_, 1);
v_isSharedCheck_862_ = !lean_is_exclusive(v_a_850_);
if (v_isSharedCheck_862_ == 0)
{
v___x_856_ = v_a_850_;
v_isShared_857_ = v_isSharedCheck_862_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_tail_854_);
lean_inc(v_head_853_);
lean_dec(v_a_850_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_862_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___x_859_; 
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 1, v_a_851_);
v___x_859_ = v___x_856_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_head_853_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v_a_851_);
v___x_859_ = v_reuseFailAlloc_861_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
v_a_850_ = v_tail_854_;
v_a_851_ = v___x_859_;
goto _start;
}
}
}
else
{
lean_object* v___x_852_; 
v___x_852_ = l_List_reverse___redArg(v_a_851_);
return v___x_852_;
}
}
}
static lean_object* _init_l_System_SearchPath_toString___closed__0(void){
_start:
{
uint32_t v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_863_ = l_System_SearchPath_separator;
v___x_864_ = ((lean_object*)(l_System_instInhabitedFilePath_default___closed__0));
v___x_865_ = lean_string_push(v___x_864_, v___x_863_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_System_SearchPath_toString(lean_object* v_path_866_){
_start:
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_867_ = lean_obj_once(&l_System_SearchPath_toString___closed__0, &l_System_SearchPath_toString___closed__0_once, _init_l_System_SearchPath_toString___closed__0);
v___x_868_ = lean_box(0);
v___x_869_ = l_List_mapTR_loop___at___00System_SearchPath_toString_spec__0(v_path_866_, v___x_868_);
v___x_870_ = l_String_intercalate(v___x_867_, v___x_869_);
return v___x_870_;
}
}
lean_object* runtime_initialize_Init_Data_String_Modify(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_Take(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Access(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_System_FilePath(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_Take(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_System_FilePath_pathSeparator = _init_l_System_FilePath_pathSeparator();
l_System_FilePath_pathSeparators___closed__0___boxed__const__1 = _init_l_System_FilePath_pathSeparators___closed__0___boxed__const__1();
lean_mark_persistent(l_System_FilePath_pathSeparators___closed__0___boxed__const__1);
l_System_FilePath_pathSeparators___closed__1___boxed__const__1 = _init_l_System_FilePath_pathSeparators___closed__1___boxed__const__1();
lean_mark_persistent(l_System_FilePath_pathSeparators___closed__1___boxed__const__1);
l_System_FilePath_pathSeparators = _init_l_System_FilePath_pathSeparators();
lean_mark_persistent(l_System_FilePath_pathSeparators);
l_System_FilePath_extSeparator = _init_l_System_FilePath_extSeparator();
l_System_FilePath_exeExtension = _init_l_System_FilePath_exeExtension();
lean_mark_persistent(l_System_FilePath_exeExtension);
l_System_FilePath_isAbsolute___closed__0___boxed__const__1 = _init_l_System_FilePath_isAbsolute___closed__0___boxed__const__1();
lean_mark_persistent(l_System_FilePath_isAbsolute___closed__0___boxed__const__1);
l_System_SearchPath_separator = _init_l_System_SearchPath_separator();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_System_FilePath(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Modify(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_Take(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Access(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_System_FilePath(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_Take(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_System_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_System_FilePath(builtin);
}
#ifdef __cplusplus
}
#endif
