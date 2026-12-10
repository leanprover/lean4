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
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_instDecidableEqPos___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_next_x3f(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_afterRootDirectory(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_parent(lean_object*);
static const lean_string_object l_System_FilePath_fileName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_System_FilePath_fileName___closed__0 = (const lean_object*)&l_System_FilePath_fileName___closed__0_value;
static const lean_string_object l_System_FilePath_fileName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ".."};
static const lean_object* l_System_FilePath_fileName___closed__1 = (const lean_object*)&l_System_FilePath_fileName___closed__1_value;
LEAN_EXPORT lean_object* l_System_FilePath_fileName(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_fileStem(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_extension(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_withFileName(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_105_) == 1)
{
lean_object* v_tail_106_; 
v_tail_106_ = lean_ctor_get(v___x_105_, 1);
lean_inc(v_tail_106_);
if (lean_obj_tag(v_tail_106_) == 1)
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
if (lean_obj_tag(v_tail_109_) == 0)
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
else
{
lean_dec(v_tail_109_);
lean_dec(v_head_107_);
return v_p_98_;
}
}
}
else
{
lean_dec(v_tail_106_);
lean_dec_ref_known(v___x_105_, 2);
return v_p_98_;
}
}
else
{
lean_dec(v___x_105_);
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
if (lean_obj_tag(v_x_144_) == 0)
{
uint8_t v___x_145_; 
v___x_145_ = 0;
return v___x_145_;
}
else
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
if (lean_obj_tag(v_x_192_) == 0)
{
if (lean_obj_tag(v_x_193_) == 0)
{
uint8_t v___x_194_; 
v___x_194_ = 1;
return v___x_194_;
}
else
{
uint8_t v___x_195_; 
v___x_195_ = 0;
return v___x_195_;
}
}
else
{
if (lean_obj_tag(v_x_193_) == 0)
{
uint8_t v___x_196_; 
v___x_196_ = 0;
return v___x_196_;
}
else
{
lean_object* v_val_197_; lean_object* v_val_198_; uint32_t v___x_199_; uint32_t v___x_200_; uint8_t v___x_201_; 
v_val_197_ = lean_ctor_get(v_x_192_, 0);
v_val_198_ = lean_ctor_get(v_x_193_, 0);
v___x_199_ = lean_unbox_uint32(v_val_197_);
v___x_200_ = lean_unbox_uint32(v_val_198_);
v___x_201_ = lean_uint32_dec_eq(v___x_199_, v___x_200_);
return v___x_201_;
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
lean_object* v___x_237_; uint32_t v___y_239_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_237_ = l_System_FilePath_pathSeparators;
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_string_utf8_byte_size(v_p_236_);
lean_inc_ref(v_p_236_);
v___x_251_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_251_, 0, v_p_236_);
lean_ctor_set(v___x_251_, 1, v___x_249_);
lean_ctor_set(v___x_251_, 2, v___x_250_);
v___x_252_ = l_String_Slice_Pos_get_x3f(v___x_251_, v___x_249_);
lean_dec_ref_known(v___x_251_, 3);
if (lean_obj_tag(v___x_252_) == 0)
{
uint32_t v___x_253_; 
v___x_253_ = 65;
v___y_239_ = v___x_253_;
goto v___jp_238_;
}
else
{
lean_object* v_val_254_; uint32_t v___x_255_; 
v_val_254_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_val_254_);
lean_dec_ref_known(v___x_252_, 1);
v___x_255_ = lean_unbox_uint32(v_val_254_);
lean_dec(v_val_254_);
v___y_239_ = v___x_255_;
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
LEAN_EXPORT lean_object* l_System_FilePath_isAbsolute___boxed(lean_object* v_p_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = l_System_FilePath_isAbsolute(v_p_256_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0(lean_object* v___x_259_, lean_object* v___x_260_, lean_object* v_n_261_, lean_object* v_it_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(v___x_260_, v___x_259_, v_it_262_, v_n_261_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0___boxed(lean_object* v___x_264_, lean_object* v___x_265_, lean_object* v_n_266_, lean_object* v_it_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0(v___x_264_, v___x_265_, v_n_266_, v_it_267_);
lean_dec_ref(v___x_265_);
lean_dec_ref(v___x_264_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0(lean_object* v___x_269_, lean_object* v___x_270_, lean_object* v_inst_271_, lean_object* v_R_272_, lean_object* v_a_273_, lean_object* v_b_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___redArg(v___x_269_, v___x_270_, v_a_273_, v_b_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0___boxed(lean_object* v___x_276_, lean_object* v___x_277_, lean_object* v_inst_278_, lean_object* v_R_279_, lean_object* v_a_280_, lean_object* v_b_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Std_Iter_atIdxSlow_x3f___at___00System_FilePath_isAbsolute_spec__0_spec__0(v___x_276_, v___x_277_, v_inst_278_, v_R_279_, v_a_280_, v_b_281_);
lean_dec_ref(v___x_277_);
lean_dec_ref(v___x_276_);
return v_res_282_;
}
}
LEAN_EXPORT uint8_t l_System_FilePath_isRelative(lean_object* v_p_283_){
_start:
{
uint8_t v___x_284_; 
v___x_284_ = l_System_FilePath_isAbsolute(v_p_283_);
if (v___x_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = 1;
return v___x_285_;
}
else
{
uint8_t v___x_286_; 
v___x_286_ = 0;
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_isRelative___boxed(lean_object* v_p_287_){
_start:
{
uint8_t v_res_288_; lean_object* v_r_289_; 
v_res_288_ = l_System_FilePath_isRelative(v_p_287_);
v_r_289_ = lean_box(v_res_288_);
return v_r_289_;
}
}
static lean_object* _init_l_System_FilePath_join___closed__0(void){
_start:
{
uint32_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_290_ = l_System_FilePath_pathSeparator;
v___x_291_ = ((lean_object*)(l_System_instInhabitedFilePath_default___closed__0));
v___x_292_ = lean_string_push(v___x_291_, v___x_290_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_join(lean_object* v_p_293_, lean_object* v_sub_294_){
_start:
{
uint8_t v___x_295_; 
lean_inc_ref(v_sub_294_);
v___x_295_ = l_System_FilePath_isAbsolute(v_sub_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_297_ = lean_string_append(v_p_293_, v___x_296_);
v___x_298_ = lean_string_append(v___x_297_, v_sub_294_);
lean_dec_ref(v_sub_294_);
return v___x_298_;
}
else
{
lean_dec_ref(v_p_293_);
return v_sub_294_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg(lean_object* v_s_302_, lean_object* v_a_303_, lean_object* v_b_304_){
_start:
{
lean_object* v___x_305_; uint8_t v_decide_306_; 
v___x_305_ = lean_unsigned_to_nat(0u);
v_decide_306_ = lean_nat_dec_eq(v_a_303_, v___x_305_);
if (v_decide_306_ == 0)
{
lean_object* v_str_307_; lean_object* v_startInclusive_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; uint32_t v___x_317_; uint8_t v___x_318_; 
v_str_307_ = lean_ctor_get(v_s_302_, 0);
v_startInclusive_308_ = lean_ctor_get(v_s_302_, 1);
v___x_309_ = l_System_FilePath_pathSeparators;
v___x_310_ = lean_nat_add(v_startInclusive_308_, v_a_303_);
lean_inc(v___x_310_);
lean_inc(v_startInclusive_308_);
lean_inc_ref(v_str_307_);
v___x_311_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_311_, 0, v_str_307_);
lean_ctor_set(v___x_311_, 1, v_startInclusive_308_);
lean_ctor_set(v___x_311_, 2, v___x_310_);
v___x_312_ = lean_nat_sub(v___x_310_, v_startInclusive_308_);
lean_dec(v___x_310_);
v___x_313_ = lean_unsigned_to_nat(1u);
v___x_314_ = lean_nat_sub(v___x_312_, v___x_313_);
lean_dec(v___x_312_);
v___x_315_ = l_String_Slice_posLE(v___x_311_, v___x_314_);
lean_dec_ref_known(v___x_311_, 3);
v___x_316_ = lean_nat_add(v_startInclusive_308_, v___x_315_);
v___x_317_ = lean_string_utf8_get_fast(v_str_307_, v___x_316_);
lean_dec(v___x_316_);
v___x_318_ = l_List_elem___at___00System_FilePath_normalize_spec__0(v___x_317_, v___x_309_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
lean_dec(v___x_315_);
v___x_319_ = lean_box(0);
v___x_320_ = lean_nat_sub(v_a_303_, v___x_313_);
lean_dec(v_a_303_);
v___x_321_ = l_String_Slice_posLE(v_s_302_, v___x_320_);
v_a_303_ = v___x_321_;
v_b_304_ = v___x_319_;
goto _start;
}
else
{
lean_object* v___x_323_; 
lean_dec(v_a_303_);
v___x_323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_315_);
return v___x_323_;
}
}
else
{
lean_dec(v_a_303_);
lean_inc(v_b_304_);
return v_b_304_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg___boxed(lean_object* v_s_324_, lean_object* v_a_325_, lean_object* v_b_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg(v_s_324_, v_a_325_, v_b_326_);
lean_dec(v_b_326_);
lean_dec_ref(v_s_324_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0(lean_object* v_s_328_){
_start:
{
lean_object* v_startInclusive_329_; lean_object* v_endExclusive_330_; lean_object* v_searcher_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_startInclusive_329_ = lean_ctor_get(v_s_328_, 1);
v_endExclusive_330_ = lean_ctor_get(v_s_328_, 2);
v_searcher_331_ = lean_nat_sub(v_endExclusive_330_, v_startInclusive_329_);
v___x_332_ = lean_box(0);
v___x_333_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg(v_s_328_, v_searcher_331_, v___x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0___boxed(lean_object* v_s_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0(v_s_334_);
lean_dec_ref(v_s_334_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(lean_object* v_p_336_){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_337_ = lean_unsigned_to_nat(0u);
v___x_338_ = lean_string_utf8_byte_size(v_p_336_);
v___x_339_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_339_, 0, v_p_336_);
lean_ctor_set(v___x_339_, 1, v___x_337_);
lean_ctor_set(v___x_339_, 2, v___x_338_);
v___x_340_ = l_String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0(v___x_339_);
lean_dec_ref_known(v___x_339_, 3);
if (lean_obj_tag(v___x_340_) == 0)
{
lean_object* v___x_341_; 
v___x_341_ = lean_box(0);
return v___x_341_;
}
else
{
lean_object* v_val_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_349_; 
v_val_342_ = lean_ctor_get(v___x_340_, 0);
v_isSharedCheck_349_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_349_ == 0)
{
v___x_344_ = v___x_340_;
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_val_342_);
lean_dec(v___x_340_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
if (v_isShared_345_ == 0)
{
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_val_342_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0(lean_object* v_s_350_, lean_object* v_inst_351_, lean_object* v_R_352_, lean_object* v_a_353_, lean_object* v_b_354_, lean_object* v_c_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___redArg(v_s_350_, v_a_353_, v_b_354_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0___boxed(lean_object* v_s_357_, lean_object* v_inst_358_, lean_object* v_R_359_, lean_object* v_a_360_, lean_object* v_b_361_, lean_object* v_c_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00__private_Init_System_FilePath_0__System_FilePath_posOfLastSep_spec__0_spec__0(v_s_357_, v_inst_358_, v_R_359_, v_a_360_, v_b_361_, v_c_362_);
lean_dec(v_b_361_);
lean_dec_ref(v_s_357_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_FilePath_0__System_FilePath_afterRootDirectory(lean_object* v_p_364_){
_start:
{
lean_object* v___x_365_; uint32_t v___y_367_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_365_ = l_System_FilePath_pathSeparators;
v___x_379_ = lean_unsigned_to_nat(0u);
v___x_380_ = lean_string_utf8_byte_size(v_p_364_);
lean_inc_ref(v_p_364_);
v___x_381_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_381_, 0, v_p_364_);
lean_ctor_set(v___x_381_, 1, v___x_379_);
lean_ctor_set(v___x_381_, 2, v___x_380_);
v___x_382_ = l_String_Slice_Pos_get_x3f(v___x_381_, v___x_379_);
lean_dec_ref_known(v___x_381_, 3);
if (lean_obj_tag(v___x_382_) == 0)
{
uint32_t v___x_383_; 
v___x_383_ = 65;
v___y_367_ = v___x_383_;
goto v___jp_366_;
}
else
{
lean_object* v_val_384_; uint32_t v___x_385_; 
v_val_384_ = lean_ctor_get(v___x_382_, 0);
lean_inc(v_val_384_);
lean_dec_ref_known(v___x_382_, 1);
v___x_385_ = lean_unbox_uint32(v_val_384_);
lean_dec(v_val_384_);
v___y_367_ = v___x_385_;
goto v___jp_366_;
}
v___jp_366_:
{
uint8_t v___x_368_; 
v___x_368_ = l_List_elem___at___00System_FilePath_normalize_spec__0(v___y_367_, v___x_365_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_369_ = lean_unsigned_to_nat(0u);
v___x_370_ = lean_unsigned_to_nat(3u);
v___x_371_ = lean_string_utf8_byte_size(v_p_364_);
v___x_372_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_372_, 0, v_p_364_);
lean_ctor_set(v___x_372_, 1, v___x_369_);
lean_ctor_set(v___x_372_, 2, v___x_371_);
v___x_373_ = l_String_Slice_Pos_nextn(v___x_372_, v___x_369_, v___x_370_);
lean_dec_ref_known(v___x_372_, 3);
return v___x_373_;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_string_utf8_byte_size(v_p_364_);
v___x_377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_377_, 0, v_p_364_);
lean_ctor_set(v___x_377_, 1, v___x_374_);
lean_ctor_set(v___x_377_, 2, v___x_376_);
v___x_378_ = l_String_Slice_Pos_nextn(v___x_377_, v___x_374_, v___x_375_);
lean_dec_ref_known(v___x_377_, 3);
return v___x_378_;
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_parent(lean_object* v_p_386_){
_start:
{
lean_object* v___y_388_; lean_object* v___y_389_; lean_object* v___y_390_; lean_object* v___y_391_; lean_object* v___x_397_; lean_object* v___y_399_; 
lean_inc_ref(v_p_386_);
v___x_397_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(v_p_386_);
if (lean_obj_tag(v___x_397_) == 0)
{
lean_object* v___x_419_; 
v___x_419_ = lean_box(0);
v___y_399_ = v___x_419_;
goto v___jp_398_;
}
else
{
lean_object* v_val_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v_val_420_ = lean_ctor_get(v___x_397_, 0);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_string_utf8_extract_fast(v_p_386_, v___x_421_, v_val_420_);
v___x_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
v___y_399_ = v___x_423_;
goto v___jp_398_;
}
v___jp_387_:
{
lean_object* v___x_392_; uint8_t v___x_393_; 
lean_inc(v___y_389_);
v___x_392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_392_, 0, v___y_389_);
v___x_393_ = l_Option_instDecidableEq___redArg(v___y_388_, v___y_391_, v___x_392_);
if (v___x_393_ == 0)
{
lean_dec(v___y_389_);
lean_dec_ref(v_p_386_);
return v___y_390_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
lean_dec(v___y_390_);
v___x_394_ = lean_unsigned_to_nat(0u);
v___x_395_ = lean_string_utf8_extract_fast(v_p_386_, v___x_394_, v___y_389_);
lean_dec(v___y_389_);
lean_dec_ref(v_p_386_);
v___x_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
return v___x_396_;
}
}
v___jp_398_:
{
uint8_t v___x_400_; 
lean_inc_ref(v_p_386_);
v___x_400_ = l_System_FilePath_isAbsolute(v_p_386_);
if (v___x_400_ == 0)
{
lean_dec(v___x_397_);
lean_dec_ref(v_p_386_);
return v___y_399_;
}
else
{
lean_object* v_afterRootDirectory_401_; lean_object* v___x_402_; uint8_t v_decide_403_; 
lean_inc_ref(v_p_386_);
v_afterRootDirectory_401_ = l___private_Init_System_FilePath_0__System_FilePath_afterRootDirectory(v_p_386_);
v___x_402_ = lean_string_utf8_byte_size(v_p_386_);
v_decide_403_ = lean_nat_dec_eq(v_afterRootDirectory_401_, v___x_402_);
if (v_decide_403_ == 0)
{
lean_object* v___x_404_; 
lean_inc_ref(v_p_386_);
v___x_404_ = lean_alloc_closure((void*)(l_String_instDecidableEqPos___boxed), 3, 1);
lean_closure_set(v___x_404_, 0, v_p_386_);
if (lean_obj_tag(v___x_397_) == 0)
{
v___y_388_ = v___x_404_;
v___y_389_ = v_afterRootDirectory_401_;
v___y_390_ = v___y_399_;
v___y_391_ = v___x_397_;
goto v___jp_387_;
}
else
{
lean_object* v_val_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v_val_405_ = lean_ctor_get(v___x_397_, 0);
lean_inc(v_val_405_);
lean_dec_ref_known(v___x_397_, 1);
v___x_406_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_p_386_);
v___x_407_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_407_, 0, v_p_386_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
lean_ctor_set(v___x_407_, 2, v___x_402_);
v___x_408_ = l_String_Slice_Pos_next_x3f(v___x_407_, v_val_405_);
lean_dec(v_val_405_);
lean_dec_ref_known(v___x_407_, 3);
if (lean_obj_tag(v___x_408_) == 0)
{
lean_object* v___x_409_; 
v___x_409_ = lean_box(0);
v___y_388_ = v___x_404_;
v___y_389_ = v_afterRootDirectory_401_;
v___y_390_ = v___y_399_;
v___y_391_ = v___x_409_;
goto v___jp_387_;
}
else
{
lean_object* v_val_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_417_; 
v_val_410_ = lean_ctor_get(v___x_408_, 0);
v_isSharedCheck_417_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_417_ == 0)
{
v___x_412_ = v___x_408_;
v_isShared_413_ = v_isSharedCheck_417_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_val_410_);
lean_dec(v___x_408_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_417_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_415_; 
if (v_isShared_413_ == 0)
{
v___x_415_ = v___x_412_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_val_410_);
v___x_415_ = v_reuseFailAlloc_416_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
v___y_388_ = v___x_404_;
v___y_389_ = v_afterRootDirectory_401_;
v___y_390_ = v___y_399_;
v___y_391_ = v___x_415_;
goto v___jp_387_;
}
}
}
}
}
else
{
lean_object* v___x_418_; 
lean_dec(v_afterRootDirectory_401_);
lean_dec(v___y_399_);
lean_dec(v___x_397_);
lean_dec_ref(v_p_386_);
v___x_418_ = lean_box(0);
return v___x_418_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_fileName(lean_object* v_p_426_){
_start:
{
lean_object* v___y_428_; lean_object* v___x_440_; 
lean_inc_ref(v_p_426_);
v___x_440_ = l___private_Init_System_FilePath_0__System_FilePath_posOfLastSep(v_p_426_);
if (lean_obj_tag(v___x_440_) == 0)
{
v___y_428_ = v_p_426_;
goto v___jp_427_;
}
else
{
lean_object* v_val_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v_val_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_val_441_);
lean_dec_ref_known(v___x_440_, 1);
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = lean_string_utf8_byte_size(v_p_426_);
lean_inc_ref(v_p_426_);
v___x_444_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_444_, 0, v_p_426_);
lean_ctor_set(v___x_444_, 1, v___x_442_);
lean_ctor_set(v___x_444_, 2, v___x_443_);
v___x_445_ = l_String_Slice_Pos_next_x21(v___x_444_, v_val_441_);
lean_dec(v_val_441_);
lean_dec_ref_known(v___x_444_, 3);
v___x_446_ = lean_string_utf8_extract_fast(v_p_426_, v___x_445_, v___x_443_);
lean_dec(v___x_445_);
lean_dec_ref(v_p_426_);
v___y_428_ = v___x_446_;
goto v___jp_427_;
}
v___jp_427_:
{
lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_string_utf8_byte_size(v___y_428_);
v___x_430_ = lean_unsigned_to_nat(0u);
v___x_431_ = lean_nat_dec_eq(v___x_429_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_432_ = ((lean_object*)(l_System_FilePath_fileName___closed__0));
v___x_433_ = lean_string_dec_eq(v___y_428_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_434_ = ((lean_object*)(l_System_FilePath_fileName___closed__1));
v___x_435_ = lean_string_dec_eq(v___y_428_, v___x_434_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; 
v___x_436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_436_, 0, v___y_428_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; 
lean_dec_ref(v___y_428_);
v___x_437_ = lean_box(0);
return v___x_437_;
}
}
else
{
lean_object* v___x_438_; 
lean_dec_ref(v___y_428_);
v___x_438_ = lean_box(0);
return v___x_438_;
}
}
else
{
lean_object* v___x_439_; 
lean_dec_ref(v___y_428_);
v___x_439_ = lean_box(0);
return v___x_439_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg(lean_object* v_s_447_, lean_object* v_a_448_, lean_object* v_b_449_){
_start:
{
lean_object* v___x_450_; uint8_t v_decide_451_; 
v___x_450_ = lean_unsigned_to_nat(0u);
v_decide_451_ = lean_nat_dec_eq(v_a_448_, v___x_450_);
if (v_decide_451_ == 0)
{
lean_object* v_str_452_; lean_object* v_startInclusive_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; uint32_t v___x_461_; uint32_t v___x_462_; uint8_t v___x_463_; 
v_str_452_ = lean_ctor_get(v_s_447_, 0);
v_startInclusive_453_ = lean_ctor_get(v_s_447_, 1);
v___x_454_ = lean_nat_add(v_startInclusive_453_, v_a_448_);
lean_inc(v___x_454_);
lean_inc(v_startInclusive_453_);
lean_inc_ref(v_str_452_);
v___x_455_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_455_, 0, v_str_452_);
lean_ctor_set(v___x_455_, 1, v_startInclusive_453_);
lean_ctor_set(v___x_455_, 2, v___x_454_);
v___x_456_ = lean_nat_sub(v___x_454_, v_startInclusive_453_);
lean_dec(v___x_454_);
v___x_457_ = lean_unsigned_to_nat(1u);
v___x_458_ = lean_nat_sub(v___x_456_, v___x_457_);
lean_dec(v___x_456_);
v___x_459_ = l_String_Slice_posLE(v___x_455_, v___x_458_);
lean_dec_ref_known(v___x_455_, 3);
v___x_460_ = lean_nat_add(v_startInclusive_453_, v___x_459_);
v___x_461_ = lean_string_utf8_get_fast(v_str_452_, v___x_460_);
lean_dec(v___x_460_);
v___x_462_ = 46;
v___x_463_ = lean_uint32_dec_eq(v___x_461_, v___x_462_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
lean_dec(v___x_459_);
v___x_464_ = lean_box(0);
v___x_465_ = lean_nat_sub(v_a_448_, v___x_457_);
lean_dec(v_a_448_);
v___x_466_ = l_String_Slice_posLE(v_s_447_, v___x_465_);
v_a_448_ = v___x_466_;
v_b_449_ = v___x_464_;
goto _start;
}
else
{
lean_object* v___x_468_; 
lean_dec(v_a_448_);
v___x_468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_468_, 0, v___x_459_);
return v___x_468_;
}
}
else
{
lean_dec(v_a_448_);
lean_inc(v_b_449_);
return v_b_449_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg___boxed(lean_object* v_s_469_, lean_object* v_a_470_, lean_object* v_b_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg(v_s_469_, v_a_470_, v_b_471_);
lean_dec(v_b_471_);
lean_dec_ref(v_s_469_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0(lean_object* v_s_473_){
_start:
{
lean_object* v_startInclusive_474_; lean_object* v_endExclusive_475_; lean_object* v_searcher_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v_startInclusive_474_ = lean_ctor_get(v_s_473_, 1);
v_endExclusive_475_ = lean_ctor_get(v_s_473_, 2);
v_searcher_476_ = lean_nat_sub(v_endExclusive_475_, v_startInclusive_474_);
v___x_477_ = lean_box(0);
v___x_478_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg(v_s_473_, v_searcher_476_, v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0___boxed(lean_object* v_s_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0(v_s_479_);
lean_dec_ref(v_s_479_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_fileStem(lean_object* v_p_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_System_FilePath_fileName(v_p_481_);
if (lean_obj_tag(v___x_482_) == 0)
{
return v___x_482_;
}
else
{
lean_object* v_val_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v_val_483_ = lean_ctor_get(v___x_482_, 0);
v___x_484_ = lean_unsigned_to_nat(0u);
v___x_485_ = lean_string_utf8_byte_size(v_val_483_);
lean_inc(v_val_483_);
v___x_486_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_486_, 0, v_val_483_);
lean_ctor_set(v___x_486_, 1, v___x_484_);
lean_ctor_set(v___x_486_, 2, v___x_485_);
v___x_487_ = l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0(v___x_486_);
lean_dec_ref_known(v___x_486_, 3);
if (lean_obj_tag(v___x_487_) == 0)
{
return v___x_482_;
}
else
{
lean_object* v_val_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_497_; 
v_val_488_ = lean_ctor_get(v___x_487_, 0);
v_isSharedCheck_497_ = !lean_is_exclusive(v___x_487_);
if (v_isSharedCheck_497_ == 0)
{
v___x_490_ = v___x_487_;
v_isShared_491_ = v_isSharedCheck_497_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_val_488_);
lean_dec(v___x_487_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_497_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
uint8_t v___x_492_; 
v___x_492_ = lean_nat_dec_eq(v_val_488_, v___x_484_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; lean_object* v___x_495_; 
lean_inc(v_val_483_);
lean_dec_ref_known(v___x_482_, 1);
v___x_493_ = lean_string_utf8_extract(v_val_483_, v___x_484_, v_val_488_);
lean_dec(v_val_488_);
lean_dec(v_val_483_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 0, v___x_493_);
v___x_495_ = v___x_490_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v___x_493_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
else
{
lean_del_object(v___x_490_);
lean_dec(v_val_488_);
return v___x_482_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0(lean_object* v_s_498_, lean_object* v_inst_499_, lean_object* v_R_500_, lean_object* v_a_501_, lean_object* v_b_502_, lean_object* v_c_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___redArg(v_s_498_, v_a_501_, v_b_502_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0___boxed(lean_object* v_s_505_, lean_object* v_inst_506_, lean_object* v_R_507_, lean_object* v_a_508_, lean_object* v_b_509_, lean_object* v_c_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0_spec__0(v_s_505_, v_inst_506_, v_R_507_, v_a_508_, v_b_509_, v_c_510_);
lean_dec(v_b_509_);
lean_dec_ref(v_s_505_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_extension(lean_object* v_p_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_System_FilePath_fileName(v_p_512_);
if (lean_obj_tag(v___x_513_) == 0)
{
return v___x_513_;
}
else
{
lean_object* v_val_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; 
v_val_514_ = lean_ctor_get(v___x_513_, 0);
lean_inc_n(v_val_514_, 2);
lean_dec_ref_known(v___x_513_, 1);
v___x_515_ = lean_unsigned_to_nat(0u);
v___x_516_ = lean_string_utf8_byte_size(v_val_514_);
v___x_517_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_517_, 0, v_val_514_);
lean_ctor_set(v___x_517_, 1, v___x_515_);
lean_ctor_set(v___x_517_, 2, v___x_516_);
v___x_518_ = l_String_Slice_revFind_x3f___at___00System_FilePath_fileStem_spec__0(v___x_517_);
lean_dec_ref_known(v___x_517_, 3);
if (lean_obj_tag(v___x_518_) == 0)
{
lean_object* v___x_519_; 
lean_dec(v_val_514_);
v___x_519_ = lean_box(0);
return v___x_519_;
}
else
{
lean_object* v_val_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_532_; 
v_val_520_ = lean_ctor_get(v___x_518_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v___x_518_);
if (v_isSharedCheck_532_ == 0)
{
v___x_522_ = v___x_518_;
v_isShared_523_ = v_isSharedCheck_532_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_val_520_);
lean_dec(v___x_518_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_532_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
uint8_t v___x_524_; 
v___x_524_ = lean_nat_dec_eq(v_val_520_, v___x_515_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_525_ = lean_unsigned_to_nat(1u);
v___x_526_ = lean_nat_add(v_val_520_, v___x_525_);
lean_dec(v_val_520_);
v___x_527_ = lean_string_utf8_extract(v_val_514_, v___x_526_, v___x_516_);
lean_dec(v___x_526_);
lean_dec(v_val_514_);
if (v_isShared_523_ == 0)
{
lean_ctor_set(v___x_522_, 0, v___x_527_);
v___x_529_ = v___x_522_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_527_);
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
lean_object* v___x_531_; 
lean_del_object(v___x_522_);
lean_dec(v_val_520_);
lean_dec(v_val_514_);
v___x_531_ = lean_box(0);
return v___x_531_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_withFileName(lean_object* v_p_533_, lean_object* v_fname_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_System_FilePath_parent(v_p_533_);
if (lean_obj_tag(v___x_535_) == 0)
{
return v_fname_534_;
}
else
{
lean_object* v_val_536_; lean_object* v___x_537_; 
v_val_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_val_536_);
lean_dec_ref_known(v___x_535_, 1);
v___x_537_ = l_System_FilePath_join(v_val_536_, v_fname_534_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_addExtension(lean_object* v_p_538_, lean_object* v_ext_539_){
_start:
{
lean_object* v___x_540_; 
lean_inc_ref(v_p_538_);
v___x_540_ = l_System_FilePath_fileName(v_p_538_);
if (lean_obj_tag(v___x_540_) == 0)
{
return v_p_538_;
}
else
{
lean_object* v_val_541_; lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v___x_544_; 
v_val_541_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_val_541_);
lean_dec_ref_known(v___x_540_, 1);
v___x_542_ = lean_string_utf8_byte_size(v_ext_539_);
v___x_543_ = lean_unsigned_to_nat(0u);
v___x_544_ = lean_nat_dec_eq(v___x_542_, v___x_543_);
if (v___x_544_ == 0)
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_545_ = ((lean_object*)(l_System_FilePath_fileName___closed__0));
v___x_546_ = lean_string_append(v_val_541_, v___x_545_);
v___x_547_ = lean_string_append(v___x_546_, v_ext_539_);
v___x_548_ = l_System_FilePath_withFileName(v_p_538_, v___x_547_);
return v___x_548_;
}
else
{
lean_object* v___x_549_; 
v___x_549_ = l_System_FilePath_withFileName(v_p_538_, v_val_541_);
return v___x_549_;
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_addExtension___boxed(lean_object* v_p_550_, lean_object* v_ext_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_System_FilePath_addExtension(v_p_550_, v_ext_551_);
lean_dec_ref(v_ext_551_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_withExtension(lean_object* v_p_553_, lean_object* v_ext_554_){
_start:
{
lean_object* v___x_555_; 
lean_inc_ref(v_p_553_);
v___x_555_ = l_System_FilePath_fileStem(v_p_553_);
if (lean_obj_tag(v___x_555_) == 0)
{
return v_p_553_;
}
else
{
lean_object* v_val_556_; lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v___x_559_; 
v_val_556_ = lean_ctor_get(v___x_555_, 0);
lean_inc(v_val_556_);
lean_dec_ref_known(v___x_555_, 1);
v___x_557_ = lean_string_utf8_byte_size(v_ext_554_);
v___x_558_ = lean_unsigned_to_nat(0u);
v___x_559_ = lean_nat_dec_eq(v___x_557_, v___x_558_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_560_ = ((lean_object*)(l_System_FilePath_fileName___closed__0));
v___x_561_ = lean_string_append(v_val_556_, v___x_560_);
v___x_562_ = lean_string_append(v___x_561_, v_ext_554_);
v___x_563_ = l_System_FilePath_withFileName(v_p_553_, v___x_562_);
return v___x_563_;
}
else
{
lean_object* v___x_564_; 
v___x_564_ = l_System_FilePath_withFileName(v_p_553_, v_val_556_);
return v___x_564_;
}
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_withExtension___boxed(lean_object* v_p_565_, lean_object* v_ext_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l_System_FilePath_withExtension(v_p_565_, v_ext_566_);
lean_dec_ref(v_ext_566_);
return v_res_567_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_569_ = lean_string_utf8_byte_size(v___x_568_);
return v___x_569_;
}
}
static uint8_t _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_570_ = lean_unsigned_to_nat(0u);
v___x_571_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0);
v___x_572_ = lean_nat_dec_eq(v___x_571_, v___x_570_);
return v___x_572_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_573_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__0);
v___x_574_ = lean_unsigned_to_nat(0u);
v___x_575_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_576_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
lean_ctor_set(v___x_576_, 1, v___x_574_);
lean_ctor_set(v___x_576_, 2, v___x_573_);
return v___x_576_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2);
v___x_578_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_577_);
return v___x_578_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_579_ = lean_unsigned_to_nat(0u);
v___x_580_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__3);
v___x_581_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__2);
v___x_582_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v___x_580_);
lean_ctor_set(v___x_582_, 2, v___x_579_);
lean_ctor_set(v___x_582_, 3, v___x_579_);
return v___x_582_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_583_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__4);
v___x_584_ = lean_unsigned_to_nat(0u);
v___x_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
lean_ctor_set(v___x_585_, 1, v___x_583_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg(){
_start:
{
uint8_t v___x_592_; 
v___x_592_ = lean_uint8_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__1);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
v___x_593_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__5);
return v___x_593_;
}
else
{
lean_object* v___x_594_; 
v___x_594_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___closed__7));
return v___x_594_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg___boxed(lean_object* v___dummy_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg();
return v_res_596_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0(void){
_start:
{
lean_object* v___x_597_; 
v___x_597_ = l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___redArg();
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0(lean_object* v_s_598_){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___boxed(lean_object* v_s_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0(v_s_600_);
lean_dec_ref(v_s_600_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(lean_object* v___x_602_, lean_object* v___x_603_, lean_object* v___x_604_, lean_object* v_a_605_, lean_object* v_b_606_){
_start:
{
lean_object* v_it_608_; lean_object* v_startInclusive_609_; lean_object* v_endExclusive_610_; 
if (lean_obj_tag(v_a_605_) == 0)
{
lean_object* v_currPos_615_; lean_object* v_searcher_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_722_; 
v_currPos_615_ = lean_ctor_get(v_a_605_, 0);
v_searcher_616_ = lean_ctor_get(v_a_605_, 1);
v_isSharedCheck_722_ = !lean_is_exclusive(v_a_605_);
if (v_isSharedCheck_722_ == 0)
{
v___x_618_ = v_a_605_;
v_isShared_619_ = v_isSharedCheck_722_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_searcher_616_);
lean_inc(v_currPos_615_);
lean_dec(v_a_605_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_722_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v_it_621_; lean_object* v_it_627_; lean_object* v_startPos_628_; lean_object* v_endPos_629_; 
switch(lean_obj_tag(v_searcher_616_))
{
case 0:
{
lean_object* v_pos_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_654_; 
lean_del_object(v___x_618_);
v_pos_642_ = lean_ctor_get(v_searcher_616_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v_searcher_616_);
if (v_isSharedCheck_654_ == 0)
{
v___x_644_ = v_searcher_616_;
v_isShared_645_ = v_isSharedCheck_654_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_pos_642_);
lean_dec(v_searcher_616_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_654_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v_startInclusive_646_; lean_object* v_endExclusive_647_; lean_object* v___x_648_; uint8_t v_decide_649_; 
v_startInclusive_646_ = lean_ctor_get(v___x_603_, 1);
v_endExclusive_647_ = lean_ctor_get(v___x_603_, 2);
v___x_648_ = lean_nat_sub(v_endExclusive_647_, v_startInclusive_646_);
v_decide_649_ = lean_nat_dec_eq(v_pos_642_, v___x_648_);
lean_dec(v___x_648_);
if (v_decide_649_ == 0)
{
lean_object* v___x_651_; 
lean_inc(v_pos_642_);
if (v_isShared_645_ == 0)
{
lean_ctor_set_tag(v___x_644_, 1);
v___x_651_ = v___x_644_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_pos_642_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
lean_inc(v_pos_642_);
v_it_627_ = v___x_651_;
v_startPos_628_ = v_pos_642_;
v_endPos_629_ = v_pos_642_;
goto v___jp_626_;
}
}
else
{
lean_object* v___x_653_; 
lean_del_object(v___x_644_);
v___x_653_ = lean_box(3);
lean_inc(v_pos_642_);
v_it_627_ = v___x_653_;
v_startPos_628_ = v_pos_642_;
v_endPos_629_ = v_pos_642_;
goto v___jp_626_;
}
}
}
case 1:
{
lean_object* v_pos_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_663_; 
v_pos_655_ = lean_ctor_get(v_searcher_616_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v_searcher_616_);
if (v_isSharedCheck_663_ == 0)
{
v___x_657_ = v_searcher_616_;
v_isShared_658_ = v_isSharedCheck_663_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_pos_655_);
lean_dec(v_searcher_616_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_663_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; lean_object* v___x_661_; 
v___x_659_ = lean_string_utf8_next_fast(v___x_602_, v_pos_655_);
lean_dec(v_pos_655_);
if (v_isShared_658_ == 0)
{
lean_ctor_set_tag(v___x_657_, 0);
lean_ctor_set(v___x_657_, 0, v___x_659_);
v___x_661_ = v___x_657_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_659_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
v_it_621_ = v___x_661_;
goto v___jp_620_;
}
}
}
case 2:
{
lean_object* v_needle_664_; lean_object* v_table_665_; lean_object* v_stackPos_666_; lean_object* v_needlePos_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_721_; 
v_needle_664_ = lean_ctor_get(v_searcher_616_, 0);
v_table_665_ = lean_ctor_get(v_searcher_616_, 1);
v_stackPos_666_ = lean_ctor_get(v_searcher_616_, 2);
v_needlePos_667_ = lean_ctor_get(v_searcher_616_, 3);
v_isSharedCheck_721_ = !lean_is_exclusive(v_searcher_616_);
if (v_isSharedCheck_721_ == 0)
{
v___x_669_ = v_searcher_616_;
v_isShared_670_ = v_isSharedCheck_721_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_needlePos_667_);
lean_inc(v_stackPos_666_);
lean_inc(v_table_665_);
lean_inc(v_needle_664_);
lean_dec(v_searcher_616_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_721_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v_str_671_; lean_object* v_startInclusive_672_; lean_object* v_endExclusive_673_; lean_object* v_basePos_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v_str_671_ = lean_ctor_get(v_needle_664_, 0);
v_startInclusive_672_ = lean_ctor_get(v_needle_664_, 1);
v_endExclusive_673_ = lean_ctor_get(v_needle_664_, 2);
v_basePos_674_ = lean_nat_sub(v_stackPos_666_, v_needlePos_667_);
v___x_675_ = lean_nat_sub(v_endExclusive_673_, v_startInclusive_672_);
v___x_676_ = lean_nat_add(v_basePos_674_, v___x_675_);
v___x_677_ = lean_nat_dec_le(v___x_676_, v___x_604_);
lean_dec(v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; 
lean_dec(v___x_675_);
lean_del_object(v___x_669_);
lean_dec(v_needlePos_667_);
lean_dec(v_stackPos_666_);
lean_dec_ref(v_table_665_);
lean_dec_ref(v_needle_664_);
v___x_678_ = lean_unsigned_to_nat(1u);
v___x_679_ = lean_nat_add(v_basePos_674_, v___x_678_);
lean_dec(v_basePos_674_);
v___x_680_ = lean_nat_dec_le(v___x_679_, v___x_604_);
lean_dec(v___x_679_);
if (v___x_680_ == 0)
{
lean_del_object(v___x_618_);
goto v___jp_640_;
}
else
{
lean_object* v___x_681_; 
v___x_681_ = lean_box(3);
v_it_621_ = v___x_681_;
goto v___jp_620_;
}
}
else
{
uint8_t v_stackByte_682_; lean_object* v___x_683_; uint8_t v_patByte_684_; uint8_t v___x_685_; 
lean_dec(v_basePos_674_);
lean_inc(v_stackPos_666_);
v_stackByte_682_ = lean_string_get_byte_fast(v___x_602_, v_stackPos_666_);
v___x_683_ = lean_nat_add(v_startInclusive_672_, v_needlePos_667_);
v_patByte_684_ = lean_string_get_byte_fast(v_str_671_, v___x_683_);
v___x_685_ = lean_uint8_dec_eq(v_stackByte_682_, v_patByte_684_);
if (v___x_685_ == 0)
{
lean_object* v___x_686_; uint8_t v_decide_687_; 
lean_dec(v___x_675_);
v___x_686_ = lean_unsigned_to_nat(0u);
v_decide_687_ = lean_nat_dec_eq(v_needlePos_667_, v___x_686_);
if (v_decide_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v_newNeedlePos_690_; uint8_t v___x_691_; 
v___x_688_ = lean_unsigned_to_nat(1u);
v___x_689_ = lean_nat_sub(v_needlePos_667_, v___x_688_);
lean_dec(v_needlePos_667_);
v_newNeedlePos_690_ = lean_array_fget_borrowed(v_table_665_, v___x_689_);
lean_dec(v___x_689_);
v___x_691_ = lean_nat_dec_eq(v_newNeedlePos_690_, v___x_686_);
if (v___x_691_ == 0)
{
lean_object* v___x_693_; 
lean_inc(v_newNeedlePos_690_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 3, v_newNeedlePos_690_);
v___x_693_ = v___x_669_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_needle_664_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_table_665_);
lean_ctor_set(v_reuseFailAlloc_694_, 2, v_stackPos_666_);
lean_ctor_set(v_reuseFailAlloc_694_, 3, v_newNeedlePos_690_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
v_it_621_ = v___x_693_;
goto v___jp_620_;
}
}
else
{
lean_object* v_nextStackPos_695_; lean_object* v___x_697_; 
v_nextStackPos_695_ = l_String_Slice_posGE___redArg(v___x_603_, v_stackPos_666_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 3, v___x_686_);
lean_ctor_set(v___x_669_, 2, v_nextStackPos_695_);
v___x_697_ = v___x_669_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_needle_664_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_table_665_);
lean_ctor_set(v_reuseFailAlloc_698_, 2, v_nextStackPos_695_);
lean_ctor_set(v_reuseFailAlloc_698_, 3, v___x_686_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
v_it_621_ = v___x_697_;
goto v___jp_620_;
}
}
}
else
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v_nextStackPos_701_; lean_object* v___x_703_; 
lean_dec(v_needlePos_667_);
v___x_699_ = lean_unsigned_to_nat(1u);
v___x_700_ = lean_nat_add(v_stackPos_666_, v___x_699_);
lean_dec(v_stackPos_666_);
v_nextStackPos_701_ = l_String_Slice_posGE___redArg(v___x_603_, v___x_700_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 3, v___x_686_);
lean_ctor_set(v___x_669_, 2, v_nextStackPos_701_);
v___x_703_ = v___x_669_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_needle_664_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_table_665_);
lean_ctor_set(v_reuseFailAlloc_704_, 2, v_nextStackPos_701_);
lean_ctor_set(v_reuseFailAlloc_704_, 3, v___x_686_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
v_it_621_ = v___x_703_;
goto v___jp_620_;
}
}
}
else
{
lean_object* v___x_705_; lean_object* v_nextStackPos_706_; lean_object* v_nextNeedlePos_707_; uint8_t v_decide_708_; 
lean_del_object(v___x_618_);
v___x_705_ = lean_unsigned_to_nat(1u);
v_nextStackPos_706_ = lean_nat_add(v_stackPos_666_, v___x_705_);
lean_dec(v_stackPos_666_);
v_nextNeedlePos_707_ = lean_nat_add(v_needlePos_667_, v___x_705_);
lean_dec(v_needlePos_667_);
v_decide_708_ = lean_nat_dec_eq(v_nextNeedlePos_707_, v___x_675_);
lean_dec(v___x_675_);
if (v_decide_708_ == 0)
{
lean_object* v___x_710_; 
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 3, v_nextNeedlePos_707_);
lean_ctor_set(v___x_669_, 2, v_nextStackPos_706_);
v___x_710_ = v___x_669_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_needle_664_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v_table_665_);
lean_ctor_set(v_reuseFailAlloc_713_, 2, v_nextStackPos_706_);
lean_ctor_set(v_reuseFailAlloc_713_, 3, v_nextNeedlePos_707_);
v___x_710_ = v_reuseFailAlloc_713_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_711_; 
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v_currPos_615_);
lean_ctor_set(v___x_711_, 1, v___x_710_);
v_a_605_ = v___x_711_;
goto _start;
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_719_; 
v___x_714_ = lean_nat_sub(v_nextStackPos_706_, v_nextNeedlePos_707_);
lean_dec(v_nextNeedlePos_707_);
v___x_715_ = l_String_Slice_pos_x21(v___x_603_, v___x_714_);
lean_dec(v___x_714_);
v___x_716_ = l_String_Slice_pos_x21(v___x_603_, v_nextStackPos_706_);
v___x_717_ = lean_unsigned_to_nat(0u);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 3, v___x_717_);
lean_ctor_set(v___x_669_, 2, v_nextStackPos_706_);
v___x_719_ = v___x_669_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v_needle_664_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_table_665_);
lean_ctor_set(v_reuseFailAlloc_720_, 2, v_nextStackPos_706_);
lean_ctor_set(v_reuseFailAlloc_720_, 3, v___x_717_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
v_it_627_ = v___x_719_;
v_startPos_628_ = v___x_715_;
v_endPos_629_ = v___x_716_;
goto v___jp_626_;
}
}
}
}
}
}
default: 
{
lean_del_object(v___x_618_);
goto v___jp_640_;
}
}
v___jp_620_:
{
lean_object* v___x_623_; 
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 1, v_it_621_);
v___x_623_ = v___x_618_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_currPos_615_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_it_621_);
v___x_623_ = v_reuseFailAlloc_625_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
v_a_605_ = v___x_623_;
goto _start;
}
}
v___jp_626_:
{
lean_object* v_slice_630_; lean_object* v_startInclusive_631_; lean_object* v_endExclusive_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_639_; 
v_slice_630_ = l_String_Slice_subslice_x21(v___x_603_, v_currPos_615_, v_startPos_628_);
v_startInclusive_631_ = lean_ctor_get(v_slice_630_, 0);
v_endExclusive_632_ = lean_ctor_get(v_slice_630_, 1);
v_isSharedCheck_639_ = !lean_is_exclusive(v_slice_630_);
if (v_isSharedCheck_639_ == 0)
{
v___x_634_ = v_slice_630_;
v_isShared_635_ = v_isSharedCheck_639_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_endExclusive_632_);
lean_inc(v_startInclusive_631_);
lean_dec(v_slice_630_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_639_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v_nextIt_637_; 
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 1, v_it_627_);
lean_ctor_set(v___x_634_, 0, v_endPos_629_);
v_nextIt_637_ = v___x_634_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_endPos_629_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_it_627_);
v_nextIt_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
v_it_608_ = v_nextIt_637_;
v_startInclusive_609_ = v_startInclusive_631_;
v_endExclusive_610_ = v_endExclusive_632_;
goto v___jp_607_;
}
}
}
v___jp_640_:
{
lean_object* v___x_641_; 
v___x_641_ = lean_box(1);
lean_inc(v___x_604_);
v_it_608_ = v___x_641_;
v_startInclusive_609_ = v_currPos_615_;
v_endExclusive_610_ = v___x_604_;
goto v___jp_607_;
}
}
}
else
{
lean_dec(v___x_604_);
lean_dec_ref(v___x_602_);
return v_b_606_;
}
v___jp_607_:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
lean_inc_ref(v___x_602_);
v___x_611_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_611_, 0, v___x_602_);
lean_ctor_set(v___x_611_, 1, v_startInclusive_609_);
lean_ctor_set(v___x_611_, 2, v_endExclusive_610_);
v___x_612_ = l_String_Slice_toString(v___x_611_);
lean_dec_ref_known(v___x_611_, 3);
v___x_613_ = lean_array_push(v_b_606_, v___x_612_);
v_a_605_ = v_it_608_;
v_b_606_ = v___x_613_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg___boxed(lean_object* v___x_723_, lean_object* v___x_724_, lean_object* v___x_725_, lean_object* v_a_726_, lean_object* v_b_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(v___x_723_, v___x_724_, v___x_725_, v_a_726_, v_b_727_);
lean_dec_ref(v___x_724_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_components(lean_object* v_p_731_){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_732_ = l_System_FilePath_normalize(v_p_731_);
v___x_733_ = lean_unsigned_to_nat(0u);
v___x_734_ = lean_string_utf8_byte_size(v___x_732_);
lean_inc_ref(v___x_732_);
v___x_735_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_735_, 0, v___x_732_);
lean_ctor_set(v___x_735_, 1, v___x_733_);
lean_ctor_set(v___x_735_, 2, v___x_734_);
v___x_736_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_FilePath_components_spec__0___closed__0);
v___x_737_ = ((lean_object*)(l_System_FilePath_components___closed__0));
v___x_738_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(v___x_732_, v___x_735_, v___x_734_, v___x_736_, v___x_737_);
lean_dec_ref_known(v___x_735_, 3);
v___x_739_ = lean_array_to_list(v___x_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1(lean_object* v___x_740_, lean_object* v___x_741_, lean_object* v___x_742_, lean_object* v_inst_743_, lean_object* v_R_744_, lean_object* v_a_745_, lean_object* v_b_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___redArg(v___x_740_, v___x_741_, v___x_742_, v_a_745_, v_b_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1___boxed(lean_object* v___x_748_, lean_object* v___x_749_, lean_object* v___x_750_, lean_object* v_inst_751_, lean_object* v_R_752_, lean_object* v_a_753_, lean_object* v_b_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_FilePath_components_spec__1(v___x_748_, v___x_749_, v___x_750_, v_inst_751_, v_R_752_, v_a_753_, v_b_754_);
lean_dec_ref(v___x_749_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_System_mkFilePath(lean_object* v_parts_756_){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_757_ = lean_obj_once(&l_System_FilePath_join___closed__0, &l_System_FilePath_join___closed__0_once, _init_l_System_FilePath_join___closed__0);
v___x_758_ = l_String_intercalate(v___x_757_, v_parts_756_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_System_instCoeStringFilePath___lam__0(lean_object* v_toString_759_){
_start:
{
lean_inc_ref(v_toString_759_);
return v_toString_759_;
}
}
LEAN_EXPORT lean_object* l_System_instCoeStringFilePath___lam__0___boxed(lean_object* v_toString_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_System_instCoeStringFilePath___lam__0(v_toString_760_);
lean_dec_ref(v_toString_760_);
return v_res_761_;
}
}
static uint32_t _init_l_System_SearchPath_separator(void){
_start:
{
uint8_t v___x_764_; 
v___x_764_ = l_System_Platform_isWindows;
if (v___x_764_ == 0)
{
uint32_t v___x_765_; 
v___x_765_ = 58;
return v___x_765_;
}
else
{
uint32_t v___x_766_; 
v___x_766_ = 59;
return v___x_766_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg(){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___closed__0));
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg___boxed(lean_object* v___dummy_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg();
return v_res_772_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0(void){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___redArg();
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0(lean_object* v_s_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___boxed(lean_object* v_s_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0(v_s_776_);
lean_dec_ref(v_s_776_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(lean_object* v_s_778_, lean_object* v___x_779_, lean_object* v___x_780_, lean_object* v_a_781_, lean_object* v_b_782_){
_start:
{
lean_object* v_it_784_; lean_object* v_startInclusive_785_; lean_object* v_endExclusive_786_; 
if (lean_obj_tag(v_a_781_) == 0)
{
lean_object* v_currPos_790_; lean_object* v_searcher_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_814_; 
v_currPos_790_ = lean_ctor_get(v_a_781_, 0);
v_searcher_791_ = lean_ctor_get(v_a_781_, 1);
v_isSharedCheck_814_ = !lean_is_exclusive(v_a_781_);
if (v_isSharedCheck_814_ == 0)
{
v___x_793_ = v_a_781_;
v_isShared_794_ = v_isSharedCheck_814_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_searcher_791_);
lean_inc(v_currPos_790_);
lean_dec(v_a_781_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_814_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
uint8_t v_decide_795_; 
v_decide_795_ = lean_nat_dec_eq(v_searcher_791_, v___x_780_);
if (v_decide_795_ == 0)
{
uint32_t v___x_796_; uint32_t v___x_797_; uint8_t v___x_798_; 
v___x_796_ = l_System_SearchPath_separator;
v___x_797_ = lean_string_utf8_get_fast(v_s_778_, v_searcher_791_);
v___x_798_ = lean_uint32_dec_eq(v___x_797_, v___x_796_);
if (v___x_798_ == 0)
{
lean_object* v___x_799_; lean_object* v___x_801_; 
v___x_799_ = lean_string_utf8_next_fast(v_s_778_, v_searcher_791_);
lean_dec(v_searcher_791_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 1, v___x_799_);
v___x_801_ = v___x_793_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v_currPos_790_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v___x_799_);
v___x_801_ = v_reuseFailAlloc_803_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
v_a_781_ = v___x_801_;
goto _start;
}
}
else
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v_slice_807_; lean_object* v_nextIt_809_; 
v___x_804_ = lean_string_utf8_next_fast(v_s_778_, v_searcher_791_);
v___x_805_ = lean_nat_sub(v___x_804_, v_searcher_791_);
v___x_806_ = lean_nat_add(v_searcher_791_, v___x_805_);
lean_dec(v___x_805_);
v_slice_807_ = l_String_Slice_subslice_x21(v___x_779_, v_currPos_790_, v_searcher_791_);
lean_inc(v___x_806_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 1, v___x_806_);
lean_ctor_set(v___x_793_, 0, v___x_806_);
v_nextIt_809_ = v___x_793_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_806_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v___x_806_);
v_nextIt_809_ = v_reuseFailAlloc_812_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
lean_object* v_startInclusive_810_; lean_object* v_endExclusive_811_; 
v_startInclusive_810_ = lean_ctor_get(v_slice_807_, 0);
lean_inc(v_startInclusive_810_);
v_endExclusive_811_ = lean_ctor_get(v_slice_807_, 1);
lean_inc(v_endExclusive_811_);
lean_dec_ref(v_slice_807_);
v_it_784_ = v_nextIt_809_;
v_startInclusive_785_ = v_startInclusive_810_;
v_endExclusive_786_ = v_endExclusive_811_;
goto v___jp_783_;
}
}
}
else
{
lean_object* v___x_813_; 
lean_del_object(v___x_793_);
lean_dec(v_searcher_791_);
v___x_813_ = lean_box(1);
lean_inc(v___x_780_);
v_it_784_ = v___x_813_;
v_startInclusive_785_ = v_currPos_790_;
v_endExclusive_786_ = v___x_780_;
goto v___jp_783_;
}
}
}
else
{
lean_dec(v___x_780_);
return v_b_782_;
}
v___jp_783_:
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = lean_string_utf8_extract_fast(v_s_778_, v_startInclusive_785_, v_endExclusive_786_);
lean_dec(v_endExclusive_786_);
lean_dec(v_startInclusive_785_);
v___x_788_ = lean_array_push(v_b_782_, v___x_787_);
v_a_781_ = v_it_784_;
v_b_782_ = v___x_788_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg___boxed(lean_object* v_s_815_, lean_object* v___x_816_, lean_object* v___x_817_, lean_object* v_a_818_, lean_object* v_b_819_){
_start:
{
lean_object* v_res_820_; 
v_res_820_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(v_s_815_, v___x_816_, v___x_817_, v_a_818_, v_b_819_);
lean_dec_ref(v___x_816_);
lean_dec_ref(v_s_815_);
return v_res_820_;
}
}
LEAN_EXPORT lean_object* l_System_SearchPath_parse(lean_object* v_s_821_){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_822_ = lean_unsigned_to_nat(0u);
v___x_823_ = lean_string_utf8_byte_size(v_s_821_);
lean_inc_ref(v_s_821_);
v___x_824_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_824_, 0, v_s_821_);
lean_ctor_set(v___x_824_, 1, v___x_822_);
lean_ctor_set(v___x_824_, 2, v___x_823_);
v___x_825_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00System_SearchPath_parse_spec__0___closed__0);
v___x_826_ = ((lean_object*)(l_System_FilePath_components___closed__0));
v___x_827_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(v_s_821_, v___x_824_, v___x_823_, v___x_825_, v___x_826_);
lean_dec_ref_known(v___x_824_, 3);
lean_dec_ref(v_s_821_);
v___x_828_ = lean_array_to_list(v___x_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1(lean_object* v_s_829_, lean_object* v___x_830_, lean_object* v___x_831_, lean_object* v_inst_832_, lean_object* v_R_833_, lean_object* v_a_834_, lean_object* v_b_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___redArg(v_s_829_, v___x_830_, v___x_831_, v_a_834_, v_b_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1___boxed(lean_object* v_s_837_, lean_object* v___x_838_, lean_object* v___x_839_, lean_object* v_inst_840_, lean_object* v_R_841_, lean_object* v_a_842_, lean_object* v_b_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00System_SearchPath_parse_spec__1(v_s_837_, v___x_838_, v___x_839_, v_inst_840_, v_R_841_, v_a_842_, v_b_843_);
lean_dec_ref(v___x_838_);
lean_dec_ref(v_s_837_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00System_SearchPath_toString_spec__0(lean_object* v_a_845_, lean_object* v_a_846_){
_start:
{
if (lean_obj_tag(v_a_845_) == 0)
{
lean_object* v___x_847_; 
v___x_847_ = l_List_reverse___redArg(v_a_846_);
return v___x_847_;
}
else
{
lean_object* v_head_848_; lean_object* v_tail_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_857_; 
v_head_848_ = lean_ctor_get(v_a_845_, 0);
v_tail_849_ = lean_ctor_get(v_a_845_, 1);
v_isSharedCheck_857_ = !lean_is_exclusive(v_a_845_);
if (v_isSharedCheck_857_ == 0)
{
v___x_851_ = v_a_845_;
v_isShared_852_ = v_isSharedCheck_857_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_tail_849_);
lean_inc(v_head_848_);
lean_dec(v_a_845_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_857_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_854_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 1, v_a_846_);
v___x_854_ = v___x_851_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_head_848_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_a_846_);
v___x_854_ = v_reuseFailAlloc_856_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
v_a_845_ = v_tail_849_;
v_a_846_ = v___x_854_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_System_SearchPath_toString___closed__0(void){
_start:
{
uint32_t v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_858_ = l_System_SearchPath_separator;
v___x_859_ = ((lean_object*)(l_System_instInhabitedFilePath_default___closed__0));
v___x_860_ = lean_string_push(v___x_859_, v___x_858_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_System_SearchPath_toString(lean_object* v_path_861_){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_862_ = lean_obj_once(&l_System_SearchPath_toString___closed__0, &l_System_SearchPath_toString___closed__0_once, _init_l_System_SearchPath_toString___closed__0);
v___x_863_ = lean_box(0);
v___x_864_ = l_List_mapTR_loop___at___00System_SearchPath_toString_spec__0(v_path_861_, v___x_863_);
v___x_865_ = l_String_intercalate(v___x_862_, v___x_864_);
return v___x_865_;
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
