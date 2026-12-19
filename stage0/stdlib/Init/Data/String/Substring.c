// Lean compiler output
// Module: Init.Data.String.Substring
// Imports: public import Init.Data.String.Slice.Pattern public import Init.Data.String.Iterate import Init.Data.Option.BasicAux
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_Char_isWhitespace___boxed(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t l_String_Pos_Raw_substrEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(lean_object*);
lean_object* l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t l_String_Slice_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* l_String_Slice_revPositions(lean_object*);
lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_ofSlice(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_toSlice_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_isEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_substring_isempty(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_isEmptyImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_toString(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_toString___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_substring_tostring(lean_object*);
LEAN_EXPORT uint32_t l_Substring_Raw_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t lean_substring_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_getImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_next___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_prev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_prev___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_substring_prev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_nextn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_nextn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_prevn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_prevn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Substring_Raw_front(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_front___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_substring_front(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_frontImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_posOf___lam__0(lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_posOf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_posOf(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Substring_Raw_posOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_drop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_substring_drop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_dropRight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_take(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeRight(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_atEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_atEnd___boxed(lean_object*, lean_object*);
static const lean_string_object l_Substring_Raw_extract___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Substring_Raw_extract___closed__0 = (const lean_object*)&l_Substring_Raw_extract___closed__0_value;
static const lean_ctor_object l_Substring_Raw_extract___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Substring_Raw_extract___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Substring_Raw_extract___closed__1 = (const lean_object*)&l_Substring_Raw_extract___closed__1_value;
LEAN_EXPORT lean_object* l_Substring_Raw_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_substring_extract(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__0_value)}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__1 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Substring_Raw_splitOn_spec__2(lean_object*, lean_object*);
static const lean_array_object l_Substring_Raw_splitOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Substring_Raw_splitOn___closed__0 = (const lean_object*)&l_Substring_Raw_splitOn___closed__0_value;
LEAN_EXPORT lean_object* l_Substring_Raw_splitOn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Substring_Raw_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Substring_Raw_foldl___redArg___closed__0 = (const lean_object*)&l_Substring_Raw_foldl___redArg___closed__0_value;
static const lean_string_object l_Substring_Raw_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Substring_Raw_foldl___redArg___closed__1 = (const lean_object*)&l_Substring_Raw_foldl___redArg___closed__1_value;
static const lean_string_object l_Substring_Raw_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Substring_Raw_foldl___redArg___closed__2 = (const lean_object*)&l_Substring_Raw_foldl___redArg___closed__2_value;
static lean_once_cell_t l_Substring_Raw_foldl___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Substring_Raw_foldl___redArg___closed__3;
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_foldr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_any___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_any(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_any___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_all(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_all___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_substring_all(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_allImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_contains___lam__0(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Substring_Raw_contains___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_contains(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Substring_Raw_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_substring_takewhile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_dropWhile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_dropRightWhile(lean_object*, lean_object*);
static const lean_closure_object l_Substring_Raw_trimLeft___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Char_isWhitespace___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Substring_Raw_trimLeft___closed__0 = (const lean_object*)&l_Substring_Raw_trimLeft___closed__0_value;
LEAN_EXPORT lean_object* l_Substring_Raw_trimLeft(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_trimRight(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_trim(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_isNat(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_toNat_x3f(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_repair(lean_object*);
LEAN_EXPORT uint8_t l_Substring_Raw_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_substring_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_beqImpl___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Substring_Raw_hasBeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Substring_Raw_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Substring_Raw_hasBeq___closed__0 = (const lean_object*)&l_Substring_Raw_hasBeq___closed__0_value;
LEAN_EXPORT const lean_object* l_Substring_Raw_hasBeq = (const lean_object*)&l_Substring_Raw_hasBeq___closed__0_value;
LEAN_EXPORT uint8_t l_Substring_Raw_sameAs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_sameAs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_commonPrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_commonSuffix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_dropPrefix_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_dropSuffix_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_bsize(lean_object*);
LEAN_EXPORT lean_object* l_Substring_bsize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Substring_toString(lean_object*);
LEAN_EXPORT lean_object* l_Substring_toString___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Substring_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Substring_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Substring_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_next___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_prev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_prev___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_atEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_atEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Substring_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_ofSlice(lean_object* v_s_1_){
_start:
{
lean_object* v_str_2_; lean_object* v_startInclusive_3_; lean_object* v_endExclusive_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_11_; 
v_str_2_ = lean_ctor_get(v_s_1_, 0);
v_startInclusive_3_ = lean_ctor_get(v_s_1_, 1);
v_endExclusive_4_ = lean_ctor_get(v_s_1_, 2);
v_isSharedCheck_11_ = !lean_is_exclusive(v_s_1_);
if (v_isSharedCheck_11_ == 0)
{
v___x_6_ = v_s_1_;
v_isShared_7_ = v_isSharedCheck_11_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_endExclusive_4_);
lean_inc(v_startInclusive_3_);
lean_inc(v_str_2_);
lean_dec(v_s_1_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_11_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v___x_9_; 
if (v_isShared_7_ == 0)
{
v___x_9_ = v___x_6_;
goto v_reusejp_8_;
}
else
{
lean_object* v_reuseFailAlloc_10_; 
v_reuseFailAlloc_10_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_10_, 0, v_str_2_);
lean_ctor_set(v_reuseFailAlloc_10_, 1, v_startInclusive_3_);
lean_ctor_set(v_reuseFailAlloc_10_, 2, v_endExclusive_4_);
v___x_9_ = v_reuseFailAlloc_10_;
goto v_reusejp_8_;
}
v_reusejp_8_:
{
return v___x_9_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toSlice_x3f(lean_object* v_s_12_){
_start:
{
lean_object* v_str_13_; lean_object* v_startPos_14_; lean_object* v_stopPos_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_29_; 
v_str_13_ = lean_ctor_get(v_s_12_, 0);
v_startPos_14_ = lean_ctor_get(v_s_12_, 1);
v_stopPos_15_ = lean_ctor_get(v_s_12_, 2);
v_isSharedCheck_29_ = !lean_is_exclusive(v_s_12_);
if (v_isSharedCheck_29_ == 0)
{
v___x_17_ = v_s_12_;
v_isShared_18_ = v_isSharedCheck_29_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_stopPos_15_);
lean_inc(v_startPos_14_);
lean_inc(v_str_13_);
lean_dec(v_s_12_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_29_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
uint8_t v___x_19_; 
v___x_19_ = lean_string_is_valid_pos(v_str_13_, v_startPos_14_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; 
lean_del_object(v___x_17_);
lean_dec(v_stopPos_15_);
lean_dec(v_startPos_14_);
lean_dec_ref(v_str_13_);
v___x_20_ = lean_box(0);
return v___x_20_;
}
else
{
uint8_t v___x_21_; 
v___x_21_ = lean_string_is_valid_pos(v_str_13_, v_stopPos_15_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; 
lean_del_object(v___x_17_);
lean_dec(v_stopPos_15_);
lean_dec(v_startPos_14_);
lean_dec_ref(v_str_13_);
v___x_22_ = lean_box(0);
return v___x_22_;
}
else
{
uint8_t v___x_23_; 
v___x_23_ = lean_nat_dec_le(v_startPos_14_, v_stopPos_15_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; 
lean_del_object(v___x_17_);
lean_dec(v_stopPos_15_);
lean_dec(v_startPos_14_);
lean_dec_ref(v_str_13_);
v___x_24_ = lean_box(0);
return v___x_24_;
}
else
{
lean_object* v___x_26_; 
if (v_isShared_18_ == 0)
{
v___x_26_ = v___x_17_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v_str_13_);
lean_ctor_set(v_reuseFailAlloc_28_, 1, v_startPos_14_);
lean_ctor_set(v_reuseFailAlloc_28_, 2, v_stopPos_15_);
v___x_26_ = v_reuseFailAlloc_28_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
lean_object* v___x_27_; 
v___x_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_isEmpty(lean_object* v_ss_30_){
_start:
{
lean_object* v_startPos_31_; lean_object* v_stopPos_32_; lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v___x_35_; 
v_startPos_31_ = lean_ctor_get(v_ss_30_, 1);
v_stopPos_32_ = lean_ctor_get(v_ss_30_, 2);
v___x_33_ = lean_nat_sub(v_stopPos_32_, v_startPos_31_);
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = lean_nat_dec_eq(v___x_33_, v___x_34_);
lean_dec(v___x_33_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isEmpty___boxed(lean_object* v_ss_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = l_Substring_Raw_isEmpty(v_ss_36_);
lean_dec_ref(v_ss_36_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT uint8_t lean_substring_isempty(lean_object* v_ss_39_){
_start:
{
lean_object* v_startPos_40_; lean_object* v_stopPos_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
v_startPos_40_ = lean_ctor_get(v_ss_39_, 1);
lean_inc(v_startPos_40_);
v_stopPos_41_ = lean_ctor_get(v_ss_39_, 2);
lean_inc(v_stopPos_41_);
lean_dec_ref(v_ss_39_);
v___x_42_ = lean_nat_sub(v_stopPos_41_, v_startPos_40_);
lean_dec(v_startPos_40_);
lean_dec(v_stopPos_41_);
v___x_43_ = lean_unsigned_to_nat(0u);
v___x_44_ = lean_nat_dec_eq(v___x_42_, v___x_43_);
lean_dec(v___x_42_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_isEmptyImpl___boxed(lean_object* v_ss_45_){
_start:
{
uint8_t v_res_46_; lean_object* v_r_47_; 
v_res_46_ = lean_substring_isempty(v_ss_45_);
v_r_47_ = lean_box(v_res_46_);
return v_r_47_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toString(lean_object* v_x_48_){
_start:
{
lean_object* v_str_49_; lean_object* v_startPos_50_; lean_object* v_stopPos_51_; lean_object* v___x_52_; 
v_str_49_ = lean_ctor_get(v_x_48_, 0);
v_startPos_50_ = lean_ctor_get(v_x_48_, 1);
v_stopPos_51_ = lean_ctor_get(v_x_48_, 2);
v___x_52_ = lean_string_utf8_extract(v_str_49_, v_startPos_50_, v_stopPos_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toString___boxed(lean_object* v_x_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Substring_Raw_toString(v_x_53_);
lean_dec_ref(v_x_53_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* lean_substring_tostring(lean_object* v_a_55_){
_start:
{
lean_object* v_str_56_; lean_object* v_startPos_57_; lean_object* v_stopPos_58_; lean_object* v___x_59_; 
v_str_56_ = lean_ctor_get(v_a_55_, 0);
lean_inc_ref(v_str_56_);
v_startPos_57_ = lean_ctor_get(v_a_55_, 1);
lean_inc(v_startPos_57_);
v_stopPos_58_ = lean_ctor_get(v_a_55_, 2);
lean_inc(v_stopPos_58_);
lean_dec_ref(v_a_55_);
v___x_59_ = lean_string_utf8_extract(v_str_56_, v_startPos_57_, v_stopPos_58_);
lean_dec(v_stopPos_58_);
lean_dec(v_startPos_57_);
lean_dec_ref(v_str_56_);
return v___x_59_;
}
}
LEAN_EXPORT uint32_t l_Substring_Raw_get(lean_object* v_x_60_, lean_object* v_x_61_){
_start:
{
lean_object* v_str_62_; lean_object* v_startPos_63_; lean_object* v___x_64_; uint32_t v___x_65_; 
v_str_62_ = lean_ctor_get(v_x_60_, 0);
v_startPos_63_ = lean_ctor_get(v_x_60_, 1);
v___x_64_ = lean_nat_add(v_startPos_63_, v_x_61_);
v___x_65_ = lean_string_utf8_get(v_str_62_, v___x_64_);
lean_dec(v___x_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_get___boxed(lean_object* v_x_66_, lean_object* v_x_67_){
_start:
{
uint32_t v_res_68_; lean_object* v_r_69_; 
v_res_68_ = l_Substring_Raw_get(v_x_66_, v_x_67_);
lean_dec(v_x_67_);
lean_dec_ref(v_x_66_);
v_r_69_ = lean_box_uint32(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT uint32_t lean_substring_get(lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_str_72_; lean_object* v_startPos_73_; lean_object* v___x_74_; uint32_t v___x_75_; 
v_str_72_ = lean_ctor_get(v_a_70_, 0);
lean_inc_ref(v_str_72_);
v_startPos_73_ = lean_ctor_get(v_a_70_, 1);
lean_inc(v_startPos_73_);
lean_dec_ref(v_a_70_);
v___x_74_ = lean_nat_add(v_startPos_73_, v_a_71_);
lean_dec(v_a_71_);
lean_dec(v_startPos_73_);
v___x_75_ = lean_string_utf8_get(v_str_72_, v___x_74_);
lean_dec(v___x_74_);
lean_dec_ref(v_str_72_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_getImpl___boxed(lean_object* v_a_76_, lean_object* v_a_77_){
_start:
{
uint32_t v_res_78_; lean_object* v_r_79_; 
v_res_78_ = lean_substring_get(v_a_76_, v_a_77_);
v_r_79_ = lean_box_uint32(v_res_78_);
return v_r_79_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_next(lean_object* v_x_80_, lean_object* v_x_81_){
_start:
{
lean_object* v_str_82_; lean_object* v_startPos_83_; lean_object* v_stopPos_84_; lean_object* v_absP_85_; uint8_t v_decide_86_; 
v_str_82_ = lean_ctor_get(v_x_80_, 0);
v_startPos_83_ = lean_ctor_get(v_x_80_, 1);
v_stopPos_84_ = lean_ctor_get(v_x_80_, 2);
v_absP_85_ = lean_nat_add(v_startPos_83_, v_x_81_);
v_decide_86_ = lean_nat_dec_eq(v_absP_85_, v_stopPos_84_);
if (v_decide_86_ == 0)
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_string_utf8_next(v_str_82_, v_absP_85_);
lean_dec(v_absP_85_);
v___x_88_ = lean_nat_sub(v___x_87_, v_startPos_83_);
lean_dec(v___x_87_);
return v___x_88_;
}
else
{
lean_dec(v_absP_85_);
lean_inc(v_x_81_);
return v_x_81_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_next___boxed(lean_object* v_x_89_, lean_object* v_x_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Substring_Raw_next(v_x_89_, v_x_90_);
lean_dec(v_x_90_);
lean_dec_ref(v_x_89_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_prev(lean_object* v_x_92_, lean_object* v_x_93_){
_start:
{
lean_object* v_str_94_; lean_object* v_startPos_95_; lean_object* v_absP_96_; uint8_t v_decide_97_; 
v_str_94_ = lean_ctor_get(v_x_92_, 0);
v_startPos_95_ = lean_ctor_get(v_x_92_, 1);
v_absP_96_ = lean_nat_add(v_startPos_95_, v_x_93_);
v_decide_97_ = lean_nat_dec_eq(v_absP_96_, v_startPos_95_);
if (v_decide_97_ == 0)
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_string_utf8_prev(v_str_94_, v_absP_96_);
lean_dec(v_absP_96_);
v___x_99_ = lean_nat_sub(v___x_98_, v_startPos_95_);
lean_dec(v___x_98_);
return v___x_99_;
}
else
{
lean_dec(v_absP_96_);
lean_inc(v_x_93_);
return v_x_93_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_prev___boxed(lean_object* v_x_100_, lean_object* v_x_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_Substring_Raw_prev(v_x_100_, v_x_101_);
lean_dec(v_x_101_);
lean_dec_ref(v_x_100_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* lean_substring_prev(lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_str_105_; lean_object* v_startPos_106_; lean_object* v_absP_107_; uint8_t v_decide_108_; 
v_str_105_ = lean_ctor_get(v_a_103_, 0);
lean_inc_ref(v_str_105_);
v_startPos_106_ = lean_ctor_get(v_a_103_, 1);
lean_inc(v_startPos_106_);
lean_dec_ref(v_a_103_);
v_absP_107_ = lean_nat_add(v_startPos_106_, v_a_104_);
v_decide_108_ = lean_nat_dec_eq(v_absP_107_, v_startPos_106_);
if (v_decide_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; 
lean_dec(v_a_104_);
v___x_109_ = lean_string_utf8_prev(v_str_105_, v_absP_107_);
lean_dec(v_absP_107_);
lean_dec_ref(v_str_105_);
v___x_110_ = lean_nat_sub(v___x_109_, v_startPos_106_);
lean_dec(v_startPos_106_);
lean_dec(v___x_109_);
return v___x_110_;
}
else
{
lean_dec(v_absP_107_);
lean_dec(v_startPos_106_);
lean_dec_ref(v_str_105_);
return v_a_104_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_nextn(lean_object* v_x_111_, lean_object* v_x_112_, lean_object* v_x_113_){
_start:
{
lean_object* v_zero_114_; uint8_t v_isZero_115_; 
v_zero_114_ = lean_unsigned_to_nat(0u);
v_isZero_115_ = lean_nat_dec_eq(v_x_112_, v_zero_114_);
if (v_isZero_115_ == 1)
{
lean_dec(v_x_112_);
return v_x_113_;
}
else
{
lean_object* v_str_116_; lean_object* v_startPos_117_; lean_object* v_stopPos_118_; lean_object* v_one_119_; lean_object* v_n_120_; lean_object* v_absP_121_; uint8_t v_decide_122_; 
v_str_116_ = lean_ctor_get(v_x_111_, 0);
v_startPos_117_ = lean_ctor_get(v_x_111_, 1);
v_stopPos_118_ = lean_ctor_get(v_x_111_, 2);
v_one_119_ = lean_unsigned_to_nat(1u);
v_n_120_ = lean_nat_sub(v_x_112_, v_one_119_);
lean_dec(v_x_112_);
v_absP_121_ = lean_nat_add(v_startPos_117_, v_x_113_);
v_decide_122_ = lean_nat_dec_eq(v_absP_121_, v_stopPos_118_);
if (v_decide_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; 
lean_dec(v_x_113_);
v___x_123_ = lean_string_utf8_next(v_str_116_, v_absP_121_);
lean_dec(v_absP_121_);
v___x_124_ = lean_nat_sub(v___x_123_, v_startPos_117_);
lean_dec(v___x_123_);
v_x_112_ = v_n_120_;
v_x_113_ = v___x_124_;
goto _start;
}
else
{
lean_dec(v_absP_121_);
v_x_112_ = v_n_120_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_nextn___boxed(lean_object* v_x_127_, lean_object* v_x_128_, lean_object* v_x_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Substring_Raw_nextn(v_x_127_, v_x_128_, v_x_129_);
lean_dec_ref(v_x_127_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_prevn(lean_object* v_x_131_, lean_object* v_x_132_, lean_object* v_x_133_){
_start:
{
lean_object* v_zero_134_; uint8_t v_isZero_135_; 
v_zero_134_ = lean_unsigned_to_nat(0u);
v_isZero_135_ = lean_nat_dec_eq(v_x_132_, v_zero_134_);
if (v_isZero_135_ == 1)
{
lean_dec(v_x_132_);
return v_x_133_;
}
else
{
lean_object* v_str_136_; lean_object* v_startPos_137_; lean_object* v_one_138_; lean_object* v_n_139_; lean_object* v_absP_140_; uint8_t v_decide_141_; 
v_str_136_ = lean_ctor_get(v_x_131_, 0);
v_startPos_137_ = lean_ctor_get(v_x_131_, 1);
v_one_138_ = lean_unsigned_to_nat(1u);
v_n_139_ = lean_nat_sub(v_x_132_, v_one_138_);
lean_dec(v_x_132_);
v_absP_140_ = lean_nat_add(v_startPos_137_, v_x_133_);
v_decide_141_ = lean_nat_dec_eq(v_absP_140_, v_startPos_137_);
if (v_decide_141_ == 0)
{
lean_object* v___x_142_; lean_object* v___x_143_; 
lean_dec(v_x_133_);
v___x_142_ = lean_string_utf8_prev(v_str_136_, v_absP_140_);
lean_dec(v_absP_140_);
v___x_143_ = lean_nat_sub(v___x_142_, v_startPos_137_);
lean_dec(v___x_142_);
v_x_132_ = v_n_139_;
v_x_133_ = v___x_143_;
goto _start;
}
else
{
lean_dec(v_absP_140_);
v_x_132_ = v_n_139_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_prevn___boxed(lean_object* v_x_146_, lean_object* v_x_147_, lean_object* v_x_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Substring_Raw_prevn(v_x_146_, v_x_147_, v_x_148_);
lean_dec_ref(v_x_146_);
return v_res_149_;
}
}
LEAN_EXPORT uint32_t l_Substring_Raw_front(lean_object* v_s_150_){
_start:
{
lean_object* v_str_151_; lean_object* v_startPos_152_; uint32_t v___x_153_; 
v_str_151_ = lean_ctor_get(v_s_150_, 0);
v_startPos_152_ = lean_ctor_get(v_s_150_, 1);
v___x_153_ = lean_string_utf8_get(v_str_151_, v_startPos_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_front___boxed(lean_object* v_s_154_){
_start:
{
uint32_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = l_Substring_Raw_front(v_s_154_);
lean_dec_ref(v_s_154_);
v_r_156_ = lean_box_uint32(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT uint32_t lean_substring_front(lean_object* v_s_157_){
_start:
{
lean_object* v_str_158_; lean_object* v_startPos_159_; uint32_t v___x_160_; 
v_str_158_ = lean_ctor_get(v_s_157_, 0);
lean_inc_ref(v_str_158_);
v_startPos_159_ = lean_ctor_get(v_s_157_, 1);
lean_inc(v_startPos_159_);
lean_dec_ref(v_s_157_);
v___x_160_ = lean_string_utf8_get(v_str_158_, v_startPos_159_);
lean_dec(v_startPos_159_);
lean_dec_ref(v_str_158_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_frontImpl___boxed(lean_object* v_s_161_){
_start:
{
uint32_t v_res_162_; lean_object* v_r_163_; 
v_res_162_ = lean_substring_front(v_s_161_);
v_r_163_ = lean_box_uint32(v_res_162_);
return v_r_163_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_posOf___lam__0(lean_object* v_stopPos_164_, lean_object* v_startPos_165_, lean_object* v_str_166_, uint32_t v_c_167_, lean_object* v___x_168_, lean_object* v_it_169_, lean_object* v_acc_170_, lean_object* v_hP_171_, lean_object* v_recur_172_){
_start:
{
lean_object* v___x_173_; uint8_t v_decide_174_; 
v___x_173_ = lean_nat_sub(v_stopPos_164_, v_startPos_165_);
v_decide_174_ = lean_nat_dec_eq(v_it_169_, v___x_173_);
lean_dec(v___x_173_);
if (v_decide_174_ == 0)
{
lean_object* v___x_175_; uint32_t v___x_176_; uint8_t v___x_177_; 
v___x_175_ = lean_nat_add(v_startPos_165_, v_it_169_);
v___x_176_ = lean_string_utf8_get_fast(v_str_166_, v___x_175_);
v___x_177_ = lean_uint32_dec_eq(v___x_176_, v_c_167_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
lean_dec(v_it_169_);
v___x_178_ = lean_string_utf8_next_fast(v_str_166_, v___x_175_);
lean_dec(v___x_175_);
v___x_179_ = lean_nat_sub(v___x_178_, v_startPos_165_);
v___x_180_ = lean_apply_4(v_recur_172_, v___x_179_, v___x_168_, lean_box(0), lean_box(0));
return v___x_180_;
}
else
{
lean_object* v___x_181_; 
lean_dec(v___x_175_);
lean_dec_ref(v_recur_172_);
lean_dec(v___x_168_);
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v_it_169_);
return v___x_181_;
}
}
else
{
lean_dec_ref(v_recur_172_);
lean_dec(v_it_169_);
lean_dec(v___x_168_);
lean_inc(v_acc_170_);
return v_acc_170_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_posOf___lam__0___boxed(lean_object* v_stopPos_182_, lean_object* v_startPos_183_, lean_object* v_str_184_, lean_object* v_c_185_, lean_object* v___x_186_, lean_object* v_it_187_, lean_object* v_acc_188_, lean_object* v_hP_189_, lean_object* v_recur_190_){
_start:
{
uint32_t v_c_boxed_191_; lean_object* v_res_192_; 
v_c_boxed_191_ = lean_unbox_uint32(v_c_185_);
lean_dec(v_c_185_);
v_res_192_ = l_Substring_Raw_posOf___lam__0(v_stopPos_182_, v_startPos_183_, v_str_184_, v_c_boxed_191_, v___x_186_, v_it_187_, v_acc_188_, v_hP_189_, v_recur_190_);
lean_dec(v_acc_188_);
lean_dec_ref(v_str_184_);
lean_dec(v_startPos_183_);
lean_dec(v_stopPos_182_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_posOf(lean_object* v_s_193_, uint32_t v_c_194_){
_start:
{
lean_object* v_str_195_; lean_object* v_startPos_196_; lean_object* v_stopPos_197_; uint8_t v___x_198_; 
v_str_195_ = lean_ctor_get(v_s_193_, 0);
lean_inc_ref(v_str_195_);
v_startPos_196_ = lean_ctor_get(v_s_193_, 1);
lean_inc(v_startPos_196_);
v_stopPos_197_ = lean_ctor_get(v_s_193_, 2);
lean_inc(v_stopPos_197_);
lean_dec_ref(v_s_193_);
v___x_198_ = lean_string_is_valid_pos(v_str_195_, v_startPos_196_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; 
lean_dec_ref(v_str_195_);
v___x_199_ = lean_nat_sub(v_stopPos_197_, v_startPos_196_);
lean_dec(v_startPos_196_);
lean_dec(v_stopPos_197_);
return v___x_199_;
}
else
{
uint8_t v___x_200_; 
v___x_200_ = lean_string_is_valid_pos(v_str_195_, v_stopPos_197_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; 
lean_dec_ref(v_str_195_);
v___x_201_ = lean_nat_sub(v_stopPos_197_, v_startPos_196_);
lean_dec(v_startPos_196_);
lean_dec(v_stopPos_197_);
return v___x_201_;
}
else
{
uint8_t v___x_202_; 
v___x_202_ = lean_nat_dec_le(v_startPos_196_, v_stopPos_197_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; 
lean_dec_ref(v_str_195_);
v___x_203_ = lean_nat_sub(v_stopPos_197_, v_startPos_196_);
lean_dec(v_startPos_196_);
lean_dec(v_stopPos_197_);
return v___x_203_;
}
else
{
lean_object* v_searcher_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___f_207_; lean_object* v___x_208_; 
v_searcher_204_ = lean_unsigned_to_nat(0u);
v___x_205_ = lean_box(0);
v___x_206_ = lean_box_uint32(v_c_194_);
lean_inc(v_startPos_196_);
lean_inc(v_stopPos_197_);
v___f_207_ = lean_alloc_closure((void*)(l_Substring_Raw_posOf___lam__0___boxed), 9, 5);
lean_closure_set(v___f_207_, 0, v_stopPos_197_);
lean_closure_set(v___f_207_, 1, v_startPos_196_);
lean_closure_set(v___f_207_, 2, v_str_195_);
lean_closure_set(v___f_207_, 3, v___x_206_);
lean_closure_set(v___f_207_, 4, v___x_205_);
v___x_208_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_207_, v_searcher_204_, v___x_205_, lean_box(0));
if (lean_obj_tag(v___x_208_) == 0)
{
lean_object* v___x_209_; 
v___x_209_ = lean_nat_sub(v_stopPos_197_, v_startPos_196_);
lean_dec(v_startPos_196_);
lean_dec(v_stopPos_197_);
return v___x_209_;
}
else
{
lean_object* v_val_210_; 
lean_dec(v_stopPos_197_);
lean_dec(v_startPos_196_);
v_val_210_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_208_, 1);
return v_val_210_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_posOf___boxed(lean_object* v_s_211_, lean_object* v_c_212_){
_start:
{
uint32_t v_c_boxed_213_; lean_object* v_res_214_; 
v_c_boxed_213_ = lean_unbox_uint32(v_c_212_);
lean_dec(v_c_212_);
v_res_214_ = l_Substring_Raw_posOf(v_s_211_, v_c_boxed_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_drop(lean_object* v_x_215_, lean_object* v_x_216_){
_start:
{
lean_object* v_str_217_; lean_object* v_startPos_218_; lean_object* v_stopPos_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_229_; 
v_str_217_ = lean_ctor_get(v_x_215_, 0);
lean_inc_ref(v_str_217_);
v_startPos_218_ = lean_ctor_get(v_x_215_, 1);
lean_inc(v_startPos_218_);
v_stopPos_219_ = lean_ctor_get(v_x_215_, 2);
lean_inc(v_stopPos_219_);
v___x_220_ = lean_unsigned_to_nat(0u);
v___x_221_ = l_Substring_Raw_nextn(v_x_215_, v_x_216_, v___x_220_);
v_isSharedCheck_229_ = !lean_is_exclusive(v_x_215_);
if (v_isSharedCheck_229_ == 0)
{
lean_object* v_unused_230_; lean_object* v_unused_231_; lean_object* v_unused_232_; 
v_unused_230_ = lean_ctor_get(v_x_215_, 2);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_x_215_, 1);
lean_dec(v_unused_231_);
v_unused_232_ = lean_ctor_get(v_x_215_, 0);
lean_dec(v_unused_232_);
v___x_223_ = v_x_215_;
v_isShared_224_ = v_isSharedCheck_229_;
goto v_resetjp_222_;
}
else
{
lean_dec(v_x_215_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_229_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_225_ = lean_nat_add(v_startPos_218_, v___x_221_);
lean_dec(v___x_221_);
lean_dec(v_startPos_218_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_225_);
v___x_227_ = v___x_223_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v_str_217_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_228_, 2, v_stopPos_219_);
v___x_227_ = v_reuseFailAlloc_228_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
return v___x_227_;
}
}
}
}
LEAN_EXPORT lean_object* lean_substring_drop(lean_object* v_a_233_, lean_object* v_a_234_){
_start:
{
lean_object* v_str_235_; lean_object* v_startPos_236_; lean_object* v_stopPos_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_247_; 
v_str_235_ = lean_ctor_get(v_a_233_, 0);
lean_inc_ref(v_str_235_);
v_startPos_236_ = lean_ctor_get(v_a_233_, 1);
lean_inc(v_startPos_236_);
v_stopPos_237_ = lean_ctor_get(v_a_233_, 2);
lean_inc(v_stopPos_237_);
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = l_Substring_Raw_nextn(v_a_233_, v_a_234_, v___x_238_);
v_isSharedCheck_247_ = !lean_is_exclusive(v_a_233_);
if (v_isSharedCheck_247_ == 0)
{
lean_object* v_unused_248_; lean_object* v_unused_249_; lean_object* v_unused_250_; 
v_unused_248_ = lean_ctor_get(v_a_233_, 2);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_a_233_, 1);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_a_233_, 0);
lean_dec(v_unused_250_);
v___x_241_ = v_a_233_;
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
else
{
lean_dec(v_a_233_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = lean_nat_add(v_startPos_236_, v___x_239_);
lean_dec(v___x_239_);
lean_dec(v_startPos_236_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v___x_243_);
v___x_245_ = v___x_241_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_str_235_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_stopPos_237_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropRight(lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
lean_object* v_str_253_; lean_object* v_startPos_254_; lean_object* v_stopPos_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_265_; 
v_str_253_ = lean_ctor_get(v_x_251_, 0);
lean_inc_ref(v_str_253_);
v_startPos_254_ = lean_ctor_get(v_x_251_, 1);
lean_inc(v_startPos_254_);
v_stopPos_255_ = lean_ctor_get(v_x_251_, 2);
v___x_256_ = lean_nat_sub(v_stopPos_255_, v_startPos_254_);
v___x_257_ = l_Substring_Raw_prevn(v_x_251_, v_x_252_, v___x_256_);
v_isSharedCheck_265_ = !lean_is_exclusive(v_x_251_);
if (v_isSharedCheck_265_ == 0)
{
lean_object* v_unused_266_; lean_object* v_unused_267_; lean_object* v_unused_268_; 
v_unused_266_ = lean_ctor_get(v_x_251_, 2);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_x_251_, 1);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_x_251_, 0);
lean_dec(v_unused_268_);
v___x_259_ = v_x_251_;
v_isShared_260_ = v_isSharedCheck_265_;
goto v_resetjp_258_;
}
else
{
lean_dec(v_x_251_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_265_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_261_ = lean_nat_add(v_startPos_254_, v___x_257_);
lean_dec(v___x_257_);
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 2, v___x_261_);
v___x_263_ = v___x_259_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_str_253_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_startPos_254_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_take(lean_object* v_x_269_, lean_object* v_x_270_){
_start:
{
lean_object* v_str_271_; lean_object* v_startPos_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_282_; 
v_str_271_ = lean_ctor_get(v_x_269_, 0);
lean_inc_ref(v_str_271_);
v_startPos_272_ = lean_ctor_get(v_x_269_, 1);
lean_inc(v_startPos_272_);
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = l_Substring_Raw_nextn(v_x_269_, v_x_270_, v___x_273_);
v_isSharedCheck_282_ = !lean_is_exclusive(v_x_269_);
if (v_isSharedCheck_282_ == 0)
{
lean_object* v_unused_283_; lean_object* v_unused_284_; lean_object* v_unused_285_; 
v_unused_283_ = lean_ctor_get(v_x_269_, 2);
lean_dec(v_unused_283_);
v_unused_284_ = lean_ctor_get(v_x_269_, 1);
lean_dec(v_unused_284_);
v_unused_285_ = lean_ctor_get(v_x_269_, 0);
lean_dec(v_unused_285_);
v___x_276_ = v_x_269_;
v_isShared_277_ = v_isSharedCheck_282_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_x_269_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_282_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_278_ = lean_nat_add(v_startPos_272_, v___x_274_);
lean_dec(v___x_274_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 2, v___x_278_);
v___x_280_ = v___x_276_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_str_271_);
lean_ctor_set(v_reuseFailAlloc_281_, 1, v_startPos_272_);
lean_ctor_set(v_reuseFailAlloc_281_, 2, v___x_278_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRight(lean_object* v_x_286_, lean_object* v_x_287_){
_start:
{
lean_object* v_str_288_; lean_object* v_startPos_289_; lean_object* v_stopPos_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_300_; 
v_str_288_ = lean_ctor_get(v_x_286_, 0);
lean_inc_ref(v_str_288_);
v_startPos_289_ = lean_ctor_get(v_x_286_, 1);
lean_inc(v_startPos_289_);
v_stopPos_290_ = lean_ctor_get(v_x_286_, 2);
lean_inc(v_stopPos_290_);
v___x_291_ = lean_nat_sub(v_stopPos_290_, v_startPos_289_);
v___x_292_ = l_Substring_Raw_prevn(v_x_286_, v_x_287_, v___x_291_);
v_isSharedCheck_300_ = !lean_is_exclusive(v_x_286_);
if (v_isSharedCheck_300_ == 0)
{
lean_object* v_unused_301_; lean_object* v_unused_302_; lean_object* v_unused_303_; 
v_unused_301_ = lean_ctor_get(v_x_286_, 2);
lean_dec(v_unused_301_);
v_unused_302_ = lean_ctor_get(v_x_286_, 1);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_x_286_, 0);
lean_dec(v_unused_303_);
v___x_294_ = v_x_286_;
v_isShared_295_ = v_isSharedCheck_300_;
goto v_resetjp_293_;
}
else
{
lean_dec(v_x_286_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_300_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_296_; lean_object* v___x_298_; 
v___x_296_ = lean_nat_add(v_startPos_289_, v___x_292_);
lean_dec(v___x_292_);
lean_dec(v_startPos_289_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 1, v___x_296_);
v___x_298_ = v___x_294_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_str_288_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_299_, 2, v_stopPos_290_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_atEnd(lean_object* v_x_304_, lean_object* v_x_305_){
_start:
{
lean_object* v_startPos_306_; lean_object* v_stopPos_307_; lean_object* v___x_308_; uint8_t v_decide_309_; 
v_startPos_306_ = lean_ctor_get(v_x_304_, 1);
v_stopPos_307_ = lean_ctor_get(v_x_304_, 2);
v___x_308_ = lean_nat_add(v_startPos_306_, v_x_305_);
v_decide_309_ = lean_nat_dec_eq(v___x_308_, v_stopPos_307_);
lean_dec(v___x_308_);
return v_decide_309_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_atEnd___boxed(lean_object* v_x_310_, lean_object* v_x_311_){
_start:
{
uint8_t v_res_312_; lean_object* v_r_313_; 
v_res_312_ = l_Substring_Raw_atEnd(v_x_310_, v_x_311_);
lean_dec(v_x_311_);
lean_dec_ref(v_x_310_);
v_r_313_ = lean_box(v_res_312_);
return v_r_313_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_extract(lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v_x_320_){
_start:
{
lean_object* v_str_321_; lean_object* v_startPos_322_; lean_object* v_stopPos_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_341_; 
v_str_321_ = lean_ctor_get(v_x_318_, 0);
v_startPos_322_ = lean_ctor_get(v_x_318_, 1);
v_stopPos_323_ = lean_ctor_get(v_x_318_, 2);
v_isSharedCheck_341_ = !lean_is_exclusive(v_x_318_);
if (v_isSharedCheck_341_ == 0)
{
v___x_325_ = v_x_318_;
v_isShared_326_ = v_isSharedCheck_341_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_stopPos_323_);
lean_inc(v_startPos_322_);
lean_inc(v_str_321_);
lean_dec(v_x_318_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_341_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___y_328_; uint8_t v___x_337_; 
v___x_337_ = lean_nat_dec_le(v_x_320_, v_x_319_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_338_ = lean_nat_add(v_startPos_322_, v_x_319_);
v___x_339_ = lean_nat_dec_le(v_stopPos_323_, v___x_338_);
if (v___x_339_ == 0)
{
v___y_328_ = v___x_338_;
goto v___jp_327_;
}
else
{
lean_dec(v___x_338_);
lean_inc(v_stopPos_323_);
v___y_328_ = v_stopPos_323_;
goto v___jp_327_;
}
}
else
{
lean_object* v___x_340_; 
lean_del_object(v___x_325_);
lean_dec(v_stopPos_323_);
lean_dec(v_startPos_322_);
lean_dec_ref(v_str_321_);
v___x_340_ = ((lean_object*)(l_Substring_Raw_extract___closed__1));
return v___x_340_;
}
v___jp_327_:
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = lean_nat_add(v_startPos_322_, v_x_320_);
lean_dec(v_startPos_322_);
v___x_330_ = lean_nat_dec_le(v_stopPos_323_, v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_332_; 
lean_dec(v_stopPos_323_);
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 2, v___x_329_);
lean_ctor_set(v___x_325_, 1, v___y_328_);
v___x_332_ = v___x_325_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_str_321_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v___y_328_);
lean_ctor_set(v_reuseFailAlloc_333_, 2, v___x_329_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
else
{
lean_object* v___x_335_; 
lean_dec(v___x_329_);
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 1, v___y_328_);
v___x_335_ = v___x_325_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_str_321_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v___y_328_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v_stopPos_323_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_extract___boxed(lean_object* v_x_342_, lean_object* v_x_343_, lean_object* v_x_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Substring_Raw_extract(v_x_342_, v_x_343_, v_x_344_);
lean_dec(v_x_344_);
lean_dec(v_x_343_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* lean_substring_extract(lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v_str_349_; lean_object* v_startPos_350_; lean_object* v_stopPos_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_369_; 
v_str_349_ = lean_ctor_get(v_a_346_, 0);
v_startPos_350_ = lean_ctor_get(v_a_346_, 1);
v_stopPos_351_ = lean_ctor_get(v_a_346_, 2);
v_isSharedCheck_369_ = !lean_is_exclusive(v_a_346_);
if (v_isSharedCheck_369_ == 0)
{
v___x_353_ = v_a_346_;
v_isShared_354_ = v_isSharedCheck_369_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_stopPos_351_);
lean_inc(v_startPos_350_);
lean_inc(v_str_349_);
lean_dec(v_a_346_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_369_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___y_356_; uint8_t v___x_365_; 
v___x_365_ = lean_nat_dec_le(v_a_348_, v_a_347_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; uint8_t v___x_367_; 
v___x_366_ = lean_nat_add(v_startPos_350_, v_a_347_);
lean_dec(v_a_347_);
v___x_367_ = lean_nat_dec_le(v_stopPos_351_, v___x_366_);
if (v___x_367_ == 0)
{
v___y_356_ = v___x_366_;
goto v___jp_355_;
}
else
{
lean_dec(v___x_366_);
lean_inc(v_stopPos_351_);
v___y_356_ = v_stopPos_351_;
goto v___jp_355_;
}
}
else
{
lean_object* v___x_368_; 
lean_del_object(v___x_353_);
lean_dec(v_stopPos_351_);
lean_dec(v_startPos_350_);
lean_dec_ref(v_str_349_);
lean_dec(v_a_348_);
lean_dec(v_a_347_);
v___x_368_ = ((lean_object*)(l_Substring_Raw_extract___closed__1));
return v___x_368_;
}
v___jp_355_:
{
lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_357_ = lean_nat_add(v_startPos_350_, v_a_348_);
lean_dec(v_a_348_);
lean_dec(v_startPos_350_);
v___x_358_ = lean_nat_dec_le(v_stopPos_351_, v___x_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_360_; 
lean_dec(v_stopPos_351_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 2, v___x_357_);
lean_ctor_set(v___x_353_, 1, v___y_356_);
v___x_360_ = v___x_353_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v_str_349_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v___y_356_);
lean_ctor_set(v_reuseFailAlloc_361_, 2, v___x_357_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
else
{
lean_object* v___x_363_; 
lean_dec(v___x_357_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v___y_356_);
v___x_363_ = v___x_353_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_str_349_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v___y_356_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v_stopPos_351_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg(lean_object* v_sep_375_){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_376_ = lean_unsigned_to_nat(0u);
v___x_377_ = lean_string_utf8_byte_size(v_sep_375_);
v___x_378_ = lean_nat_dec_eq(v___x_377_, v___x_376_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_379_, 0, v_sep_375_);
lean_ctor_set(v___x_379_, 1, v___x_376_);
lean_ctor_set(v___x_379_, 2, v___x_377_);
v___x_380_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_379_);
v___x_381_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_381_, 0, v___x_379_);
lean_ctor_set(v___x_381_, 1, v___x_380_);
lean_ctor_set(v___x_381_, 2, v___x_376_);
lean_ctor_set(v___x_381_, 3, v___x_376_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_376_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
return v___x_382_;
}
else
{
lean_object* v___x_383_; 
lean_dec_ref(v_sep_375_);
v___x_383_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg___closed__1));
return v___x_383_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0(lean_object* v_sep_384_, lean_object* v_s_385_){
_start:
{
lean_object* v___x_386_; 
v___x_386_ = l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg(v_sep_384_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___boxed(lean_object* v_sep_387_, lean_object* v_s_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0(v_sep_387_, v_s_388_);
lean_dec_ref(v_s_388_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(lean_object* v___x_390_, lean_object* v___x_391_, lean_object* v___x_392_, lean_object* v___x_393_, lean_object* v_a_394_, lean_object* v_b_395_){
_start:
{
lean_object* v_it_397_; lean_object* v_startInclusive_398_; lean_object* v_endExclusive_399_; 
if (lean_obj_tag(v_a_394_) == 0)
{
lean_object* v_currPos_405_; lean_object* v_searcher_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_517_; 
v_currPos_405_ = lean_ctor_get(v_a_394_, 0);
v_searcher_406_ = lean_ctor_get(v_a_394_, 1);
v_isSharedCheck_517_ = !lean_is_exclusive(v_a_394_);
if (v_isSharedCheck_517_ == 0)
{
v___x_408_ = v_a_394_;
v_isShared_409_ = v_isSharedCheck_517_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_searcher_406_);
lean_inc(v_currPos_405_);
lean_dec(v_a_394_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_517_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v_it_411_; lean_object* v_it_417_; lean_object* v_startPos_418_; lean_object* v_endPos_419_; 
switch(lean_obj_tag(v_searcher_406_))
{
case 0:
{
lean_object* v_pos_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_445_; 
lean_del_object(v___x_408_);
v_pos_433_ = lean_ctor_get(v_searcher_406_, 0);
v_isSharedCheck_445_ = !lean_is_exclusive(v_searcher_406_);
if (v_isSharedCheck_445_ == 0)
{
v___x_435_ = v_searcher_406_;
v_isShared_436_ = v_isSharedCheck_445_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_pos_433_);
lean_dec(v_searcher_406_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_445_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v_startInclusive_437_; lean_object* v_endExclusive_438_; lean_object* v___x_439_; uint8_t v_decide_440_; 
v_startInclusive_437_ = lean_ctor_get(v___x_392_, 1);
v_endExclusive_438_ = lean_ctor_get(v___x_392_, 2);
v___x_439_ = lean_nat_sub(v_endExclusive_438_, v_startInclusive_437_);
v_decide_440_ = lean_nat_dec_eq(v_pos_433_, v___x_439_);
lean_dec(v___x_439_);
if (v_decide_440_ == 0)
{
lean_object* v___x_442_; 
lean_inc(v_pos_433_);
if (v_isShared_436_ == 0)
{
lean_ctor_set_tag(v___x_435_, 1);
v___x_442_ = v___x_435_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_pos_433_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
lean_inc(v_pos_433_);
v_it_417_ = v___x_442_;
v_startPos_418_ = v_pos_433_;
v_endPos_419_ = v_pos_433_;
goto v___jp_416_;
}
}
else
{
lean_object* v___x_444_; 
lean_del_object(v___x_435_);
v___x_444_ = lean_box(3);
lean_inc(v_pos_433_);
v_it_417_ = v___x_444_;
v_startPos_418_ = v_pos_433_;
v_endPos_419_ = v_pos_433_;
goto v___jp_416_;
}
}
}
case 1:
{
lean_object* v_pos_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_456_; 
v_pos_446_ = lean_ctor_get(v_searcher_406_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v_searcher_406_);
if (v_isSharedCheck_456_ == 0)
{
v___x_448_ = v_searcher_406_;
v_isShared_449_ = v_isSharedCheck_456_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_pos_446_);
lean_dec(v_searcher_406_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_456_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_454_; 
v___x_450_ = lean_nat_add(v___x_390_, v_pos_446_);
lean_dec(v_pos_446_);
v___x_451_ = lean_string_utf8_next_fast(v___x_391_, v___x_450_);
lean_dec(v___x_450_);
v___x_452_ = lean_nat_sub(v___x_451_, v___x_390_);
if (v_isShared_449_ == 0)
{
lean_ctor_set_tag(v___x_448_, 0);
lean_ctor_set(v___x_448_, 0, v___x_452_);
v___x_454_ = v___x_448_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_452_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
v_it_411_ = v___x_454_;
goto v___jp_410_;
}
}
}
case 2:
{
lean_object* v_needle_457_; lean_object* v_table_458_; lean_object* v_stackPos_459_; lean_object* v_needlePos_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_516_; 
v_needle_457_ = lean_ctor_get(v_searcher_406_, 0);
v_table_458_ = lean_ctor_get(v_searcher_406_, 1);
v_stackPos_459_ = lean_ctor_get(v_searcher_406_, 2);
v_needlePos_460_ = lean_ctor_get(v_searcher_406_, 3);
v_isSharedCheck_516_ = !lean_is_exclusive(v_searcher_406_);
if (v_isSharedCheck_516_ == 0)
{
v___x_462_ = v_searcher_406_;
v_isShared_463_ = v_isSharedCheck_516_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_needlePos_460_);
lean_inc(v_stackPos_459_);
lean_inc(v_table_458_);
lean_inc(v_needle_457_);
lean_dec(v_searcher_406_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_516_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v_str_464_; lean_object* v_startInclusive_465_; lean_object* v_endExclusive_466_; lean_object* v_basePos_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v_str_464_ = lean_ctor_get(v_needle_457_, 0);
v_startInclusive_465_ = lean_ctor_get(v_needle_457_, 1);
v_endExclusive_466_ = lean_ctor_get(v_needle_457_, 2);
v_basePos_467_ = lean_nat_sub(v_stackPos_459_, v_needlePos_460_);
v___x_468_ = lean_nat_sub(v_endExclusive_466_, v_startInclusive_465_);
v___x_469_ = lean_nat_add(v_basePos_467_, v___x_468_);
v___x_470_ = lean_nat_sub(v___x_393_, v___x_390_);
v___x_471_ = lean_nat_dec_le(v___x_469_, v___x_470_);
lean_dec(v___x_469_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; 
lean_dec(v___x_468_);
lean_del_object(v___x_462_);
lean_dec(v_needlePos_460_);
lean_dec(v_stackPos_459_);
lean_dec_ref(v_table_458_);
lean_dec_ref(v_needle_457_);
v___x_472_ = lean_unsigned_to_nat(1u);
v___x_473_ = lean_nat_add(v_basePos_467_, v___x_472_);
lean_dec(v_basePos_467_);
v___x_474_ = lean_nat_dec_le(v___x_473_, v___x_470_);
lean_dec(v___x_470_);
lean_dec(v___x_473_);
if (v___x_474_ == 0)
{
lean_del_object(v___x_408_);
goto v___jp_430_;
}
else
{
lean_object* v___x_475_; 
v___x_475_ = lean_box(3);
v_it_411_ = v___x_475_;
goto v___jp_410_;
}
}
else
{
lean_object* v___x_476_; uint8_t v_stackByte_477_; lean_object* v___x_478_; uint8_t v_patByte_479_; uint8_t v___x_480_; 
lean_dec(v___x_470_);
lean_dec(v_basePos_467_);
v___x_476_ = lean_nat_add(v___x_390_, v_stackPos_459_);
v_stackByte_477_ = lean_string_get_byte_fast(v___x_391_, v___x_476_);
v___x_478_ = lean_nat_add(v_startInclusive_465_, v_needlePos_460_);
v_patByte_479_ = lean_string_get_byte_fast(v_str_464_, v___x_478_);
v___x_480_ = lean_uint8_dec_eq(v_stackByte_477_, v_patByte_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; uint8_t v_decide_482_; 
lean_dec(v___x_468_);
v___x_481_ = lean_unsigned_to_nat(0u);
v_decide_482_ = lean_nat_dec_eq(v_needlePos_460_, v___x_481_);
if (v_decide_482_ == 0)
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v_newNeedlePos_485_; uint8_t v___x_486_; 
v___x_483_ = lean_unsigned_to_nat(1u);
v___x_484_ = lean_nat_sub(v_needlePos_460_, v___x_483_);
lean_dec(v_needlePos_460_);
v_newNeedlePos_485_ = lean_array_fget_borrowed(v_table_458_, v___x_484_);
lean_dec(v___x_484_);
v___x_486_ = lean_nat_dec_eq(v_newNeedlePos_485_, v___x_481_);
if (v___x_486_ == 0)
{
lean_object* v___x_488_; 
lean_inc(v_newNeedlePos_485_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v_newNeedlePos_485_);
v___x_488_ = v___x_462_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_stackPos_459_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_newNeedlePos_485_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
v_it_411_ = v___x_488_;
goto v___jp_410_;
}
}
else
{
lean_object* v_nextStackPos_490_; lean_object* v___x_492_; 
v_nextStackPos_490_ = l_String_Slice_posGE___redArg(v___x_392_, v_stackPos_459_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v___x_481_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_490_);
v___x_492_ = v___x_462_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_nextStackPos_490_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v___x_481_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
v_it_411_ = v___x_492_;
goto v___jp_410_;
}
}
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v_nextStackPos_496_; lean_object* v___x_498_; 
lean_dec(v_needlePos_460_);
v___x_494_ = lean_unsigned_to_nat(1u);
v___x_495_ = lean_nat_add(v_stackPos_459_, v___x_494_);
lean_dec(v_stackPos_459_);
v_nextStackPos_496_ = l_String_Slice_posGE___redArg(v___x_392_, v___x_495_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v___x_481_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_496_);
v___x_498_ = v___x_462_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_499_, 2, v_nextStackPos_496_);
lean_ctor_set(v_reuseFailAlloc_499_, 3, v___x_481_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
v_it_411_ = v___x_498_;
goto v___jp_410_;
}
}
}
else
{
lean_object* v___x_500_; lean_object* v_nextStackPos_501_; lean_object* v_nextNeedlePos_502_; uint8_t v_decide_503_; 
lean_del_object(v___x_408_);
v___x_500_ = lean_unsigned_to_nat(1u);
v_nextStackPos_501_ = lean_nat_add(v_stackPos_459_, v___x_500_);
lean_dec(v_stackPos_459_);
v_nextNeedlePos_502_ = lean_nat_add(v_needlePos_460_, v___x_500_);
lean_dec(v_needlePos_460_);
v_decide_503_ = lean_nat_dec_eq(v_nextNeedlePos_502_, v___x_468_);
lean_dec(v___x_468_);
if (v_decide_503_ == 0)
{
lean_object* v___x_505_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v_nextNeedlePos_502_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_501_);
v___x_505_ = v___x_462_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_508_, 2, v_nextStackPos_501_);
lean_ctor_set(v_reuseFailAlloc_508_, 3, v_nextNeedlePos_502_);
v___x_505_ = v_reuseFailAlloc_508_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
lean_object* v___x_506_; 
v___x_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_506_, 0, v_currPos_405_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
v_a_394_ = v___x_506_;
goto _start;
}
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_514_; 
v___x_509_ = lean_nat_sub(v_nextStackPos_501_, v_nextNeedlePos_502_);
lean_dec(v_nextNeedlePos_502_);
v___x_510_ = l_String_Slice_pos_x21(v___x_392_, v___x_509_);
lean_dec(v___x_509_);
v___x_511_ = l_String_Slice_pos_x21(v___x_392_, v_nextStackPos_501_);
v___x_512_ = lean_unsigned_to_nat(0u);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v___x_512_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_501_);
v___x_514_ = v___x_462_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_515_, 2, v_nextStackPos_501_);
lean_ctor_set(v_reuseFailAlloc_515_, 3, v___x_512_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
v_it_417_ = v___x_514_;
v_startPos_418_ = v___x_510_;
v_endPos_419_ = v___x_511_;
goto v___jp_416_;
}
}
}
}
}
}
default: 
{
lean_del_object(v___x_408_);
goto v___jp_430_;
}
}
v___jp_410_:
{
lean_object* v___x_413_; 
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 1, v_it_411_);
v___x_413_ = v___x_408_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v_currPos_405_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v_it_411_);
v___x_413_ = v_reuseFailAlloc_415_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
v_a_394_ = v___x_413_;
goto _start;
}
}
v___jp_416_:
{
lean_object* v_slice_420_; lean_object* v_startInclusive_421_; lean_object* v_endExclusive_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_429_; 
v_slice_420_ = l_String_Slice_subslice_x21(v___x_392_, v_currPos_405_, v_startPos_418_);
v_startInclusive_421_ = lean_ctor_get(v_slice_420_, 0);
v_endExclusive_422_ = lean_ctor_get(v_slice_420_, 1);
v_isSharedCheck_429_ = !lean_is_exclusive(v_slice_420_);
if (v_isSharedCheck_429_ == 0)
{
v___x_424_ = v_slice_420_;
v_isShared_425_ = v_isSharedCheck_429_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_endExclusive_422_);
lean_inc(v_startInclusive_421_);
lean_dec(v_slice_420_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_429_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v_nextIt_427_; 
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 1, v_it_417_);
lean_ctor_set(v___x_424_, 0, v_endPos_419_);
v_nextIt_427_ = v___x_424_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v_endPos_419_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v_it_417_);
v_nextIt_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
v_it_397_ = v_nextIt_427_;
v_startInclusive_398_ = v_startInclusive_421_;
v_endExclusive_399_ = v_endExclusive_422_;
goto v___jp_396_;
}
}
}
v___jp_430_:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_nat_sub(v___x_393_, v___x_390_);
v___x_432_ = lean_box(1);
v_it_397_ = v___x_432_;
v_startInclusive_398_ = v_currPos_405_;
v_endExclusive_399_ = v___x_431_;
goto v___jp_396_;
}
}
}
else
{
lean_dec_ref(v___x_391_);
return v_b_395_;
}
v___jp_396_:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_400_ = lean_nat_add(v___x_390_, v_startInclusive_398_);
lean_dec(v_startInclusive_398_);
v___x_401_ = lean_nat_add(v___x_390_, v_endExclusive_399_);
lean_dec(v_endExclusive_399_);
lean_inc_ref(v___x_391_);
v___x_402_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_402_, 0, v___x_391_);
lean_ctor_set(v___x_402_, 1, v___x_400_);
lean_ctor_set(v___x_402_, 2, v___x_401_);
v___x_403_ = lean_array_push(v_b_395_, v___x_402_);
v_a_394_ = v_it_397_;
v_b_395_ = v___x_403_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg___boxed(lean_object* v___x_518_, lean_object* v___x_519_, lean_object* v___x_520_, lean_object* v___x_521_, lean_object* v_a_522_, lean_object* v_b_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(v___x_518_, v___x_519_, v___x_520_, v___x_521_, v_a_522_, v_b_523_);
lean_dec(v___x_521_);
lean_dec_ref(v___x_520_);
lean_dec(v___x_518_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Substring_Raw_splitOn_spec__2(lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
if (lean_obj_tag(v_a_525_) == 0)
{
lean_object* v___x_527_; 
v___x_527_ = l_List_reverse___redArg(v_a_526_);
return v___x_527_;
}
else
{
lean_object* v_head_528_; lean_object* v_tail_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_547_; 
v_head_528_ = lean_ctor_get(v_a_525_, 0);
v_tail_529_ = lean_ctor_get(v_a_525_, 1);
v_isSharedCheck_547_ = !lean_is_exclusive(v_a_525_);
if (v_isSharedCheck_547_ == 0)
{
v___x_531_ = v_a_525_;
v_isShared_532_ = v_isSharedCheck_547_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_tail_529_);
lean_inc(v_head_528_);
lean_dec(v_a_525_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_547_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v_str_533_; lean_object* v_startInclusive_534_; lean_object* v_endExclusive_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_546_; 
v_str_533_ = lean_ctor_get(v_head_528_, 0);
v_startInclusive_534_ = lean_ctor_get(v_head_528_, 1);
v_endExclusive_535_ = lean_ctor_get(v_head_528_, 2);
v_isSharedCheck_546_ = !lean_is_exclusive(v_head_528_);
if (v_isSharedCheck_546_ == 0)
{
v___x_537_ = v_head_528_;
v_isShared_538_ = v_isSharedCheck_546_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_endExclusive_535_);
lean_inc(v_startInclusive_534_);
lean_inc(v_str_533_);
lean_dec(v_head_528_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_546_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_540_; 
if (v_isShared_538_ == 0)
{
v___x_540_ = v___x_537_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_str_533_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_startInclusive_534_);
lean_ctor_set(v_reuseFailAlloc_545_, 2, v_endExclusive_535_);
v___x_540_ = v_reuseFailAlloc_545_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
lean_object* v___x_542_; 
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 1, v_a_526_);
lean_ctor_set(v___x_531_, 0, v___x_540_);
v___x_542_ = v___x_531_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_540_);
lean_ctor_set(v_reuseFailAlloc_544_, 1, v_a_526_);
v___x_542_ = v_reuseFailAlloc_544_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
v_a_525_ = v_tail_529_;
v_a_526_ = v___x_542_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_splitOn(lean_object* v_s_550_, lean_object* v_sep_551_){
_start:
{
lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_555_ = ((lean_object*)(l_Substring_Raw_extract___closed__0));
v___x_556_ = lean_string_dec_eq(v_sep_551_, v___x_555_);
if (v___x_556_ == 0)
{
lean_object* v_str_557_; lean_object* v_startPos_558_; lean_object* v_stopPos_559_; uint8_t v___x_560_; 
v_str_557_ = lean_ctor_get(v_s_550_, 0);
v_startPos_558_ = lean_ctor_get(v_s_550_, 1);
v_stopPos_559_ = lean_ctor_get(v_s_550_, 2);
v___x_560_ = lean_string_is_valid_pos(v_str_557_, v_startPos_558_);
if (v___x_560_ == 0)
{
lean_dec_ref(v_sep_551_);
goto v___jp_552_;
}
else
{
uint8_t v___x_561_; 
v___x_561_ = lean_string_is_valid_pos(v_str_557_, v_stopPos_559_);
if (v___x_561_ == 0)
{
lean_dec_ref(v_sep_551_);
goto v___jp_552_;
}
else
{
uint8_t v___x_562_; 
v___x_562_ = lean_nat_dec_le(v_startPos_558_, v_stopPos_559_);
if (v___x_562_ == 0)
{
lean_dec_ref(v_sep_551_);
goto v___jp_552_;
}
else
{
lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_575_; 
lean_inc(v_stopPos_559_);
lean_inc(v_startPos_558_);
lean_inc_ref(v_str_557_);
v_isSharedCheck_575_ = !lean_is_exclusive(v_s_550_);
if (v_isSharedCheck_575_ == 0)
{
lean_object* v_unused_576_; lean_object* v_unused_577_; lean_object* v_unused_578_; 
v_unused_576_ = lean_ctor_get(v_s_550_, 2);
lean_dec(v_unused_576_);
v_unused_577_ = lean_ctor_get(v_s_550_, 1);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_s_550_, 0);
lean_dec(v_unused_578_);
v___x_564_ = v_s_550_;
v_isShared_565_ = v_isSharedCheck_575_;
goto v_resetjp_563_;
}
else
{
lean_dec(v_s_550_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_575_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_567_; 
lean_inc(v_stopPos_559_);
lean_inc(v_startPos_558_);
lean_inc_ref(v_str_557_);
if (v_isShared_565_ == 0)
{
v___x_567_ = v___x_564_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_str_557_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_startPos_558_);
lean_ctor_set(v_reuseFailAlloc_574_, 2, v_stopPos_559_);
v___x_567_ = v_reuseFailAlloc_574_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_568_ = l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg(v_sep_551_);
v___x_569_ = ((lean_object*)(l_Substring_Raw_splitOn___closed__0));
v___x_570_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(v_startPos_558_, v_str_557_, v___x_567_, v_stopPos_559_, v___x_568_, v___x_569_);
lean_dec(v_stopPos_559_);
lean_dec_ref(v___x_567_);
lean_dec(v_startPos_558_);
v___x_571_ = lean_array_to_list(v___x_570_);
v___x_572_ = lean_box(0);
v___x_573_ = l_List_mapTR_loop___at___00Substring_Raw_splitOn_spec__2(v___x_571_, v___x_572_);
return v___x_573_;
}
}
}
}
}
}
else
{
lean_object* v___x_579_; lean_object* v___x_580_; 
lean_dec_ref(v_sep_551_);
v___x_579_ = lean_box(0);
v___x_580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_580_, 0, v_s_550_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
return v___x_580_;
}
v___jp_552_:
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = lean_box(0);
v___x_554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_554_, 0, v_s_550_);
lean_ctor_set(v___x_554_, 1, v___x_553_);
return v___x_554_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1(lean_object* v___x_581_, lean_object* v___x_582_, lean_object* v_sep_583_, lean_object* v___x_584_, lean_object* v___x_585_, lean_object* v_inst_586_, lean_object* v_R_587_, lean_object* v_a_588_, lean_object* v_b_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(v___x_581_, v___x_582_, v___x_584_, v___x_585_, v_a_588_, v_b_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___boxed(lean_object* v___x_591_, lean_object* v___x_592_, lean_object* v_sep_593_, lean_object* v___x_594_, lean_object* v___x_595_, lean_object* v_inst_596_, lean_object* v_R_597_, lean_object* v_a_598_, lean_object* v_b_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1(v___x_591_, v___x_592_, v_sep_593_, v___x_594_, v___x_595_, v_inst_596_, v_R_597_, v_a_598_, v_b_599_);
lean_dec(v___x_595_);
lean_dec_ref(v___x_594_);
lean_dec_ref(v_sep_593_);
lean_dec(v___x_591_);
return v_res_600_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg___lam__0(lean_object* v___y_601_, lean_object* v_f_602_, lean_object* v_it_603_, lean_object* v_acc_604_, lean_object* v_hP_605_, lean_object* v_recur_606_){
_start:
{
lean_object* v_str_607_; lean_object* v_startInclusive_608_; lean_object* v_endExclusive_609_; lean_object* v___x_610_; uint8_t v_decide_611_; 
v_str_607_ = lean_ctor_get(v___y_601_, 0);
v_startInclusive_608_ = lean_ctor_get(v___y_601_, 1);
v_endExclusive_609_ = lean_ctor_get(v___y_601_, 2);
v___x_610_ = lean_nat_sub(v_endExclusive_609_, v_startInclusive_608_);
v_decide_611_ = lean_nat_dec_eq(v_it_603_, v___x_610_);
lean_dec(v___x_610_);
if (v_decide_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint32_t v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_612_ = lean_nat_add(v_startInclusive_608_, v_it_603_);
v___x_613_ = lean_string_utf8_next_fast(v_str_607_, v___x_612_);
v___x_614_ = lean_nat_sub(v___x_613_, v_startInclusive_608_);
v___x_615_ = lean_string_utf8_get_fast(v_str_607_, v___x_612_);
lean_dec(v___x_612_);
v___x_616_ = lean_box_uint32(v___x_615_);
v___x_617_ = lean_apply_2(v_f_602_, v_acc_604_, v___x_616_);
v___x_618_ = lean_apply_4(v_recur_606_, v___x_614_, v___x_617_, lean_box(0), lean_box(0));
return v___x_618_;
}
else
{
lean_dec(v_recur_606_);
lean_dec(v_f_602_);
return v_acc_604_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg___lam__0___boxed(lean_object* v___y_619_, lean_object* v_f_620_, lean_object* v_it_621_, lean_object* v_acc_622_, lean_object* v_hP_623_, lean_object* v_recur_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_Substring_Raw_foldl___redArg___lam__0(v___y_619_, v_f_620_, v_it_621_, v_acc_622_, v_hP_623_, v_recur_624_);
lean_dec(v_it_621_);
lean_dec_ref(v___y_619_);
return v_res_625_;
}
}
static lean_object* _init_l_Substring_Raw_foldl___redArg___closed__3(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_629_ = ((lean_object*)(l_Substring_Raw_foldl___redArg___closed__2));
v___x_630_ = lean_unsigned_to_nat(14u);
v___x_631_ = lean_unsigned_to_nat(22u);
v___x_632_ = ((lean_object*)(l_Substring_Raw_foldl___redArg___closed__1));
v___x_633_ = ((lean_object*)(l_Substring_Raw_foldl___redArg___closed__0));
v___x_634_ = l_mkPanicMessageWithDecl(v___x_633_, v___x_632_, v___x_631_, v___x_630_, v___x_629_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg(lean_object* v_f_635_, lean_object* v_init_636_, lean_object* v_s_637_){
_start:
{
lean_object* v___y_639_; lean_object* v_str_643_; lean_object* v_startPos_644_; lean_object* v_stopPos_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_659_; 
v_str_643_ = lean_ctor_get(v_s_637_, 0);
v_startPos_644_ = lean_ctor_get(v_s_637_, 1);
v_stopPos_645_ = lean_ctor_get(v_s_637_, 2);
v_isSharedCheck_659_ = !lean_is_exclusive(v_s_637_);
if (v_isSharedCheck_659_ == 0)
{
v___x_647_ = v_s_637_;
v_isShared_648_ = v_isSharedCheck_659_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_stopPos_645_);
lean_inc(v_startPos_644_);
lean_inc(v_str_643_);
lean_dec(v_s_637_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_659_;
goto v_resetjp_646_;
}
v___jp_638_:
{
lean_object* v___f_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___f_640_ = lean_alloc_closure((void*)(l_Substring_Raw_foldl___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_640_, 0, v___y_639_);
lean_closure_set(v___f_640_, 1, v_f_635_);
v___x_641_ = lean_unsigned_to_nat(0u);
v___x_642_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_640_, v___x_641_, v_init_636_, lean_box(0));
return v___x_642_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; uint8_t v___x_653_; 
v___x_649_ = l_String_instInhabitedSlice;
v___x_653_ = lean_string_is_valid_pos(v_str_643_, v_startPos_644_);
if (v___x_653_ == 0)
{
lean_del_object(v___x_647_);
lean_dec(v_stopPos_645_);
lean_dec(v_startPos_644_);
lean_dec_ref(v_str_643_);
goto v___jp_650_;
}
else
{
uint8_t v___x_654_; 
v___x_654_ = lean_string_is_valid_pos(v_str_643_, v_stopPos_645_);
if (v___x_654_ == 0)
{
lean_del_object(v___x_647_);
lean_dec(v_stopPos_645_);
lean_dec(v_startPos_644_);
lean_dec_ref(v_str_643_);
goto v___jp_650_;
}
else
{
uint8_t v___x_655_; 
v___x_655_ = lean_nat_dec_le(v_startPos_644_, v_stopPos_645_);
if (v___x_655_ == 0)
{
lean_del_object(v___x_647_);
lean_dec(v_stopPos_645_);
lean_dec(v_startPos_644_);
lean_dec_ref(v_str_643_);
goto v___jp_650_;
}
else
{
lean_object* v___x_657_; 
if (v_isShared_648_ == 0)
{
v___x_657_ = v___x_647_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_str_643_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v_startPos_644_);
lean_ctor_set(v_reuseFailAlloc_658_, 2, v_stopPos_645_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
v___y_639_ = v___x_657_;
goto v___jp_638_;
}
}
}
}
v___jp_650_:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_652_ = l_panic___redArg(v___x_649_, v___x_651_);
v___y_639_ = v___x_652_;
goto v___jp_638_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl(lean_object* v_00_u03b1_660_, lean_object* v_f_661_, lean_object* v_init_662_, lean_object* v_s_663_){
_start:
{
lean_object* v___y_665_; lean_object* v_str_669_; lean_object* v_startPos_670_; lean_object* v_stopPos_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_685_; 
v_str_669_ = lean_ctor_get(v_s_663_, 0);
v_startPos_670_ = lean_ctor_get(v_s_663_, 1);
v_stopPos_671_ = lean_ctor_get(v_s_663_, 2);
v_isSharedCheck_685_ = !lean_is_exclusive(v_s_663_);
if (v_isSharedCheck_685_ == 0)
{
v___x_673_ = v_s_663_;
v_isShared_674_ = v_isSharedCheck_685_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_stopPos_671_);
lean_inc(v_startPos_670_);
lean_inc(v_str_669_);
lean_dec(v_s_663_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_685_;
goto v_resetjp_672_;
}
v___jp_664_:
{
lean_object* v___f_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v___f_666_ = lean_alloc_closure((void*)(l_Substring_Raw_foldl___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_666_, 0, v___y_665_);
lean_closure_set(v___f_666_, 1, v_f_661_);
v___x_667_ = lean_unsigned_to_nat(0u);
v___x_668_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_666_, v___x_667_, v_init_662_, lean_box(0));
return v___x_668_;
}
v_resetjp_672_:
{
lean_object* v___x_675_; uint8_t v___x_679_; 
v___x_675_ = l_String_instInhabitedSlice;
v___x_679_ = lean_string_is_valid_pos(v_str_669_, v_startPos_670_);
if (v___x_679_ == 0)
{
lean_del_object(v___x_673_);
lean_dec(v_stopPos_671_);
lean_dec(v_startPos_670_);
lean_dec_ref(v_str_669_);
goto v___jp_676_;
}
else
{
uint8_t v___x_680_; 
v___x_680_ = lean_string_is_valid_pos(v_str_669_, v_stopPos_671_);
if (v___x_680_ == 0)
{
lean_del_object(v___x_673_);
lean_dec(v_stopPos_671_);
lean_dec(v_startPos_670_);
lean_dec_ref(v_str_669_);
goto v___jp_676_;
}
else
{
uint8_t v___x_681_; 
v___x_681_ = lean_nat_dec_le(v_startPos_670_, v_stopPos_671_);
if (v___x_681_ == 0)
{
lean_del_object(v___x_673_);
lean_dec(v_stopPos_671_);
lean_dec(v_startPos_670_);
lean_dec_ref(v_str_669_);
goto v___jp_676_;
}
else
{
lean_object* v___x_683_; 
if (v_isShared_674_ == 0)
{
v___x_683_ = v___x_673_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_str_669_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_startPos_670_);
lean_ctor_set(v_reuseFailAlloc_684_, 2, v_stopPos_671_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
v___y_665_ = v___x_683_;
goto v___jp_664_;
}
}
}
}
v___jp_676_:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_678_ = l_panic___redArg(v___x_675_, v___x_677_);
v___y_665_ = v___x_678_;
goto v___jp_664_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg___lam__0(lean_object* v___y_686_, lean_object* v_f_687_, lean_object* v_it_688_, lean_object* v_acc_689_, lean_object* v_hP_690_, lean_object* v_recur_691_){
_start:
{
lean_object* v___x_692_; uint8_t v_decide_693_; 
v___x_692_ = lean_unsigned_to_nat(0u);
v_decide_693_ = lean_nat_dec_eq(v_it_688_, v___x_692_);
if (v_decide_693_ == 0)
{
lean_object* v_str_694_; lean_object* v_startInclusive_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v_prevPos_698_; lean_object* v___x_699_; uint32_t v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v_str_694_ = lean_ctor_get(v___y_686_, 0);
v_startInclusive_695_ = lean_ctor_get(v___y_686_, 1);
v___x_696_ = lean_unsigned_to_nat(1u);
v___x_697_ = lean_nat_sub(v_it_688_, v___x_696_);
v_prevPos_698_ = l_String_Slice_posLE(v___y_686_, v___x_697_);
v___x_699_ = lean_nat_add(v_startInclusive_695_, v_prevPos_698_);
v___x_700_ = lean_string_utf8_get_fast(v_str_694_, v___x_699_);
lean_dec(v___x_699_);
v___x_701_ = lean_box_uint32(v___x_700_);
v___x_702_ = lean_apply_2(v_f_687_, v___x_701_, v_acc_689_);
v___x_703_ = lean_apply_4(v_recur_691_, v_prevPos_698_, v___x_702_, lean_box(0), lean_box(0));
return v___x_703_;
}
else
{
lean_dec(v_recur_691_);
lean_dec(v_f_687_);
return v_acc_689_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg___lam__0___boxed(lean_object* v___y_704_, lean_object* v_f_705_, lean_object* v_it_706_, lean_object* v_acc_707_, lean_object* v_hP_708_, lean_object* v_recur_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Substring_Raw_foldr___redArg___lam__0(v___y_704_, v_f_705_, v_it_706_, v_acc_707_, v_hP_708_, v_recur_709_);
lean_dec(v_it_706_);
lean_dec_ref(v___y_704_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg(lean_object* v_f_711_, lean_object* v_init_712_, lean_object* v_s_713_){
_start:
{
lean_object* v___y_715_; lean_object* v_str_719_; lean_object* v_startPos_720_; lean_object* v_stopPos_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_735_; 
v_str_719_ = lean_ctor_get(v_s_713_, 0);
v_startPos_720_ = lean_ctor_get(v_s_713_, 1);
v_stopPos_721_ = lean_ctor_get(v_s_713_, 2);
v_isSharedCheck_735_ = !lean_is_exclusive(v_s_713_);
if (v_isSharedCheck_735_ == 0)
{
v___x_723_ = v_s_713_;
v_isShared_724_ = v_isSharedCheck_735_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_stopPos_721_);
lean_inc(v_startPos_720_);
lean_inc(v_str_719_);
lean_dec(v_s_713_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_735_;
goto v_resetjp_722_;
}
v___jp_714_:
{
lean_object* v___f_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
lean_inc_ref(v___y_715_);
v___f_716_ = lean_alloc_closure((void*)(l_Substring_Raw_foldr___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_716_, 0, v___y_715_);
lean_closure_set(v___f_716_, 1, v_f_711_);
v___x_717_ = l_String_Slice_revPositions(v___y_715_);
lean_dec_ref(v___y_715_);
v___x_718_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_716_, v___x_717_, v_init_712_, lean_box(0));
return v___x_718_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; uint8_t v___x_729_; 
v___x_725_ = l_String_instInhabitedSlice;
v___x_729_ = lean_string_is_valid_pos(v_str_719_, v_startPos_720_);
if (v___x_729_ == 0)
{
lean_del_object(v___x_723_);
lean_dec(v_stopPos_721_);
lean_dec(v_startPos_720_);
lean_dec_ref(v_str_719_);
goto v___jp_726_;
}
else
{
uint8_t v___x_730_; 
v___x_730_ = lean_string_is_valid_pos(v_str_719_, v_stopPos_721_);
if (v___x_730_ == 0)
{
lean_del_object(v___x_723_);
lean_dec(v_stopPos_721_);
lean_dec(v_startPos_720_);
lean_dec_ref(v_str_719_);
goto v___jp_726_;
}
else
{
uint8_t v___x_731_; 
v___x_731_ = lean_nat_dec_le(v_startPos_720_, v_stopPos_721_);
if (v___x_731_ == 0)
{
lean_del_object(v___x_723_);
lean_dec(v_stopPos_721_);
lean_dec(v_startPos_720_);
lean_dec_ref(v_str_719_);
goto v___jp_726_;
}
else
{
lean_object* v___x_733_; 
if (v_isShared_724_ == 0)
{
v___x_733_ = v___x_723_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v_str_719_);
lean_ctor_set(v_reuseFailAlloc_734_, 1, v_startPos_720_);
lean_ctor_set(v_reuseFailAlloc_734_, 2, v_stopPos_721_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
v___y_715_ = v___x_733_;
goto v___jp_714_;
}
}
}
}
v___jp_726_:
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_728_ = l_panic___redArg(v___x_725_, v___x_727_);
v___y_715_ = v___x_728_;
goto v___jp_714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr(lean_object* v_00_u03b1_736_, lean_object* v_f_737_, lean_object* v_init_738_, lean_object* v_s_739_){
_start:
{
lean_object* v___y_741_; lean_object* v_str_745_; lean_object* v_startPos_746_; lean_object* v_stopPos_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_761_; 
v_str_745_ = lean_ctor_get(v_s_739_, 0);
v_startPos_746_ = lean_ctor_get(v_s_739_, 1);
v_stopPos_747_ = lean_ctor_get(v_s_739_, 2);
v_isSharedCheck_761_ = !lean_is_exclusive(v_s_739_);
if (v_isSharedCheck_761_ == 0)
{
v___x_749_ = v_s_739_;
v_isShared_750_ = v_isSharedCheck_761_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_stopPos_747_);
lean_inc(v_startPos_746_);
lean_inc(v_str_745_);
lean_dec(v_s_739_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_761_;
goto v_resetjp_748_;
}
v___jp_740_:
{
lean_object* v___f_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
lean_inc_ref(v___y_741_);
v___f_742_ = lean_alloc_closure((void*)(l_Substring_Raw_foldr___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_742_, 0, v___y_741_);
lean_closure_set(v___f_742_, 1, v_f_737_);
v___x_743_ = l_String_Slice_revPositions(v___y_741_);
lean_dec_ref(v___y_741_);
v___x_744_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_742_, v___x_743_, v_init_738_, lean_box(0));
return v___x_744_;
}
v_resetjp_748_:
{
lean_object* v___x_751_; uint8_t v___x_755_; 
v___x_751_ = l_String_instInhabitedSlice;
v___x_755_ = lean_string_is_valid_pos(v_str_745_, v_startPos_746_);
if (v___x_755_ == 0)
{
lean_del_object(v___x_749_);
lean_dec(v_stopPos_747_);
lean_dec(v_startPos_746_);
lean_dec_ref(v_str_745_);
goto v___jp_752_;
}
else
{
uint8_t v___x_756_; 
v___x_756_ = lean_string_is_valid_pos(v_str_745_, v_stopPos_747_);
if (v___x_756_ == 0)
{
lean_del_object(v___x_749_);
lean_dec(v_stopPos_747_);
lean_dec(v_startPos_746_);
lean_dec_ref(v_str_745_);
goto v___jp_752_;
}
else
{
uint8_t v___x_757_; 
v___x_757_ = lean_nat_dec_le(v_startPos_746_, v_stopPos_747_);
if (v___x_757_ == 0)
{
lean_del_object(v___x_749_);
lean_dec(v_stopPos_747_);
lean_dec(v_startPos_746_);
lean_dec_ref(v_str_745_);
goto v___jp_752_;
}
else
{
lean_object* v___x_759_; 
if (v_isShared_750_ == 0)
{
v___x_759_ = v___x_749_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_str_745_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_startPos_746_);
lean_ctor_set(v_reuseFailAlloc_760_, 2, v_stopPos_747_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
v___y_741_ = v___x_759_;
goto v___jp_740_;
}
}
}
}
v___jp_752_:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_754_ = l_panic___redArg(v___x_751_, v___x_753_);
v___y_741_ = v___x_754_;
goto v___jp_740_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_any___lam__0(lean_object* v___x_762_, lean_object* v_s_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(v_s_763_, v___x_762_, v___y_764_, lean_box(0), lean_box(0), v___y_767_, v___y_768_, v___y_769_);
return v___x_770_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_any(lean_object* v_s_771_, lean_object* v_p_772_){
_start:
{
lean_object* v___x_773_; lean_object* v_str_774_; lean_object* v_startPos_775_; lean_object* v_stopPos_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_794_; 
lean_inc_ref(v_p_772_);
v___x_773_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v_p_772_);
v_str_774_ = lean_ctor_get(v_s_771_, 0);
v_startPos_775_ = lean_ctor_get(v_s_771_, 1);
v_stopPos_776_ = lean_ctor_get(v_s_771_, 2);
v_isSharedCheck_794_ = !lean_is_exclusive(v_s_771_);
if (v_isSharedCheck_794_ == 0)
{
v___x_778_ = v_s_771_;
v_isShared_779_ = v_isSharedCheck_794_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_stopPos_776_);
lean_inc(v_startPos_775_);
lean_inc(v_str_774_);
lean_dec(v_s_771_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_794_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_780_; lean_object* v___f_781_; lean_object* v___x_782_; uint8_t v___x_787_; 
v___x_780_ = l_String_instInhabitedSlice;
v___f_781_ = lean_alloc_closure((void*)(l_Substring_Raw_any___lam__0), 8, 1);
lean_closure_set(v___f_781_, 0, v___x_773_);
v___x_782_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed), 3, 2);
lean_closure_set(v___x_782_, 0, lean_box(0));
lean_closure_set(v___x_782_, 1, v_p_772_);
v___x_787_ = lean_string_is_valid_pos(v_str_774_, v_startPos_775_);
if (v___x_787_ == 0)
{
lean_del_object(v___x_778_);
lean_dec(v_stopPos_776_);
lean_dec(v_startPos_775_);
lean_dec_ref(v_str_774_);
goto v___jp_783_;
}
else
{
uint8_t v___x_788_; 
v___x_788_ = lean_string_is_valid_pos(v_str_774_, v_stopPos_776_);
if (v___x_788_ == 0)
{
lean_del_object(v___x_778_);
lean_dec(v_stopPos_776_);
lean_dec(v_startPos_775_);
lean_dec_ref(v_str_774_);
goto v___jp_783_;
}
else
{
uint8_t v___x_789_; 
v___x_789_ = lean_nat_dec_le(v_startPos_775_, v_stopPos_776_);
if (v___x_789_ == 0)
{
lean_del_object(v___x_778_);
lean_dec(v_stopPos_776_);
lean_dec(v_startPos_775_);
lean_dec_ref(v_str_774_);
goto v___jp_783_;
}
else
{
lean_object* v___x_791_; 
if (v_isShared_779_ == 0)
{
v___x_791_ = v___x_778_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_str_774_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_startPos_775_);
lean_ctor_set(v_reuseFailAlloc_793_, 2, v_stopPos_776_);
v___x_791_ = v_reuseFailAlloc_793_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
uint8_t v___x_792_; 
v___x_792_ = l_String_Slice_contains___redArg(v___f_781_, v___x_791_, v___x_782_);
return v___x_792_;
}
}
}
}
v___jp_783_:
{
lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_784_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_785_ = l_panic___redArg(v___x_780_, v___x_784_);
v___x_786_ = l_String_Slice_contains___redArg(v___f_781_, v___x_785_, v___x_782_);
return v___x_786_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_any___boxed(lean_object* v_s_795_, lean_object* v_p_796_){
_start:
{
uint8_t v_res_797_; lean_object* v_r_798_; 
v_res_797_ = l_Substring_Raw_any(v_s_795_, v_p_796_);
v_r_798_ = lean_box(v_res_797_);
return v_r_798_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_all(lean_object* v_s_799_, lean_object* v_p_800_){
_start:
{
lean_object* v___y_802_; lean_object* v_startInclusive_803_; lean_object* v_endExclusive_804_; lean_object* v_str_810_; lean_object* v_startPos_811_; lean_object* v_stopPos_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_828_; 
v_str_810_ = lean_ctor_get(v_s_799_, 0);
v_startPos_811_ = lean_ctor_get(v_s_799_, 1);
v_stopPos_812_ = lean_ctor_get(v_s_799_, 2);
v_isSharedCheck_828_ = !lean_is_exclusive(v_s_799_);
if (v_isSharedCheck_828_ == 0)
{
v___x_814_ = v_s_799_;
v_isShared_815_ = v_isSharedCheck_828_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_stopPos_812_);
lean_inc(v_startPos_811_);
lean_inc(v_str_810_);
lean_dec(v_s_799_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_828_;
goto v_resetjp_813_;
}
v___jp_801_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; uint8_t v_decide_809_; 
v___x_805_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v_p_800_);
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = l_String_Slice_Pos_skipWhile___redArg(v___y_802_, v___x_806_, v___x_805_);
lean_dec_ref(v___y_802_);
v___x_808_ = lean_nat_sub(v_endExclusive_804_, v_startInclusive_803_);
lean_dec(v_startInclusive_803_);
lean_dec(v_endExclusive_804_);
v_decide_809_ = lean_nat_dec_eq(v___x_807_, v___x_808_);
lean_dec(v___x_808_);
lean_dec(v___x_807_);
return v_decide_809_;
}
v_resetjp_813_:
{
lean_object* v___x_816_; uint8_t v___x_822_; 
v___x_816_ = l_String_instInhabitedSlice;
v___x_822_ = lean_string_is_valid_pos(v_str_810_, v_startPos_811_);
if (v___x_822_ == 0)
{
lean_del_object(v___x_814_);
lean_dec(v_stopPos_812_);
lean_dec(v_startPos_811_);
lean_dec_ref(v_str_810_);
goto v___jp_817_;
}
else
{
uint8_t v___x_823_; 
v___x_823_ = lean_string_is_valid_pos(v_str_810_, v_stopPos_812_);
if (v___x_823_ == 0)
{
lean_del_object(v___x_814_);
lean_dec(v_stopPos_812_);
lean_dec(v_startPos_811_);
lean_dec_ref(v_str_810_);
goto v___jp_817_;
}
else
{
uint8_t v___x_824_; 
v___x_824_ = lean_nat_dec_le(v_startPos_811_, v_stopPos_812_);
if (v___x_824_ == 0)
{
lean_del_object(v___x_814_);
lean_dec(v_stopPos_812_);
lean_dec(v_startPos_811_);
lean_dec_ref(v_str_810_);
goto v___jp_817_;
}
else
{
lean_object* v___x_826_; 
lean_inc(v_stopPos_812_);
lean_inc(v_startPos_811_);
if (v_isShared_815_ == 0)
{
v___x_826_ = v___x_814_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_str_810_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v_startPos_811_);
lean_ctor_set(v_reuseFailAlloc_827_, 2, v_stopPos_812_);
v___x_826_ = v_reuseFailAlloc_827_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
v___y_802_ = v___x_826_;
v_startInclusive_803_ = v_startPos_811_;
v_endExclusive_804_ = v_stopPos_812_;
goto v___jp_801_;
}
}
}
}
v___jp_817_:
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v_startInclusive_820_; lean_object* v_endExclusive_821_; 
v___x_818_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_819_ = l_panic___redArg(v___x_816_, v___x_818_);
v_startInclusive_820_ = lean_ctor_get(v___x_819_, 1);
lean_inc(v_startInclusive_820_);
v_endExclusive_821_ = lean_ctor_get(v___x_819_, 2);
lean_inc(v_endExclusive_821_);
v___y_802_ = v___x_819_;
v_startInclusive_803_ = v_startInclusive_820_;
v_endExclusive_804_ = v_endExclusive_821_;
goto v___jp_801_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_all___boxed(lean_object* v_s_829_, lean_object* v_p_830_){
_start:
{
uint8_t v_res_831_; lean_object* v_r_832_; 
v_res_831_ = l_Substring_Raw_all(v_s_829_, v_p_830_);
v_r_832_ = lean_box(v_res_831_);
return v_r_832_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(lean_object* v_msg_833_){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = l_String_instInhabitedSlice;
v___x_835_ = lean_panic_fn_borrowed(v___x_834_, v_msg_833_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(lean_object* v_p_836_, lean_object* v_s_837_, lean_object* v_pos_838_){
_start:
{
lean_object* v_str_839_; lean_object* v_startInclusive_840_; lean_object* v_endExclusive_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v_decide_845_; 
v_str_839_ = lean_ctor_get(v_s_837_, 0);
v_startInclusive_840_ = lean_ctor_get(v_s_837_, 1);
v_endExclusive_841_ = lean_ctor_get(v_s_837_, 2);
v___x_842_ = lean_nat_add(v_startInclusive_840_, v_pos_838_);
v___x_843_ = lean_unsigned_to_nat(0u);
v___x_844_ = lean_nat_sub(v_endExclusive_841_, v___x_842_);
v_decide_845_ = lean_nat_dec_eq(v___x_843_, v___x_844_);
lean_dec(v___x_844_);
if (v_decide_845_ == 0)
{
uint32_t v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_846_ = lean_string_utf8_get_fast(v_str_839_, v___x_842_);
v___x_847_ = lean_box_uint32(v___x_846_);
lean_inc_ref(v_p_836_);
v___x_848_ = lean_apply_1(v_p_836_, v___x_847_);
v___x_849_ = lean_unbox(v___x_848_);
if (v___x_849_ == 0)
{
lean_dec(v___x_842_);
lean_dec_ref(v_p_836_);
return v_pos_838_;
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_850_ = lean_string_utf8_next_fast(v_str_839_, v___x_842_);
v___x_851_ = lean_nat_sub(v___x_850_, v___x_842_);
lean_dec(v___x_842_);
v___x_852_ = lean_nat_add(v_pos_838_, v___x_851_);
lean_dec(v___x_851_);
v___x_853_ = lean_unsigned_to_nat(1u);
v___x_854_ = lean_nat_add(v_pos_838_, v___x_853_);
v___x_855_ = lean_nat_dec_le(v___x_854_, v___x_852_);
lean_dec(v___x_854_);
if (v___x_855_ == 0)
{
lean_dec(v___x_852_);
lean_dec_ref(v_p_836_);
return v_pos_838_;
}
else
{
lean_dec(v_pos_838_);
v_pos_838_ = v___x_852_;
goto _start;
}
}
}
else
{
lean_dec(v___x_842_);
lean_dec_ref(v_p_836_);
return v_pos_838_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0___boxed(lean_object* v_p_857_, lean_object* v_s_858_, lean_object* v_pos_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(v_p_857_, v_s_858_, v_pos_859_);
lean_dec_ref(v_s_858_);
return v_res_860_;
}
}
LEAN_EXPORT uint8_t lean_substring_all(lean_object* v_s_861_, lean_object* v_p_862_){
_start:
{
lean_object* v___y_864_; lean_object* v_startInclusive_865_; lean_object* v_endExclusive_866_; lean_object* v_str_876_; lean_object* v_startPos_877_; lean_object* v_stopPos_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_888_; 
v_str_876_ = lean_ctor_get(v_s_861_, 0);
v_startPos_877_ = lean_ctor_get(v_s_861_, 1);
v_stopPos_878_ = lean_ctor_get(v_s_861_, 2);
v_isSharedCheck_888_ = !lean_is_exclusive(v_s_861_);
if (v_isSharedCheck_888_ == 0)
{
v___x_880_ = v_s_861_;
v_isShared_881_ = v_isSharedCheck_888_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_stopPos_878_);
lean_inc(v_startPos_877_);
lean_inc(v_str_876_);
lean_dec(v_s_861_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_888_;
goto v_resetjp_879_;
}
v___jp_863_:
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; uint8_t v_decide_870_; 
v___x_867_ = lean_unsigned_to_nat(0u);
v___x_868_ = l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(v_p_862_, v___y_864_, v___x_867_);
lean_dec_ref(v___y_864_);
v___x_869_ = lean_nat_sub(v_endExclusive_866_, v_startInclusive_865_);
lean_dec(v_startInclusive_865_);
lean_dec(v_endExclusive_866_);
v_decide_870_ = lean_nat_dec_eq(v___x_868_, v___x_869_);
lean_dec(v___x_869_);
lean_dec(v___x_868_);
return v_decide_870_;
}
v___jp_871_:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v_startInclusive_874_; lean_object* v_endExclusive_875_; 
v___x_872_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_873_ = l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(v___x_872_);
v_startInclusive_874_ = lean_ctor_get(v___x_873_, 1);
lean_inc(v_startInclusive_874_);
v_endExclusive_875_ = lean_ctor_get(v___x_873_, 2);
lean_inc(v_endExclusive_875_);
v___y_864_ = v___x_873_;
v_startInclusive_865_ = v_startInclusive_874_;
v_endExclusive_866_ = v_endExclusive_875_;
goto v___jp_863_;
}
v_resetjp_879_:
{
uint8_t v___x_882_; 
v___x_882_ = lean_string_is_valid_pos(v_str_876_, v_startPos_877_);
if (v___x_882_ == 0)
{
lean_del_object(v___x_880_);
lean_dec(v_stopPos_878_);
lean_dec(v_startPos_877_);
lean_dec_ref(v_str_876_);
goto v___jp_871_;
}
else
{
uint8_t v___x_883_; 
v___x_883_ = lean_string_is_valid_pos(v_str_876_, v_stopPos_878_);
if (v___x_883_ == 0)
{
lean_del_object(v___x_880_);
lean_dec(v_stopPos_878_);
lean_dec(v_startPos_877_);
lean_dec_ref(v_str_876_);
goto v___jp_871_;
}
else
{
uint8_t v___x_884_; 
v___x_884_ = lean_nat_dec_le(v_startPos_877_, v_stopPos_878_);
if (v___x_884_ == 0)
{
lean_del_object(v___x_880_);
lean_dec(v_stopPos_878_);
lean_dec(v_startPos_877_);
lean_dec_ref(v_str_876_);
goto v___jp_871_;
}
else
{
lean_object* v___x_886_; 
lean_inc(v_stopPos_878_);
lean_inc(v_startPos_877_);
if (v_isShared_881_ == 0)
{
v___x_886_ = v___x_880_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_str_876_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_startPos_877_);
lean_ctor_set(v_reuseFailAlloc_887_, 2, v_stopPos_878_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
v___y_864_ = v___x_886_;
v_startInclusive_865_ = v_startPos_877_;
v_endExclusive_866_ = v_stopPos_878_;
goto v___jp_863_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_allImpl___boxed(lean_object* v_s_889_, lean_object* v_p_890_){
_start:
{
uint8_t v_res_891_; lean_object* v_r_892_; 
v_res_891_ = lean_substring_all(v_s_889_, v_p_890_);
v_r_892_ = lean_box(v_res_891_);
return v_r_892_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_contains___lam__0(uint32_t v_c_893_, uint32_t v_a_894_){
_start:
{
uint8_t v___x_895_; 
v___x_895_ = lean_uint32_dec_eq(v_a_894_, v_c_893_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_contains___lam__0___boxed(lean_object* v_c_896_, lean_object* v_a_897_){
_start:
{
uint32_t v_c_boxed_898_; uint32_t v_a_boxed_899_; uint8_t v_res_900_; lean_object* v_r_901_; 
v_c_boxed_898_ = lean_unbox_uint32(v_c_896_);
lean_dec(v_c_896_);
v_a_boxed_899_ = lean_unbox_uint32(v_a_897_);
lean_dec(v_a_897_);
v_res_900_ = l_Substring_Raw_contains___lam__0(v_c_boxed_898_, v_a_boxed_899_);
v_r_901_ = lean_box(v_res_900_);
return v_r_901_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_contains(lean_object* v_s_902_, uint32_t v_c_903_){
_start:
{
lean_object* v___x_904_; lean_object* v___f_905_; lean_object* v___x_906_; lean_object* v_str_907_; lean_object* v_startPos_908_; lean_object* v_stopPos_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_927_; 
v___x_904_ = lean_box_uint32(v_c_903_);
v___f_905_ = lean_alloc_closure((void*)(l_Substring_Raw_contains___lam__0___boxed), 2, 1);
lean_closure_set(v___f_905_, 0, v___x_904_);
lean_inc_ref(v___f_905_);
v___x_906_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___f_905_);
v_str_907_ = lean_ctor_get(v_s_902_, 0);
v_startPos_908_ = lean_ctor_get(v_s_902_, 1);
v_stopPos_909_ = lean_ctor_get(v_s_902_, 2);
v_isSharedCheck_927_ = !lean_is_exclusive(v_s_902_);
if (v_isSharedCheck_927_ == 0)
{
v___x_911_ = v_s_902_;
v_isShared_912_ = v_isSharedCheck_927_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_stopPos_909_);
lean_inc(v_startPos_908_);
lean_inc(v_str_907_);
lean_dec(v_s_902_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_927_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v___f_914_; lean_object* v___x_915_; uint8_t v___x_920_; 
v___x_913_ = l_String_instInhabitedSlice;
v___f_914_ = lean_alloc_closure((void*)(l_Substring_Raw_any___lam__0), 8, 1);
lean_closure_set(v___f_914_, 0, v___x_906_);
v___x_915_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed), 3, 2);
lean_closure_set(v___x_915_, 0, lean_box(0));
lean_closure_set(v___x_915_, 1, v___f_905_);
v___x_920_ = lean_string_is_valid_pos(v_str_907_, v_startPos_908_);
if (v___x_920_ == 0)
{
lean_del_object(v___x_911_);
lean_dec(v_stopPos_909_);
lean_dec(v_startPos_908_);
lean_dec_ref(v_str_907_);
goto v___jp_916_;
}
else
{
uint8_t v___x_921_; 
v___x_921_ = lean_string_is_valid_pos(v_str_907_, v_stopPos_909_);
if (v___x_921_ == 0)
{
lean_del_object(v___x_911_);
lean_dec(v_stopPos_909_);
lean_dec(v_startPos_908_);
lean_dec_ref(v_str_907_);
goto v___jp_916_;
}
else
{
uint8_t v___x_922_; 
v___x_922_ = lean_nat_dec_le(v_startPos_908_, v_stopPos_909_);
if (v___x_922_ == 0)
{
lean_del_object(v___x_911_);
lean_dec(v_stopPos_909_);
lean_dec(v_startPos_908_);
lean_dec_ref(v_str_907_);
goto v___jp_916_;
}
else
{
lean_object* v___x_924_; 
if (v_isShared_912_ == 0)
{
v___x_924_ = v___x_911_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_str_907_);
lean_ctor_set(v_reuseFailAlloc_926_, 1, v_startPos_908_);
lean_ctor_set(v_reuseFailAlloc_926_, 2, v_stopPos_909_);
v___x_924_ = v_reuseFailAlloc_926_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
uint8_t v___x_925_; 
v___x_925_ = l_String_Slice_contains___redArg(v___f_914_, v___x_924_, v___x_915_);
return v___x_925_;
}
}
}
}
v___jp_916_:
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_917_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_918_ = l_panic___redArg(v___x_913_, v___x_917_);
v___x_919_ = l_String_Slice_contains___redArg(v___f_914_, v___x_918_, v___x_915_);
return v___x_919_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_contains___boxed(lean_object* v_s_928_, lean_object* v_c_929_){
_start:
{
uint32_t v_c_boxed_930_; uint8_t v_res_931_; lean_object* v_r_932_; 
v_c_boxed_930_ = lean_unbox_uint32(v_c_929_);
lean_dec(v_c_929_);
v_res_931_ = l_Substring_Raw_contains(v_s_928_, v_c_boxed_930_);
v_r_932_ = lean_box(v_res_931_);
return v_r_932_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux(lean_object* v_s_933_, lean_object* v_stopPos_934_, lean_object* v_p_935_, lean_object* v_i_936_){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_937_ = lean_unsigned_to_nat(1u);
v___x_938_ = lean_nat_add(v_i_936_, v___x_937_);
v___x_939_ = lean_nat_dec_le(v___x_938_, v_stopPos_934_);
lean_dec(v___x_938_);
if (v___x_939_ == 0)
{
lean_dec_ref(v_p_935_);
return v_i_936_;
}
else
{
uint32_t v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_940_ = lean_string_utf8_get(v_s_933_, v_i_936_);
v___x_941_ = lean_box_uint32(v___x_940_);
lean_inc_ref(v_p_935_);
v___x_942_ = lean_apply_1(v_p_935_, v___x_941_);
v___x_943_ = lean_unbox(v___x_942_);
if (v___x_943_ == 0)
{
lean_dec_ref(v_p_935_);
return v_i_936_;
}
else
{
lean_object* v___x_944_; 
v___x_944_ = lean_string_utf8_next(v_s_933_, v_i_936_);
lean_dec(v_i_936_);
v_i_936_ = v___x_944_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___boxed(lean_object* v_s_946_, lean_object* v_stopPos_947_, lean_object* v_p_948_, lean_object* v_i_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Substring_Raw_takeWhileAux(v_s_946_, v_stopPos_947_, v_p_948_, v_i_949_);
lean_dec(v_stopPos_947_);
lean_dec_ref(v_s_946_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhile(lean_object* v_x_951_, lean_object* v_x_952_){
_start:
{
lean_object* v_str_953_; lean_object* v_startPos_954_; lean_object* v_stopPos_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_963_; 
v_str_953_ = lean_ctor_get(v_x_951_, 0);
v_startPos_954_ = lean_ctor_get(v_x_951_, 1);
v_stopPos_955_ = lean_ctor_get(v_x_951_, 2);
v_isSharedCheck_963_ = !lean_is_exclusive(v_x_951_);
if (v_isSharedCheck_963_ == 0)
{
v___x_957_ = v_x_951_;
v_isShared_958_ = v_isSharedCheck_963_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_stopPos_955_);
lean_inc(v_startPos_954_);
lean_inc(v_str_953_);
lean_dec(v_x_951_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_963_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v_e_959_; lean_object* v___x_961_; 
lean_inc(v_startPos_954_);
v_e_959_ = l_Substring_Raw_takeWhileAux(v_str_953_, v_stopPos_955_, v_x_952_, v_startPos_954_);
lean_dec(v_stopPos_955_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 2, v_e_959_);
v___x_961_ = v___x_957_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v_str_953_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v_startPos_954_);
lean_ctor_set(v_reuseFailAlloc_962_, 2, v_e_959_);
v___x_961_ = v_reuseFailAlloc_962_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
return v___x_961_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(lean_object* v_a_964_, lean_object* v_s_965_, lean_object* v_stopPos_966_, lean_object* v_i_967_){
_start:
{
lean_object* v___x_968_; lean_object* v___x_969_; uint8_t v___x_970_; 
v___x_968_ = lean_unsigned_to_nat(1u);
v___x_969_ = lean_nat_add(v_i_967_, v___x_968_);
v___x_970_ = lean_nat_dec_le(v___x_969_, v_stopPos_966_);
lean_dec(v___x_969_);
if (v___x_970_ == 0)
{
lean_dec_ref(v_a_964_);
return v_i_967_;
}
else
{
uint32_t v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v___x_974_; 
v___x_971_ = lean_string_utf8_get(v_s_965_, v_i_967_);
v___x_972_ = lean_box_uint32(v___x_971_);
lean_inc_ref(v_a_964_);
v___x_973_ = lean_apply_1(v_a_964_, v___x_972_);
v___x_974_ = lean_unbox(v___x_973_);
if (v___x_974_ == 0)
{
lean_dec_ref(v_a_964_);
return v_i_967_;
}
else
{
lean_object* v___x_975_; 
v___x_975_ = lean_string_utf8_next(v_s_965_, v_i_967_);
lean_dec(v_i_967_);
v_i_967_ = v___x_975_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0___boxed(lean_object* v_a_977_, lean_object* v_s_978_, lean_object* v_stopPos_979_, lean_object* v_i_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(v_a_977_, v_s_978_, v_stopPos_979_, v_i_980_);
lean_dec(v_stopPos_979_);
lean_dec_ref(v_s_978_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* lean_substring_takewhile(lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
lean_object* v_str_984_; lean_object* v_startPos_985_; lean_object* v_stopPos_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_994_; 
v_str_984_ = lean_ctor_get(v_a_982_, 0);
v_startPos_985_ = lean_ctor_get(v_a_982_, 1);
v_stopPos_986_ = lean_ctor_get(v_a_982_, 2);
v_isSharedCheck_994_ = !lean_is_exclusive(v_a_982_);
if (v_isSharedCheck_994_ == 0)
{
v___x_988_ = v_a_982_;
v_isShared_989_ = v_isSharedCheck_994_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_stopPos_986_);
lean_inc(v_startPos_985_);
lean_inc(v_str_984_);
lean_dec(v_a_982_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_994_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v_e_990_; lean_object* v___x_992_; 
lean_inc(v_startPos_985_);
v_e_990_ = l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(v_a_983_, v_str_984_, v_stopPos_986_, v_startPos_985_);
lean_dec(v_stopPos_986_);
if (v_isShared_989_ == 0)
{
lean_ctor_set(v___x_988_, 2, v_e_990_);
v___x_992_ = v___x_988_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_str_984_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v_startPos_985_);
lean_ctor_set(v_reuseFailAlloc_993_, 2, v_e_990_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropWhile(lean_object* v_x_995_, lean_object* v_x_996_){
_start:
{
lean_object* v_str_997_; lean_object* v_startPos_998_; lean_object* v_stopPos_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1007_; 
v_str_997_ = lean_ctor_get(v_x_995_, 0);
v_startPos_998_ = lean_ctor_get(v_x_995_, 1);
v_stopPos_999_ = lean_ctor_get(v_x_995_, 2);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_x_995_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_1001_ = v_x_995_;
v_isShared_1002_ = v_isSharedCheck_1007_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_stopPos_999_);
lean_inc(v_startPos_998_);
lean_inc(v_str_997_);
lean_dec(v_x_995_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1007_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_b_1003_; lean_object* v___x_1005_; 
v_b_1003_ = l_Substring_Raw_takeWhileAux(v_str_997_, v_stopPos_999_, v_x_996_, v_startPos_998_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 1, v_b_1003_);
v___x_1005_ = v___x_1001_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_str_997_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_b_1003_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_stopPos_999_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux(lean_object* v_s_1008_, lean_object* v_begPos_1009_, lean_object* v_p_1010_, lean_object* v_i_1011_){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1012_ = lean_unsigned_to_nat(1u);
v___x_1013_ = lean_nat_add(v_begPos_1009_, v___x_1012_);
v___x_1014_ = lean_nat_dec_le(v___x_1013_, v_i_1011_);
lean_dec(v___x_1013_);
if (v___x_1014_ == 0)
{
lean_dec_ref(v_p_1010_);
return v_i_1011_;
}
else
{
lean_object* v_i_x27_1015_; uint32_t v_c_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v_i_x27_1015_ = lean_string_utf8_prev(v_s_1008_, v_i_1011_);
v_c_1016_ = lean_string_utf8_get(v_s_1008_, v_i_x27_1015_);
v___x_1017_ = lean_box_uint32(v_c_1016_);
lean_inc_ref(v_p_1010_);
v___x_1018_ = lean_apply_1(v_p_1010_, v___x_1017_);
v___x_1019_ = lean_unbox(v___x_1018_);
if (v___x_1019_ == 0)
{
lean_dec(v_i_x27_1015_);
lean_dec_ref(v_p_1010_);
return v_i_1011_;
}
else
{
lean_dec(v_i_1011_);
v_i_1011_ = v_i_x27_1015_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___boxed(lean_object* v_s_1021_, lean_object* v_begPos_1022_, lean_object* v_p_1023_, lean_object* v_i_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_Substring_Raw_takeRightWhileAux(v_s_1021_, v_begPos_1022_, v_p_1023_, v_i_1024_);
lean_dec(v_begPos_1022_);
lean_dec_ref(v_s_1021_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhile(lean_object* v_x_1026_, lean_object* v_x_1027_){
_start:
{
lean_object* v_str_1028_; lean_object* v_startPos_1029_; lean_object* v_stopPos_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1038_; 
v_str_1028_ = lean_ctor_get(v_x_1026_, 0);
v_startPos_1029_ = lean_ctor_get(v_x_1026_, 1);
v_stopPos_1030_ = lean_ctor_get(v_x_1026_, 2);
v_isSharedCheck_1038_ = !lean_is_exclusive(v_x_1026_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1032_ = v_x_1026_;
v_isShared_1033_ = v_isSharedCheck_1038_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_stopPos_1030_);
lean_inc(v_startPos_1029_);
lean_inc(v_str_1028_);
lean_dec(v_x_1026_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1038_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v_b_1034_; lean_object* v___x_1036_; 
lean_inc(v_stopPos_1030_);
v_b_1034_ = l_Substring_Raw_takeRightWhileAux(v_str_1028_, v_startPos_1029_, v_x_1027_, v_stopPos_1030_);
lean_dec(v_startPos_1029_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 1, v_b_1034_);
v___x_1036_ = v___x_1032_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v_str_1028_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_b_1034_);
lean_ctor_set(v_reuseFailAlloc_1037_, 2, v_stopPos_1030_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropRightWhile(lean_object* v_x_1039_, lean_object* v_x_1040_){
_start:
{
lean_object* v_str_1041_; lean_object* v_startPos_1042_; lean_object* v_stopPos_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1051_; 
v_str_1041_ = lean_ctor_get(v_x_1039_, 0);
v_startPos_1042_ = lean_ctor_get(v_x_1039_, 1);
v_stopPos_1043_ = lean_ctor_get(v_x_1039_, 2);
v_isSharedCheck_1051_ = !lean_is_exclusive(v_x_1039_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1045_ = v_x_1039_;
v_isShared_1046_ = v_isSharedCheck_1051_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_stopPos_1043_);
lean_inc(v_startPos_1042_);
lean_inc(v_str_1041_);
lean_dec(v_x_1039_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1051_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v_e_1047_; lean_object* v___x_1049_; 
v_e_1047_ = l_Substring_Raw_takeRightWhileAux(v_str_1041_, v_startPos_1042_, v_x_1040_, v_stopPos_1043_);
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 2, v_e_1047_);
v___x_1049_ = v___x_1045_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_str_1041_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_startPos_1042_);
lean_ctor_set(v_reuseFailAlloc_1050_, 2, v_e_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_trimLeft(lean_object* v_s_1053_){
_start:
{
lean_object* v_str_1054_; lean_object* v_startPos_1055_; lean_object* v_stopPos_1056_; lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1065_; 
v_str_1054_ = lean_ctor_get(v_s_1053_, 0);
v_startPos_1055_ = lean_ctor_get(v_s_1053_, 1);
v_stopPos_1056_ = lean_ctor_get(v_s_1053_, 2);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_s_1053_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1058_ = v_s_1053_;
v_isShared_1059_ = v_isSharedCheck_1065_;
goto v_resetjp_1057_;
}
else
{
lean_inc(v_stopPos_1056_);
lean_inc(v_startPos_1055_);
lean_inc(v_str_1054_);
lean_dec(v_s_1053_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1065_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v___x_1060_; lean_object* v_b_1061_; lean_object* v___x_1063_; 
v___x_1060_ = ((lean_object*)(l_Substring_Raw_trimLeft___closed__0));
v_b_1061_ = l_Substring_Raw_takeWhileAux(v_str_1054_, v_stopPos_1056_, v___x_1060_, v_startPos_1055_);
if (v_isShared_1059_ == 0)
{
lean_ctor_set(v___x_1058_, 1, v_b_1061_);
v___x_1063_ = v___x_1058_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_str_1054_);
lean_ctor_set(v_reuseFailAlloc_1064_, 1, v_b_1061_);
lean_ctor_set(v_reuseFailAlloc_1064_, 2, v_stopPos_1056_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_trimRight(lean_object* v_s_1066_){
_start:
{
lean_object* v_str_1067_; lean_object* v_startPos_1068_; lean_object* v_stopPos_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1078_; 
v_str_1067_ = lean_ctor_get(v_s_1066_, 0);
v_startPos_1068_ = lean_ctor_get(v_s_1066_, 1);
v_stopPos_1069_ = lean_ctor_get(v_s_1066_, 2);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_s_1066_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1071_ = v_s_1066_;
v_isShared_1072_ = v_isSharedCheck_1078_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_stopPos_1069_);
lean_inc(v_startPos_1068_);
lean_inc(v_str_1067_);
lean_dec(v_s_1066_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1078_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; lean_object* v_e_1074_; lean_object* v___x_1076_; 
v___x_1073_ = ((lean_object*)(l_Substring_Raw_trimLeft___closed__0));
v_e_1074_ = l_Substring_Raw_takeRightWhileAux(v_str_1067_, v_startPos_1068_, v___x_1073_, v_stopPos_1069_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 2, v_e_1074_);
v___x_1076_ = v___x_1071_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_str_1067_);
lean_ctor_set(v_reuseFailAlloc_1077_, 1, v_startPos_1068_);
lean_ctor_set(v_reuseFailAlloc_1077_, 2, v_e_1074_);
v___x_1076_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
return v___x_1076_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_trim(lean_object* v_x_1079_){
_start:
{
lean_object* v_str_1080_; lean_object* v_startPos_1081_; lean_object* v_stopPos_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1092_; 
v_str_1080_ = lean_ctor_get(v_x_1079_, 0);
v_startPos_1081_ = lean_ctor_get(v_x_1079_, 1);
v_stopPos_1082_ = lean_ctor_get(v_x_1079_, 2);
v_isSharedCheck_1092_ = !lean_is_exclusive(v_x_1079_);
if (v_isSharedCheck_1092_ == 0)
{
v___x_1084_ = v_x_1079_;
v_isShared_1085_ = v_isSharedCheck_1092_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_stopPos_1082_);
lean_inc(v_startPos_1081_);
lean_inc(v_str_1080_);
lean_dec(v_x_1079_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1092_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1086_; lean_object* v_b_1087_; lean_object* v_e_1088_; lean_object* v___x_1090_; 
v___x_1086_ = ((lean_object*)(l_Substring_Raw_trimLeft___closed__0));
v_b_1087_ = l_Substring_Raw_takeWhileAux(v_str_1080_, v_stopPos_1082_, v___x_1086_, v_startPos_1081_);
v_e_1088_ = l_Substring_Raw_takeRightWhileAux(v_str_1080_, v_b_1087_, v___x_1086_, v_stopPos_1082_);
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 2, v_e_1088_);
lean_ctor_set(v___x_1084_, 1, v_b_1087_);
v___x_1090_ = v___x_1084_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v_str_1080_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v_b_1087_);
lean_ctor_set(v_reuseFailAlloc_1091_, 2, v_e_1088_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
return v___x_1090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___lam__0(lean_object* v___y_1093_, uint8_t v___x_1094_, uint8_t v___x_1095_, lean_object* v_it_1096_, lean_object* v_acc_1097_, lean_object* v_hP_1098_, lean_object* v_recur_1099_){
_start:
{
lean_object* v_str_1100_; lean_object* v_startInclusive_1101_; lean_object* v_endExclusive_1102_; lean_object* v___x_1103_; uint8_t v_decide_1104_; 
v_str_1100_ = lean_ctor_get(v___y_1093_, 0);
v_startInclusive_1101_ = lean_ctor_get(v___y_1093_, 1);
v_endExclusive_1102_ = lean_ctor_get(v___y_1093_, 2);
v___x_1103_ = lean_nat_sub(v_endExclusive_1102_, v_startInclusive_1101_);
v_decide_1104_ = lean_nat_dec_eq(v_it_1096_, v___x_1103_);
lean_dec(v___x_1103_);
if (v_decide_1104_ == 0)
{
lean_object* v_snd_1105_; lean_object* v_snd_1106_; lean_object* v_fst_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1167_; 
v_snd_1105_ = lean_ctor_get(v_acc_1097_, 1);
lean_inc(v_snd_1105_);
v_snd_1106_ = lean_ctor_get(v_snd_1105_, 1);
lean_inc(v_snd_1106_);
v_fst_1107_ = lean_ctor_get(v_acc_1097_, 0);
v_isSharedCheck_1167_ = !lean_is_exclusive(v_acc_1097_);
if (v_isSharedCheck_1167_ == 0)
{
lean_object* v_unused_1168_; 
v_unused_1168_ = lean_ctor_get(v_acc_1097_, 1);
lean_dec(v_unused_1168_);
v___x_1109_ = v_acc_1097_;
v_isShared_1110_ = v_isSharedCheck_1167_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_fst_1107_);
lean_dec(v_acc_1097_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1167_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v_fst_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1165_; 
v_fst_1111_ = lean_ctor_get(v_snd_1105_, 0);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_snd_1105_);
if (v_isSharedCheck_1165_ == 0)
{
lean_object* v_unused_1166_; 
v_unused_1166_ = lean_ctor_get(v_snd_1105_, 1);
lean_dec(v_unused_1166_);
v___x_1113_ = v_snd_1105_;
v_isShared_1114_ = v_isSharedCheck_1165_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_fst_1111_);
lean_dec(v_snd_1105_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1165_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v_snd_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1163_; 
v_snd_1115_ = lean_ctor_get(v_snd_1106_, 1);
v_isSharedCheck_1163_ = !lean_is_exclusive(v_snd_1106_);
if (v_isSharedCheck_1163_ == 0)
{
lean_object* v_unused_1164_; 
v_unused_1164_ = lean_ctor_get(v_snd_1106_, 0);
lean_dec(v_unused_1164_);
v___x_1117_ = v_snd_1106_;
v_isShared_1118_ = v_isSharedCheck_1163_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_snd_1115_);
lean_dec(v_snd_1106_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1163_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___x_1119_; uint32_t v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___y_1124_; uint8_t v___y_1125_; uint8_t v___y_1143_; uint8_t v___y_1144_; uint8_t v___y_1149_; uint8_t v___y_1150_; uint8_t v___y_1155_; uint32_t v___x_1159_; uint8_t v___x_1160_; 
v___x_1119_ = lean_nat_add(v_startInclusive_1101_, v_it_1096_);
v___x_1120_ = lean_string_utf8_get_fast(v_str_1100_, v___x_1119_);
v___x_1121_ = lean_string_utf8_next_fast(v_str_1100_, v___x_1119_);
lean_dec(v___x_1119_);
v___x_1122_ = lean_nat_sub(v___x_1121_, v_startInclusive_1101_);
v___x_1159_ = 48;
v___x_1160_ = lean_uint32_dec_le(v___x_1159_, v___x_1120_);
if (v___x_1160_ == 0)
{
v___y_1155_ = v___x_1160_;
goto v___jp_1154_;
}
else
{
uint32_t v___x_1161_; uint8_t v___x_1162_; 
v___x_1161_ = 57;
v___x_1162_ = lean_uint32_dec_le(v___x_1120_, v___x_1161_);
v___y_1155_ = v___x_1162_;
goto v___jp_1154_;
}
v___jp_1123_:
{
uint32_t v___x_1126_; uint8_t v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_1126_ = 95;
v___x_1127_ = lean_uint32_dec_eq(v___x_1120_, v___x_1126_);
v___x_1128_ = lean_box(v___y_1124_);
v___x_1129_ = lean_box(v___y_1125_);
if (v_isShared_1118_ == 0)
{
lean_ctor_set(v___x_1117_, 1, v___x_1129_);
lean_ctor_set(v___x_1117_, 0, v___x_1128_);
v___x_1131_ = v___x_1117_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
lean_object* v___x_1132_; lean_object* v___x_1134_; 
v___x_1132_ = lean_box(v___x_1127_);
if (v_isShared_1114_ == 0)
{
lean_ctor_set(v___x_1113_, 1, v___x_1131_);
lean_ctor_set(v___x_1113_, 0, v___x_1132_);
v___x_1134_ = v___x_1113_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v___x_1132_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v___x_1131_);
v___x_1134_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1137_; 
v___x_1135_ = lean_box(v___x_1094_);
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 1, v___x_1134_);
lean_ctor_set(v___x_1109_, 0, v___x_1135_);
v___x_1137_ = v___x_1109_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v___x_1134_);
v___x_1137_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
lean_object* v___x_1138_; 
v___x_1138_ = lean_apply_4(v_recur_1099_, v___x_1122_, v___x_1137_, lean_box(0), lean_box(0));
return v___x_1138_;
}
}
}
}
v___jp_1142_:
{
uint8_t v___x_1145_; 
v___x_1145_ = lean_unbox(v_fst_1111_);
lean_dec(v_fst_1111_);
if (v___x_1145_ == 0)
{
v___y_1124_ = v___y_1143_;
v___y_1125_ = v___y_1144_;
goto v___jp_1123_;
}
else
{
uint32_t v___x_1146_; uint8_t v___x_1147_; 
v___x_1146_ = 95;
v___x_1147_ = lean_uint32_dec_eq(v___x_1120_, v___x_1146_);
if (v___x_1147_ == 0)
{
v___y_1124_ = v___y_1143_;
v___y_1125_ = v___y_1144_;
goto v___jp_1123_;
}
else
{
v___y_1124_ = v___y_1143_;
v___y_1125_ = v___x_1094_;
goto v___jp_1123_;
}
}
}
v___jp_1148_:
{
uint8_t v___x_1151_; 
v___x_1151_ = lean_unbox(v_fst_1107_);
lean_dec(v_fst_1107_);
if (v___x_1151_ == 0)
{
v___y_1143_ = v___y_1149_;
v___y_1144_ = v___y_1150_;
goto v___jp_1142_;
}
else
{
uint32_t v___x_1152_; uint8_t v___x_1153_; 
v___x_1152_ = 95;
v___x_1153_ = lean_uint32_dec_eq(v___x_1120_, v___x_1152_);
if (v___x_1153_ == 0)
{
v___y_1143_ = v___y_1149_;
v___y_1144_ = v___y_1150_;
goto v___jp_1142_;
}
else
{
lean_dec(v_fst_1111_);
v___y_1124_ = v___y_1149_;
v___y_1125_ = v___x_1094_;
goto v___jp_1123_;
}
}
}
v___jp_1154_:
{
uint8_t v___x_1156_; 
v___x_1156_ = lean_unbox(v_snd_1115_);
lean_dec(v_snd_1115_);
if (v___x_1156_ == 0)
{
lean_dec(v_fst_1111_);
lean_dec(v_fst_1107_);
v___y_1124_ = v___y_1155_;
v___y_1125_ = v___x_1094_;
goto v___jp_1123_;
}
else
{
if (v___y_1155_ == 0)
{
uint32_t v___x_1157_; uint8_t v___x_1158_; 
v___x_1157_ = 95;
v___x_1158_ = lean_uint32_dec_eq(v___x_1120_, v___x_1157_);
if (v___x_1158_ == 0)
{
lean_dec(v_fst_1111_);
lean_dec(v_fst_1107_);
v___y_1124_ = v___y_1155_;
v___y_1125_ = v___x_1094_;
goto v___jp_1123_;
}
else
{
v___y_1149_ = v___y_1155_;
v___y_1150_ = v___x_1158_;
goto v___jp_1148_;
}
}
else
{
v___y_1149_ = v___y_1155_;
v___y_1150_ = v___x_1095_;
goto v___jp_1148_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_recur_1099_);
return v_acc_1097_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___lam__0___boxed(lean_object* v___y_1169_, lean_object* v___x_1170_, lean_object* v___x_1171_, lean_object* v_it_1172_, lean_object* v_acc_1173_, lean_object* v_hP_1174_, lean_object* v_recur_1175_){
_start:
{
uint8_t v___x_790__boxed_1176_; uint8_t v___x_791__boxed_1177_; lean_object* v_res_1178_; 
v___x_790__boxed_1176_ = lean_unbox(v___x_1170_);
v___x_791__boxed_1177_ = lean_unbox(v___x_1171_);
v_res_1178_ = l_Substring_Raw_isNat___lam__0(v___y_1169_, v___x_790__boxed_1176_, v___x_791__boxed_1177_, v_it_1172_, v_acc_1173_, v_hP_1174_, v_recur_1175_);
lean_dec(v_it_1172_);
lean_dec_ref(v___y_1169_);
return v_res_1178_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_isNat(lean_object* v_s_1179_){
_start:
{
lean_object* v_str_1180_; lean_object* v_startPos_1181_; lean_object* v_stopPos_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1220_; 
v_str_1180_ = lean_ctor_get(v_s_1179_, 0);
v_startPos_1181_ = lean_ctor_get(v_s_1179_, 1);
v_stopPos_1182_ = lean_ctor_get(v_s_1179_, 2);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_s_1179_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1184_ = v_s_1179_;
v_isShared_1185_ = v_isSharedCheck_1220_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_stopPos_1182_);
lean_inc(v_startPos_1181_);
lean_inc(v_str_1180_);
lean_dec(v_s_1179_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1220_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1186_ = lean_nat_sub(v_stopPos_1182_, v_startPos_1181_);
v___x_1187_ = lean_unsigned_to_nat(0u);
v___x_1188_ = lean_nat_dec_eq(v___x_1186_, v___x_1187_);
lean_dec(v___x_1186_);
if (v___x_1188_ == 0)
{
uint8_t v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___y_1198_; lean_object* v___x_1209_; uint8_t v___x_1213_; 
v___x_1189_ = 1;
v___x_1190_ = lean_box(v___x_1188_);
v___x_1191_ = lean_box(v___x_1189_);
v___x_1192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1190_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
v___x_1193_ = lean_box(v___x_1188_);
v___x_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
lean_ctor_set(v___x_1194_, 1, v___x_1192_);
v___x_1195_ = lean_box(v___x_1189_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
lean_ctor_set(v___x_1196_, 1, v___x_1194_);
v___x_1209_ = l_String_instInhabitedSlice;
v___x_1213_ = lean_string_is_valid_pos(v_str_1180_, v_startPos_1181_);
if (v___x_1213_ == 0)
{
lean_del_object(v___x_1184_);
lean_dec(v_stopPos_1182_);
lean_dec(v_startPos_1181_);
lean_dec_ref(v_str_1180_);
goto v___jp_1210_;
}
else
{
uint8_t v___x_1214_; 
v___x_1214_ = lean_string_is_valid_pos(v_str_1180_, v_stopPos_1182_);
if (v___x_1214_ == 0)
{
lean_del_object(v___x_1184_);
lean_dec(v_stopPos_1182_);
lean_dec(v_startPos_1181_);
lean_dec_ref(v_str_1180_);
goto v___jp_1210_;
}
else
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_nat_dec_le(v_startPos_1181_, v_stopPos_1182_);
if (v___x_1215_ == 0)
{
lean_del_object(v___x_1184_);
lean_dec(v_stopPos_1182_);
lean_dec(v_startPos_1181_);
lean_dec_ref(v_str_1180_);
goto v___jp_1210_;
}
else
{
lean_object* v___x_1217_; 
if (v_isShared_1185_ == 0)
{
v___x_1217_ = v___x_1184_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_str_1180_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_startPos_1181_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v_stopPos_1182_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
v___y_1198_ = v___x_1217_;
goto v___jp_1197_;
}
}
}
}
v___jp_1197_:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___f_1201_; lean_object* v___x_1202_; lean_object* v_snd_1203_; lean_object* v_snd_1204_; lean_object* v_snd_1205_; uint8_t v___x_1206_; 
v___x_1199_ = lean_box(v___x_1188_);
v___x_1200_ = lean_box(v___x_1189_);
v___f_1201_ = lean_alloc_closure((void*)(l_Substring_Raw_isNat___lam__0___boxed), 7, 3);
lean_closure_set(v___f_1201_, 0, v___y_1198_);
lean_closure_set(v___f_1201_, 1, v___x_1199_);
lean_closure_set(v___f_1201_, 2, v___x_1200_);
v___x_1202_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1201_, v___x_1187_, v___x_1196_, lean_box(0));
v_snd_1203_ = lean_ctor_get(v___x_1202_, 1);
lean_inc(v_snd_1203_);
lean_dec(v___x_1202_);
v_snd_1204_ = lean_ctor_get(v_snd_1203_, 1);
lean_inc(v_snd_1204_);
lean_dec(v_snd_1203_);
v_snd_1205_ = lean_ctor_get(v_snd_1204_, 1);
v___x_1206_ = lean_unbox(v_snd_1205_);
if (v___x_1206_ == 0)
{
lean_dec(v_snd_1204_);
return v___x_1188_;
}
else
{
lean_object* v_fst_1207_; uint8_t v___x_1208_; 
v_fst_1207_ = lean_ctor_get(v_snd_1204_, 0);
lean_inc(v_fst_1207_);
lean_dec(v_snd_1204_);
v___x_1208_ = lean_unbox(v_fst_1207_);
lean_dec(v_fst_1207_);
return v___x_1208_;
}
}
v___jp_1210_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_1212_ = l_panic___redArg(v___x_1209_, v___x_1211_);
v___y_1198_ = v___x_1212_;
goto v___jp_1197_;
}
}
else
{
uint8_t v___x_1219_; 
lean_del_object(v___x_1184_);
lean_dec(v_stopPos_1182_);
lean_dec(v_startPos_1181_);
lean_dec_ref(v_str_1180_);
v___x_1219_ = 0;
return v___x_1219_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___boxed(lean_object* v_s_1221_){
_start:
{
uint8_t v_res_1222_; lean_object* v_r_1223_; 
v_res_1222_ = l_Substring_Raw_isNat(v_s_1221_);
v_r_1223_ = lean_box(v_res_1222_);
return v_r_1223_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(lean_object* v___y_1224_, lean_object* v_a_1225_, lean_object* v_b_1226_){
_start:
{
lean_object* v_str_1227_; lean_object* v_startInclusive_1228_; lean_object* v_endExclusive_1229_; lean_object* v___x_1230_; uint8_t v_decide_1231_; 
v_str_1227_ = lean_ctor_get(v___y_1224_, 0);
v_startInclusive_1228_ = lean_ctor_get(v___y_1224_, 1);
v_endExclusive_1229_ = lean_ctor_get(v___y_1224_, 2);
v___x_1230_ = lean_nat_sub(v_endExclusive_1229_, v_startInclusive_1228_);
v_decide_1231_ = lean_nat_dec_eq(v_a_1225_, v___x_1230_);
lean_dec(v___x_1230_);
if (v_decide_1231_ == 0)
{
lean_object* v___x_1232_; uint32_t v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; uint32_t v___x_1236_; uint8_t v___x_1237_; 
v___x_1232_ = lean_nat_add(v_startInclusive_1228_, v_a_1225_);
lean_dec(v_a_1225_);
v___x_1233_ = lean_string_utf8_get_fast(v_str_1227_, v___x_1232_);
v___x_1234_ = lean_string_utf8_next_fast(v_str_1227_, v___x_1232_);
lean_dec(v___x_1232_);
v___x_1235_ = lean_nat_sub(v___x_1234_, v_startInclusive_1228_);
v___x_1236_ = 95;
v___x_1237_ = lean_uint32_dec_eq(v___x_1233_, v___x_1236_);
if (v___x_1237_ == 0)
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1238_ = lean_unsigned_to_nat(10u);
v___x_1239_ = lean_nat_mul(v_b_1226_, v___x_1238_);
lean_dec(v_b_1226_);
v___x_1240_ = lean_uint32_to_nat(v___x_1233_);
v___x_1241_ = lean_unsigned_to_nat(48u);
v___x_1242_ = lean_nat_sub(v___x_1240_, v___x_1241_);
lean_dec(v___x_1240_);
v___x_1243_ = lean_nat_add(v___x_1239_, v___x_1242_);
lean_dec(v___x_1242_);
lean_dec(v___x_1239_);
v_a_1225_ = v___x_1235_;
v_b_1226_ = v___x_1243_;
goto _start;
}
else
{
v_a_1225_ = v___x_1235_;
goto _start;
}
}
else
{
lean_dec(v_a_1225_);
return v_b_1226_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg___boxed(lean_object* v___y_1246_, lean_object* v_a_1247_, lean_object* v_b_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(v___y_1246_, v_a_1247_, v_b_1248_);
lean_dec_ref(v___y_1246_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(lean_object* v___x_1250_, lean_object* v___y_1251_, lean_object* v_a_1252_, lean_object* v_b_1253_){
_start:
{
lean_object* v_str_1254_; lean_object* v_startInclusive_1255_; lean_object* v_endExclusive_1256_; lean_object* v___x_1257_; uint8_t v_decide_1258_; 
v_str_1254_ = lean_ctor_get(v___y_1251_, 0);
v_startInclusive_1255_ = lean_ctor_get(v___y_1251_, 1);
v_endExclusive_1256_ = lean_ctor_get(v___y_1251_, 2);
v___x_1257_ = lean_nat_sub(v_endExclusive_1256_, v_startInclusive_1255_);
v_decide_1258_ = lean_nat_dec_eq(v_a_1252_, v___x_1257_);
lean_dec(v___x_1257_);
if (v_decide_1258_ == 0)
{
lean_object* v_snd_1259_; lean_object* v_snd_1260_; lean_object* v_fst_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1324_; 
v_snd_1259_ = lean_ctor_get(v_b_1253_, 1);
lean_inc(v_snd_1259_);
v_snd_1260_ = lean_ctor_get(v_snd_1259_, 1);
lean_inc(v_snd_1260_);
v_fst_1261_ = lean_ctor_get(v_b_1253_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_b_1253_);
if (v_isSharedCheck_1324_ == 0)
{
lean_object* v_unused_1325_; 
v_unused_1325_ = lean_ctor_get(v_b_1253_, 1);
lean_dec(v_unused_1325_);
v___x_1263_ = v_b_1253_;
v_isShared_1264_ = v_isSharedCheck_1324_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_fst_1261_);
lean_dec(v_b_1253_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1324_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v_fst_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1322_; 
v_fst_1265_ = lean_ctor_get(v_snd_1259_, 0);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_snd_1259_);
if (v_isSharedCheck_1322_ == 0)
{
lean_object* v_unused_1323_; 
v_unused_1323_ = lean_ctor_get(v_snd_1259_, 1);
lean_dec(v_unused_1323_);
v___x_1267_ = v_snd_1259_;
v_isShared_1268_ = v_isSharedCheck_1322_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_fst_1265_);
lean_dec(v_snd_1259_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1322_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v_snd_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1320_; 
v_snd_1269_ = lean_ctor_get(v_snd_1260_, 1);
v_isSharedCheck_1320_ = !lean_is_exclusive(v_snd_1260_);
if (v_isSharedCheck_1320_ == 0)
{
lean_object* v_unused_1321_; 
v_unused_1321_ = lean_ctor_get(v_snd_1260_, 0);
lean_dec(v_unused_1321_);
v___x_1271_ = v_snd_1260_;
v_isShared_1272_ = v_isSharedCheck_1320_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_snd_1269_);
lean_dec(v_snd_1260_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1320_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1273_; uint8_t v___x_1274_; uint8_t v___x_1275_; lean_object* v___x_1276_; uint32_t v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; uint8_t v___y_1281_; uint8_t v___y_1282_; uint8_t v___y_1300_; uint8_t v___y_1301_; uint8_t v___y_1306_; uint8_t v___y_1307_; uint8_t v___y_1312_; uint32_t v___x_1316_; uint8_t v___x_1317_; 
v___x_1273_ = lean_unsigned_to_nat(0u);
v___x_1274_ = lean_nat_dec_eq(v___x_1250_, v___x_1273_);
v___x_1275_ = 1;
v___x_1276_ = lean_nat_add(v_startInclusive_1255_, v_a_1252_);
lean_dec(v_a_1252_);
v___x_1277_ = lean_string_utf8_get_fast(v_str_1254_, v___x_1276_);
v___x_1278_ = lean_string_utf8_next_fast(v_str_1254_, v___x_1276_);
lean_dec(v___x_1276_);
v___x_1279_ = lean_nat_sub(v___x_1278_, v_startInclusive_1255_);
v___x_1316_ = 48;
v___x_1317_ = lean_uint32_dec_le(v___x_1316_, v___x_1277_);
if (v___x_1317_ == 0)
{
v___y_1312_ = v___x_1317_;
goto v___jp_1311_;
}
else
{
uint32_t v___x_1318_; uint8_t v___x_1319_; 
v___x_1318_ = 57;
v___x_1319_ = lean_uint32_dec_le(v___x_1277_, v___x_1318_);
v___y_1312_ = v___x_1319_;
goto v___jp_1311_;
}
v___jp_1280_:
{
uint32_t v___x_1283_; uint8_t v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1288_; 
v___x_1283_ = 95;
v___x_1284_ = lean_uint32_dec_eq(v___x_1277_, v___x_1283_);
v___x_1285_ = lean_box(v___y_1281_);
v___x_1286_ = lean_box(v___y_1282_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 1, v___x_1286_);
lean_ctor_set(v___x_1271_, 0, v___x_1285_);
v___x_1288_ = v___x_1271_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1298_, 1, v___x_1286_);
v___x_1288_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
lean_object* v___x_1289_; lean_object* v___x_1291_; 
v___x_1289_ = lean_box(v___x_1284_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 1, v___x_1288_);
lean_ctor_set(v___x_1267_, 0, v___x_1289_);
v___x_1291_ = v___x_1267_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v___x_1289_);
lean_ctor_set(v_reuseFailAlloc_1297_, 1, v___x_1288_);
v___x_1291_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_object* v___x_1292_; lean_object* v___x_1294_; 
v___x_1292_ = lean_box(v___x_1274_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 1, v___x_1291_);
lean_ctor_set(v___x_1263_, 0, v___x_1292_);
v___x_1294_ = v___x_1263_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v___x_1292_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v___x_1291_);
v___x_1294_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
v_a_1252_ = v___x_1279_;
v_b_1253_ = v___x_1294_;
goto _start;
}
}
}
}
v___jp_1299_:
{
uint8_t v___x_1302_; 
v___x_1302_ = lean_unbox(v_fst_1265_);
lean_dec(v_fst_1265_);
if (v___x_1302_ == 0)
{
v___y_1281_ = v___y_1300_;
v___y_1282_ = v___y_1301_;
goto v___jp_1280_;
}
else
{
uint32_t v___x_1303_; uint8_t v___x_1304_; 
v___x_1303_ = 95;
v___x_1304_ = lean_uint32_dec_eq(v___x_1277_, v___x_1303_);
if (v___x_1304_ == 0)
{
v___y_1281_ = v___y_1300_;
v___y_1282_ = v___y_1301_;
goto v___jp_1280_;
}
else
{
v___y_1281_ = v___y_1300_;
v___y_1282_ = v___x_1274_;
goto v___jp_1280_;
}
}
}
v___jp_1305_:
{
uint8_t v___x_1308_; 
v___x_1308_ = lean_unbox(v_fst_1261_);
lean_dec(v_fst_1261_);
if (v___x_1308_ == 0)
{
v___y_1300_ = v___y_1306_;
v___y_1301_ = v___y_1307_;
goto v___jp_1299_;
}
else
{
uint32_t v___x_1309_; uint8_t v___x_1310_; 
v___x_1309_ = 95;
v___x_1310_ = lean_uint32_dec_eq(v___x_1277_, v___x_1309_);
if (v___x_1310_ == 0)
{
v___y_1300_ = v___y_1306_;
v___y_1301_ = v___y_1307_;
goto v___jp_1299_;
}
else
{
lean_dec(v_fst_1265_);
v___y_1281_ = v___y_1306_;
v___y_1282_ = v___x_1274_;
goto v___jp_1280_;
}
}
}
v___jp_1311_:
{
uint8_t v___x_1313_; 
v___x_1313_ = lean_unbox(v_snd_1269_);
lean_dec(v_snd_1269_);
if (v___x_1313_ == 0)
{
lean_dec(v_fst_1265_);
lean_dec(v_fst_1261_);
v___y_1281_ = v___y_1312_;
v___y_1282_ = v___x_1274_;
goto v___jp_1280_;
}
else
{
if (v___y_1312_ == 0)
{
uint32_t v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = 95;
v___x_1315_ = lean_uint32_dec_eq(v___x_1277_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_dec(v_fst_1265_);
lean_dec(v_fst_1261_);
v___y_1281_ = v___y_1312_;
v___y_1282_ = v___x_1274_;
goto v___jp_1280_;
}
else
{
v___y_1306_ = v___y_1312_;
v___y_1307_ = v___x_1315_;
goto v___jp_1305_;
}
}
else
{
v___y_1306_ = v___y_1312_;
v___y_1307_ = v___x_1275_;
goto v___jp_1305_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_1252_);
return v_b_1253_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg___boxed(lean_object* v___x_1326_, lean_object* v___y_1327_, lean_object* v_a_1328_, lean_object* v_b_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(v___x_1326_, v___y_1327_, v_a_1328_, v_b_1329_);
lean_dec_ref(v___y_1327_);
lean_dec(v___x_1326_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toNat_x3f(lean_object* v_s_1331_){
_start:
{
lean_object* v_str_1332_; lean_object* v_startPos_1333_; lean_object* v_stopPos_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1381_; 
v_str_1332_ = lean_ctor_get(v_s_1331_, 0);
v_startPos_1333_ = lean_ctor_get(v_s_1331_, 1);
v_stopPos_1334_ = lean_ctor_get(v_s_1331_, 2);
v_isSharedCheck_1381_ = !lean_is_exclusive(v_s_1331_);
if (v_isSharedCheck_1381_ == 0)
{
v___x_1336_ = v_s_1331_;
v_isShared_1337_ = v_isSharedCheck_1381_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_stopPos_1334_);
lean_inc(v_startPos_1333_);
lean_inc(v_str_1332_);
lean_dec(v_s_1331_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1381_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___y_1341_; uint8_t v___x_1347_; 
v___x_1338_ = lean_nat_sub(v_stopPos_1334_, v_startPos_1333_);
v___x_1339_ = lean_unsigned_to_nat(0u);
v___x_1347_ = lean_nat_dec_eq(v___x_1338_, v___x_1339_);
if (v___x_1347_ == 0)
{
uint8_t v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___y_1357_; uint8_t v___x_1376_; 
v___x_1348_ = 1;
v___x_1349_ = lean_box(v___x_1347_);
v___x_1350_ = lean_box(v___x_1348_);
v___x_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1349_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
v___x_1352_ = lean_box(v___x_1347_);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
lean_ctor_set(v___x_1353_, 1, v___x_1351_);
v___x_1354_ = lean_box(v___x_1348_);
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
lean_ctor_set(v___x_1355_, 1, v___x_1353_);
v___x_1376_ = lean_string_is_valid_pos(v_str_1332_, v_startPos_1333_);
if (v___x_1376_ == 0)
{
goto v___jp_1373_;
}
else
{
uint8_t v___x_1377_; 
v___x_1377_ = lean_string_is_valid_pos(v_str_1332_, v_stopPos_1334_);
if (v___x_1377_ == 0)
{
goto v___jp_1373_;
}
else
{
uint8_t v___x_1378_; 
v___x_1378_ = lean_nat_dec_le(v_startPos_1333_, v_stopPos_1334_);
if (v___x_1378_ == 0)
{
goto v___jp_1373_;
}
else
{
lean_object* v___x_1379_; 
lean_inc(v_stopPos_1334_);
lean_inc(v_startPos_1333_);
lean_inc_ref(v_str_1332_);
v___x_1379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1379_, 0, v_str_1332_);
lean_ctor_set(v___x_1379_, 1, v_startPos_1333_);
lean_ctor_set(v___x_1379_, 2, v_stopPos_1334_);
v___y_1357_ = v___x_1379_;
goto v___jp_1356_;
}
}
}
v___jp_1356_:
{
lean_object* v___x_1358_; lean_object* v_snd_1359_; lean_object* v_snd_1360_; lean_object* v_snd_1361_; uint8_t v___x_1362_; 
v___x_1358_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(v___x_1338_, v___y_1357_, v___x_1339_, v___x_1355_);
lean_dec_ref(v___y_1357_);
lean_dec(v___x_1338_);
v_snd_1359_ = lean_ctor_get(v___x_1358_, 1);
lean_inc(v_snd_1359_);
lean_dec_ref(v___x_1358_);
v_snd_1360_ = lean_ctor_get(v_snd_1359_, 1);
lean_inc(v_snd_1360_);
lean_dec(v_snd_1359_);
v_snd_1361_ = lean_ctor_get(v_snd_1360_, 1);
v___x_1362_ = lean_unbox(v_snd_1361_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; 
lean_dec(v_snd_1360_);
lean_del_object(v___x_1336_);
lean_dec(v_stopPos_1334_);
lean_dec(v_startPos_1333_);
lean_dec_ref(v_str_1332_);
v___x_1363_ = lean_box(0);
return v___x_1363_;
}
else
{
lean_object* v_fst_1364_; uint8_t v___x_1365_; 
v_fst_1364_ = lean_ctor_get(v_snd_1360_, 0);
lean_inc(v_fst_1364_);
lean_dec(v_snd_1360_);
v___x_1365_ = lean_unbox(v_fst_1364_);
lean_dec(v_fst_1364_);
if (v___x_1365_ == 0)
{
lean_object* v___x_1366_; 
lean_del_object(v___x_1336_);
lean_dec(v_stopPos_1334_);
lean_dec(v_startPos_1333_);
lean_dec_ref(v_str_1332_);
v___x_1366_ = lean_box(0);
return v___x_1366_;
}
else
{
uint8_t v___x_1367_; 
v___x_1367_ = lean_string_is_valid_pos(v_str_1332_, v_startPos_1333_);
if (v___x_1367_ == 0)
{
lean_del_object(v___x_1336_);
lean_dec(v_stopPos_1334_);
lean_dec(v_startPos_1333_);
lean_dec_ref(v_str_1332_);
goto v___jp_1344_;
}
else
{
uint8_t v___x_1368_; 
v___x_1368_ = lean_string_is_valid_pos(v_str_1332_, v_stopPos_1334_);
if (v___x_1368_ == 0)
{
lean_del_object(v___x_1336_);
lean_dec(v_stopPos_1334_);
lean_dec(v_startPos_1333_);
lean_dec_ref(v_str_1332_);
goto v___jp_1344_;
}
else
{
uint8_t v___x_1369_; 
v___x_1369_ = lean_nat_dec_le(v_startPos_1333_, v_stopPos_1334_);
if (v___x_1369_ == 0)
{
lean_del_object(v___x_1336_);
lean_dec(v_stopPos_1334_);
lean_dec(v_startPos_1333_);
lean_dec_ref(v_str_1332_);
goto v___jp_1344_;
}
else
{
lean_object* v___x_1371_; 
if (v_isShared_1337_ == 0)
{
v___x_1371_ = v___x_1336_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_str_1332_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_startPos_1333_);
lean_ctor_set(v_reuseFailAlloc_1372_, 2, v_stopPos_1334_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
v___y_1341_ = v___x_1371_;
goto v___jp_1340_;
}
}
}
}
}
}
}
v___jp_1373_:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1374_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_1375_ = l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(v___x_1374_);
v___y_1357_ = v___x_1375_;
goto v___jp_1356_;
}
}
else
{
lean_object* v___x_1380_; 
lean_dec(v___x_1338_);
lean_del_object(v___x_1336_);
lean_dec(v_stopPos_1334_);
lean_dec(v_startPos_1333_);
lean_dec_ref(v_str_1332_);
v___x_1380_ = lean_box(0);
return v___x_1380_;
}
v___jp_1340_:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(v___y_1341_, v___x_1339_, v___x_1339_);
lean_dec_ref(v___y_1341_);
v___x_1343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
return v___x_1343_;
}
v___jp_1344_:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1345_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_1346_ = l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(v___x_1345_);
v___y_1341_ = v___x_1346_;
goto v___jp_1340_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0(lean_object* v___x_1382_, lean_object* v___y_1383_, lean_object* v_inst_1384_, lean_object* v_R_1385_, lean_object* v_a_1386_, lean_object* v_b_1387_, lean_object* v_c_1388_){
_start:
{
lean_object* v___x_1389_; 
v___x_1389_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(v___x_1382_, v___y_1383_, v_a_1386_, v_b_1387_);
return v___x_1389_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___boxed(lean_object* v___x_1390_, lean_object* v___y_1391_, lean_object* v_inst_1392_, lean_object* v_R_1393_, lean_object* v_a_1394_, lean_object* v_b_1395_, lean_object* v_c_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0(v___x_1390_, v___y_1391_, v_inst_1392_, v_R_1393_, v_a_1394_, v_b_1395_, v_c_1396_);
lean_dec_ref(v___y_1391_);
lean_dec(v___x_1390_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1(lean_object* v___y_1398_, lean_object* v_inst_1399_, lean_object* v_R_1400_, lean_object* v_a_1401_, lean_object* v_b_1402_, lean_object* v_c_1403_){
_start:
{
lean_object* v___x_1404_; 
v___x_1404_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(v___y_1398_, v_a_1401_, v_b_1402_);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___boxed(lean_object* v___y_1405_, lean_object* v_inst_1406_, lean_object* v_R_1407_, lean_object* v_a_1408_, lean_object* v_b_1409_, lean_object* v_c_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1(v___y_1405_, v_inst_1406_, v_R_1407_, v_a_1408_, v_b_1409_, v_c_1410_);
lean_dec_ref(v___y_1405_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_repair(lean_object* v_x_1412_){
_start:
{
lean_object* v_str_1413_; lean_object* v_startPos_1414_; lean_object* v_stopPos_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1431_; 
v_str_1413_ = lean_ctor_get(v_x_1412_, 0);
v_startPos_1414_ = lean_ctor_get(v_x_1412_, 1);
v_stopPos_1415_ = lean_ctor_get(v_x_1412_, 2);
v_isSharedCheck_1431_ = !lean_is_exclusive(v_x_1412_);
if (v_isSharedCheck_1431_ == 0)
{
v___x_1417_ = v_x_1412_;
v_isShared_1418_ = v_isSharedCheck_1431_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_stopPos_1415_);
lean_inc(v_startPos_1414_);
lean_inc(v_str_1413_);
lean_dec(v_x_1412_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1431_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___y_1420_; uint8_t v___x_1429_; 
v___x_1429_ = lean_string_is_valid_pos(v_str_1413_, v_startPos_1414_);
if (v___x_1429_ == 0)
{
lean_object* v___x_1430_; 
lean_dec(v_startPos_1414_);
v___x_1430_ = lean_string_utf8_byte_size(v_str_1413_);
v___y_1420_ = v___x_1430_;
goto v___jp_1419_;
}
else
{
v___y_1420_ = v_startPos_1414_;
goto v___jp_1419_;
}
v___jp_1419_:
{
uint8_t v___x_1421_; 
v___x_1421_ = lean_string_is_valid_pos(v_str_1413_, v_stopPos_1415_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; lean_object* v___x_1424_; 
lean_dec(v_stopPos_1415_);
v___x_1422_ = lean_string_utf8_byte_size(v_str_1413_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 2, v___x_1422_);
lean_ctor_set(v___x_1417_, 1, v___y_1420_);
v___x_1424_ = v___x_1417_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v_str_1413_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v___y_1420_);
lean_ctor_set(v_reuseFailAlloc_1425_, 2, v___x_1422_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
else
{
lean_object* v___x_1427_; 
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 1, v___y_1420_);
v___x_1427_ = v___x_1417_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_str_1413_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v___y_1420_);
lean_ctor_set(v_reuseFailAlloc_1428_, 2, v_stopPos_1415_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_beq(lean_object* v_ss1_1432_, lean_object* v_ss2_1433_){
_start:
{
lean_object* v_ss1_1434_; lean_object* v_str_1435_; lean_object* v_startPos_1436_; lean_object* v_stopPos_1437_; lean_object* v_ss2_1438_; lean_object* v_str_1439_; lean_object* v_startPos_1440_; lean_object* v_stopPos_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v_ss1_1434_ = l_Substring_Raw_repair(v_ss1_1432_);
v_str_1435_ = lean_ctor_get(v_ss1_1434_, 0);
lean_inc_ref(v_str_1435_);
v_startPos_1436_ = lean_ctor_get(v_ss1_1434_, 1);
lean_inc(v_startPos_1436_);
v_stopPos_1437_ = lean_ctor_get(v_ss1_1434_, 2);
lean_inc(v_stopPos_1437_);
lean_dec_ref(v_ss1_1434_);
v_ss2_1438_ = l_Substring_Raw_repair(v_ss2_1433_);
v_str_1439_ = lean_ctor_get(v_ss2_1438_, 0);
lean_inc_ref(v_str_1439_);
v_startPos_1440_ = lean_ctor_get(v_ss2_1438_, 1);
lean_inc(v_startPos_1440_);
v_stopPos_1441_ = lean_ctor_get(v_ss2_1438_, 2);
lean_inc(v_stopPos_1441_);
lean_dec_ref(v_ss2_1438_);
v___x_1442_ = lean_nat_sub(v_stopPos_1437_, v_startPos_1436_);
lean_dec(v_stopPos_1437_);
v___x_1443_ = lean_nat_sub(v_stopPos_1441_, v_startPos_1440_);
lean_dec(v_stopPos_1441_);
v___x_1444_ = lean_nat_dec_eq(v___x_1442_, v___x_1443_);
lean_dec(v___x_1443_);
if (v___x_1444_ == 0)
{
lean_dec(v___x_1442_);
lean_dec(v_startPos_1440_);
lean_dec_ref(v_str_1439_);
lean_dec(v_startPos_1436_);
lean_dec_ref(v_str_1435_);
return v___x_1444_;
}
else
{
uint8_t v___x_1445_; 
v___x_1445_ = l_String_Pos_Raw_substrEq(v_str_1435_, v_startPos_1436_, v_str_1439_, v_startPos_1440_, v___x_1442_);
lean_dec(v___x_1442_);
lean_dec_ref(v_str_1439_);
lean_dec_ref(v_str_1435_);
return v___x_1445_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_beq___boxed(lean_object* v_ss1_1446_, lean_object* v_ss2_1447_){
_start:
{
uint8_t v_res_1448_; lean_object* v_r_1449_; 
v_res_1448_ = l_Substring_Raw_beq(v_ss1_1446_, v_ss2_1447_);
v_r_1449_ = lean_box(v_res_1448_);
return v_r_1449_;
}
}
LEAN_EXPORT uint8_t lean_substring_beq(lean_object* v_ss1_1450_, lean_object* v_ss2_1451_){
_start:
{
uint8_t v___x_1452_; 
v___x_1452_ = l_Substring_Raw_beq(v_ss1_1450_, v_ss2_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_beqImpl___boxed(lean_object* v_ss1_1453_, lean_object* v_ss2_1454_){
_start:
{
uint8_t v_res_1455_; lean_object* v_r_1456_; 
v_res_1455_ = lean_substring_beq(v_ss1_1453_, v_ss2_1454_);
v_r_1456_ = lean_box(v_res_1455_);
return v_r_1456_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_sameAs(lean_object* v_ss1_1459_, lean_object* v_ss2_1460_){
_start:
{
lean_object* v_startPos_1461_; lean_object* v_startPos_1462_; uint8_t v_decide_1463_; 
v_startPos_1461_ = lean_ctor_get(v_ss1_1459_, 1);
v_startPos_1462_ = lean_ctor_get(v_ss2_1460_, 1);
v_decide_1463_ = lean_nat_dec_eq(v_startPos_1461_, v_startPos_1462_);
if (v_decide_1463_ == 0)
{
lean_dec_ref(v_ss2_1460_);
lean_dec_ref(v_ss1_1459_);
return v_decide_1463_;
}
else
{
uint8_t v___x_1464_; 
v___x_1464_ = l_Substring_Raw_beq(v_ss1_1459_, v_ss2_1460_);
return v___x_1464_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_sameAs___boxed(lean_object* v_ss1_1465_, lean_object* v_ss2_1466_){
_start:
{
uint8_t v_res_1467_; lean_object* v_r_1468_; 
v_res_1467_ = l_Substring_Raw_sameAs(v_ss1_1465_, v_ss2_1466_);
v_r_1468_ = lean_box(v_res_1467_);
return v_r_1468_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(lean_object* v_s_1469_, lean_object* v_t_1470_, lean_object* v_spos_1471_, lean_object* v_tpos_1472_){
_start:
{
lean_object* v_str_1473_; lean_object* v_stopPos_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; uint8_t v___x_1477_; 
v_str_1473_ = lean_ctor_get(v_s_1469_, 0);
v_stopPos_1474_ = lean_ctor_get(v_s_1469_, 2);
v___x_1475_ = lean_unsigned_to_nat(1u);
v___x_1476_ = lean_nat_add(v_spos_1471_, v___x_1475_);
v___x_1477_ = lean_nat_dec_le(v___x_1476_, v_stopPos_1474_);
lean_dec(v___x_1476_);
if (v___x_1477_ == 0)
{
lean_dec(v_tpos_1472_);
return v_spos_1471_;
}
else
{
lean_object* v_str_1478_; lean_object* v_stopPos_1479_; lean_object* v___x_1480_; uint8_t v___x_1481_; 
v_str_1478_ = lean_ctor_get(v_t_1470_, 0);
v_stopPos_1479_ = lean_ctor_get(v_t_1470_, 2);
v___x_1480_ = lean_nat_add(v_tpos_1472_, v___x_1475_);
v___x_1481_ = lean_nat_dec_le(v___x_1480_, v_stopPos_1479_);
lean_dec(v___x_1480_);
if (v___x_1481_ == 0)
{
lean_dec(v_tpos_1472_);
return v_spos_1471_;
}
else
{
uint32_t v___x_1482_; uint32_t v___x_1483_; uint8_t v___x_1484_; 
v___x_1482_ = lean_string_utf8_get(v_str_1473_, v_spos_1471_);
v___x_1483_ = lean_string_utf8_get(v_str_1478_, v_tpos_1472_);
v___x_1484_ = lean_uint32_dec_eq(v___x_1482_, v___x_1483_);
if (v___x_1484_ == 0)
{
lean_dec(v_tpos_1472_);
return v_spos_1471_;
}
else
{
lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1485_ = lean_string_utf8_next(v_str_1473_, v_spos_1471_);
lean_dec(v_spos_1471_);
v___x_1486_ = lean_string_utf8_next(v_str_1478_, v_tpos_1472_);
lean_dec(v_tpos_1472_);
v_spos_1471_ = v___x_1485_;
v_tpos_1472_ = v___x_1486_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop___boxed(lean_object* v_s_1488_, lean_object* v_t_1489_, lean_object* v_spos_1490_, lean_object* v_tpos_1491_){
_start:
{
lean_object* v_res_1492_; 
v_res_1492_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(v_s_1488_, v_t_1489_, v_spos_1490_, v_tpos_1491_);
lean_dec_ref(v_t_1489_);
lean_dec_ref(v_s_1488_);
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_commonPrefix(lean_object* v_s_1493_, lean_object* v_t_1494_){
_start:
{
lean_object* v_str_1495_; lean_object* v_startPos_1496_; lean_object* v_startPos_1497_; lean_object* v___x_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1505_; 
v_str_1495_ = lean_ctor_get(v_s_1493_, 0);
lean_inc_ref(v_str_1495_);
v_startPos_1496_ = lean_ctor_get(v_s_1493_, 1);
lean_inc_n(v_startPos_1496_, 2);
v_startPos_1497_ = lean_ctor_get(v_t_1494_, 1);
lean_inc(v_startPos_1497_);
v___x_1498_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(v_s_1493_, v_t_1494_, v_startPos_1496_, v_startPos_1497_);
lean_dec_ref(v_s_1493_);
v_isSharedCheck_1505_ = !lean_is_exclusive(v_t_1494_);
if (v_isSharedCheck_1505_ == 0)
{
lean_object* v_unused_1506_; lean_object* v_unused_1507_; lean_object* v_unused_1508_; 
v_unused_1506_ = lean_ctor_get(v_t_1494_, 2);
lean_dec(v_unused_1506_);
v_unused_1507_ = lean_ctor_get(v_t_1494_, 1);
lean_dec(v_unused_1507_);
v_unused_1508_ = lean_ctor_get(v_t_1494_, 0);
lean_dec(v_unused_1508_);
v___x_1500_ = v_t_1494_;
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
else
{
lean_dec(v_t_1494_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1503_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 2, v___x_1498_);
lean_ctor_set(v___x_1500_, 1, v_startPos_1496_);
lean_ctor_set(v___x_1500_, 0, v_str_1495_);
v___x_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_str_1495_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_startPos_1496_);
lean_ctor_set(v_reuseFailAlloc_1504_, 2, v___x_1498_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(lean_object* v_s_1509_, lean_object* v_t_1510_, lean_object* v_spos_1511_, lean_object* v_tpos_1512_){
_start:
{
lean_object* v_str_1513_; lean_object* v_startPos_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; 
v_str_1513_ = lean_ctor_get(v_s_1509_, 0);
v_startPos_1514_ = lean_ctor_get(v_s_1509_, 1);
v___x_1515_ = lean_unsigned_to_nat(1u);
v___x_1516_ = lean_nat_add(v_startPos_1514_, v___x_1515_);
v___x_1517_ = lean_nat_dec_le(v___x_1516_, v_spos_1511_);
lean_dec(v___x_1516_);
if (v___x_1517_ == 0)
{
lean_dec(v_tpos_1512_);
return v_spos_1511_;
}
else
{
lean_object* v_str_1518_; lean_object* v_startPos_1519_; lean_object* v___x_1520_; uint8_t v___x_1521_; 
v_str_1518_ = lean_ctor_get(v_t_1510_, 0);
v_startPos_1519_ = lean_ctor_get(v_t_1510_, 1);
v___x_1520_ = lean_nat_add(v_startPos_1519_, v___x_1515_);
v___x_1521_ = lean_nat_dec_le(v___x_1520_, v_tpos_1512_);
lean_dec(v___x_1520_);
if (v___x_1521_ == 0)
{
lean_dec(v_tpos_1512_);
return v_spos_1511_;
}
else
{
lean_object* v_spos_x27_1522_; lean_object* v_tpos_x27_1523_; uint32_t v___x_1524_; uint32_t v___x_1525_; uint8_t v___x_1526_; 
v_spos_x27_1522_ = lean_string_utf8_prev(v_str_1513_, v_spos_1511_);
v_tpos_x27_1523_ = lean_string_utf8_prev(v_str_1518_, v_tpos_1512_);
lean_dec(v_tpos_1512_);
v___x_1524_ = lean_string_utf8_get(v_str_1513_, v_spos_x27_1522_);
v___x_1525_ = lean_string_utf8_get(v_str_1518_, v_tpos_x27_1523_);
v___x_1526_ = lean_uint32_dec_eq(v___x_1524_, v___x_1525_);
if (v___x_1526_ == 0)
{
lean_dec(v_tpos_x27_1523_);
lean_dec(v_spos_x27_1522_);
return v_spos_1511_;
}
else
{
lean_dec(v_spos_1511_);
v_spos_1511_ = v_spos_x27_1522_;
v_tpos_1512_ = v_tpos_x27_1523_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop___boxed(lean_object* v_s_1528_, lean_object* v_t_1529_, lean_object* v_spos_1530_, lean_object* v_tpos_1531_){
_start:
{
lean_object* v_res_1532_; 
v_res_1532_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(v_s_1528_, v_t_1529_, v_spos_1530_, v_tpos_1531_);
lean_dec_ref(v_t_1529_);
lean_dec_ref(v_s_1528_);
return v_res_1532_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_commonSuffix(lean_object* v_s_1533_, lean_object* v_t_1534_){
_start:
{
lean_object* v_str_1535_; lean_object* v_stopPos_1536_; lean_object* v_stopPos_1537_; lean_object* v___x_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1545_; 
v_str_1535_ = lean_ctor_get(v_s_1533_, 0);
lean_inc_ref(v_str_1535_);
v_stopPos_1536_ = lean_ctor_get(v_s_1533_, 2);
lean_inc_n(v_stopPos_1536_, 2);
v_stopPos_1537_ = lean_ctor_get(v_t_1534_, 2);
lean_inc(v_stopPos_1537_);
v___x_1538_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(v_s_1533_, v_t_1534_, v_stopPos_1536_, v_stopPos_1537_);
lean_dec_ref(v_s_1533_);
v_isSharedCheck_1545_ = !lean_is_exclusive(v_t_1534_);
if (v_isSharedCheck_1545_ == 0)
{
lean_object* v_unused_1546_; lean_object* v_unused_1547_; lean_object* v_unused_1548_; 
v_unused_1546_ = lean_ctor_get(v_t_1534_, 2);
lean_dec(v_unused_1546_);
v_unused_1547_ = lean_ctor_get(v_t_1534_, 1);
lean_dec(v_unused_1547_);
v_unused_1548_ = lean_ctor_get(v_t_1534_, 0);
lean_dec(v_unused_1548_);
v___x_1540_ = v_t_1534_;
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
else
{
lean_dec(v_t_1534_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1543_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 2, v_stopPos_1536_);
lean_ctor_set(v___x_1540_, 1, v___x_1538_);
lean_ctor_set(v___x_1540_, 0, v_str_1535_);
v___x_1543_ = v___x_1540_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_str_1535_);
lean_ctor_set(v_reuseFailAlloc_1544_, 1, v___x_1538_);
lean_ctor_set(v_reuseFailAlloc_1544_, 2, v_stopPos_1536_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropPrefix_x3f(lean_object* v_s_1549_, lean_object* v_pre_1550_){
_start:
{
lean_object* v_t_1551_; lean_object* v_startPos_1552_; lean_object* v_stopPos_1553_; lean_object* v_startPos_1554_; lean_object* v_stopPos_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
lean_inc_ref(v_pre_1550_);
lean_inc_ref(v_s_1549_);
v_t_1551_ = l_Substring_Raw_commonPrefix(v_s_1549_, v_pre_1550_);
v_startPos_1552_ = lean_ctor_get(v_t_1551_, 1);
lean_inc(v_startPos_1552_);
v_stopPos_1553_ = lean_ctor_get(v_t_1551_, 2);
lean_inc(v_stopPos_1553_);
lean_dec_ref(v_t_1551_);
v_startPos_1554_ = lean_ctor_get(v_pre_1550_, 1);
lean_inc(v_startPos_1554_);
v_stopPos_1555_ = lean_ctor_get(v_pre_1550_, 2);
lean_inc(v_stopPos_1555_);
lean_dec_ref(v_pre_1550_);
v___x_1556_ = lean_nat_sub(v_stopPos_1553_, v_startPos_1552_);
lean_dec(v_startPos_1552_);
v___x_1557_ = lean_nat_sub(v_stopPos_1555_, v_startPos_1554_);
lean_dec(v_startPos_1554_);
lean_dec(v_stopPos_1555_);
v___x_1558_ = lean_nat_dec_eq(v___x_1556_, v___x_1557_);
lean_dec(v___x_1557_);
lean_dec(v___x_1556_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
lean_dec(v_stopPos_1553_);
lean_dec_ref(v_s_1549_);
v___x_1559_ = lean_box(0);
return v___x_1559_;
}
else
{
lean_object* v_str_1560_; lean_object* v_stopPos_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1569_; 
v_str_1560_ = lean_ctor_get(v_s_1549_, 0);
v_stopPos_1561_ = lean_ctor_get(v_s_1549_, 2);
v_isSharedCheck_1569_ = !lean_is_exclusive(v_s_1549_);
if (v_isSharedCheck_1569_ == 0)
{
lean_object* v_unused_1570_; 
v_unused_1570_ = lean_ctor_get(v_s_1549_, 1);
lean_dec(v_unused_1570_);
v___x_1563_ = v_s_1549_;
v_isShared_1564_ = v_isSharedCheck_1569_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_stopPos_1561_);
lean_inc(v_str_1560_);
lean_dec(v_s_1549_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1569_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1566_; 
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 1, v_stopPos_1553_);
v___x_1566_ = v___x_1563_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_str_1560_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_stopPos_1553_);
lean_ctor_set(v_reuseFailAlloc_1568_, 2, v_stopPos_1561_);
v___x_1566_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1566_);
return v___x_1567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropSuffix_x3f(lean_object* v_s_1571_, lean_object* v_suff_1572_){
_start:
{
lean_object* v_t_1573_; lean_object* v_startPos_1574_; lean_object* v_stopPos_1575_; lean_object* v_startPos_1576_; lean_object* v_stopPos_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; 
lean_inc_ref(v_suff_1572_);
lean_inc_ref(v_s_1571_);
v_t_1573_ = l_Substring_Raw_commonSuffix(v_s_1571_, v_suff_1572_);
v_startPos_1574_ = lean_ctor_get(v_t_1573_, 1);
lean_inc(v_startPos_1574_);
v_stopPos_1575_ = lean_ctor_get(v_t_1573_, 2);
lean_inc(v_stopPos_1575_);
lean_dec_ref(v_t_1573_);
v_startPos_1576_ = lean_ctor_get(v_suff_1572_, 1);
lean_inc(v_startPos_1576_);
v_stopPos_1577_ = lean_ctor_get(v_suff_1572_, 2);
lean_inc(v_stopPos_1577_);
lean_dec_ref(v_suff_1572_);
v___x_1578_ = lean_nat_sub(v_stopPos_1575_, v_startPos_1574_);
lean_dec(v_stopPos_1575_);
v___x_1579_ = lean_nat_sub(v_stopPos_1577_, v_startPos_1576_);
lean_dec(v_startPos_1576_);
lean_dec(v_stopPos_1577_);
v___x_1580_ = lean_nat_dec_eq(v___x_1578_, v___x_1579_);
lean_dec(v___x_1579_);
lean_dec(v___x_1578_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; 
lean_dec(v_startPos_1574_);
lean_dec_ref(v_s_1571_);
v___x_1581_ = lean_box(0);
return v___x_1581_;
}
else
{
lean_object* v_str_1582_; lean_object* v_startPos_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1591_; 
v_str_1582_ = lean_ctor_get(v_s_1571_, 0);
v_startPos_1583_ = lean_ctor_get(v_s_1571_, 1);
v_isSharedCheck_1591_ = !lean_is_exclusive(v_s_1571_);
if (v_isSharedCheck_1591_ == 0)
{
lean_object* v_unused_1592_; 
v_unused_1592_ = lean_ctor_get(v_s_1571_, 2);
lean_dec(v_unused_1592_);
v___x_1585_ = v_s_1571_;
v_isShared_1586_ = v_isSharedCheck_1591_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_startPos_1583_);
lean_inc(v_str_1582_);
lean_dec(v_s_1571_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1591_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1588_; 
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 2, v_startPos_1574_);
v___x_1588_ = v___x_1585_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v_str_1582_);
lean_ctor_set(v_reuseFailAlloc_1590_, 1, v_startPos_1583_);
lean_ctor_set(v_reuseFailAlloc_1590_, 2, v_startPos_1574_);
v___x_1588_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
lean_object* v___x_1589_; 
v___x_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1588_);
return v___x_1589_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_bsize(lean_object* v_a_1593_){
_start:
{
lean_object* v_startPos_1594_; lean_object* v_stopPos_1595_; lean_object* v___x_1596_; 
v_startPos_1594_ = lean_ctor_get(v_a_1593_, 1);
v_stopPos_1595_ = lean_ctor_get(v_a_1593_, 2);
v___x_1596_ = lean_nat_sub(v_stopPos_1595_, v_startPos_1594_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Substring_bsize___boxed(lean_object* v_a_1597_){
_start:
{
lean_object* v_res_1598_; 
v_res_1598_ = l_Substring_bsize(v_a_1597_);
lean_dec_ref(v_a_1597_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l_Substring_toString(lean_object* v_a_1599_){
_start:
{
lean_object* v_str_1600_; lean_object* v_startPos_1601_; lean_object* v_stopPos_1602_; lean_object* v___x_1603_; 
v_str_1600_ = lean_ctor_get(v_a_1599_, 0);
v_startPos_1601_ = lean_ctor_get(v_a_1599_, 1);
v_stopPos_1602_ = lean_ctor_get(v_a_1599_, 2);
v___x_1603_ = lean_string_utf8_extract(v_str_1600_, v_startPos_1601_, v_stopPos_1602_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l_Substring_toString___boxed(lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Substring_toString(v_a_1604_);
lean_dec_ref(v_a_1604_);
return v_res_1605_;
}
}
LEAN_EXPORT uint8_t l_Substring_isEmpty(lean_object* v_ss_1606_){
_start:
{
lean_object* v_startPos_1607_; lean_object* v_stopPos_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; uint8_t v___x_1611_; 
v_startPos_1607_ = lean_ctor_get(v_ss_1606_, 1);
v_stopPos_1608_ = lean_ctor_get(v_ss_1606_, 2);
v___x_1609_ = lean_nat_sub(v_stopPos_1608_, v_startPos_1607_);
v___x_1610_ = lean_unsigned_to_nat(0u);
v___x_1611_ = lean_nat_dec_eq(v___x_1609_, v___x_1610_);
lean_dec(v___x_1609_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Substring_isEmpty___boxed(lean_object* v_ss_1612_){
_start:
{
uint8_t v_res_1613_; lean_object* v_r_1614_; 
v_res_1613_ = l_Substring_isEmpty(v_ss_1612_);
lean_dec_ref(v_ss_1612_);
v_r_1614_ = lean_box(v_res_1613_);
return v_r_1614_;
}
}
LEAN_EXPORT lean_object* l_Substring_next(lean_object* v_a_1615_, lean_object* v_a_1616_){
_start:
{
lean_object* v_str_1617_; lean_object* v_startPos_1618_; lean_object* v_stopPos_1619_; lean_object* v_absP_1620_; uint8_t v_decide_1621_; 
v_str_1617_ = lean_ctor_get(v_a_1615_, 0);
v_startPos_1618_ = lean_ctor_get(v_a_1615_, 1);
v_stopPos_1619_ = lean_ctor_get(v_a_1615_, 2);
v_absP_1620_ = lean_nat_add(v_startPos_1618_, v_a_1616_);
v_decide_1621_ = lean_nat_dec_eq(v_absP_1620_, v_stopPos_1619_);
if (v_decide_1621_ == 0)
{
lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1622_ = lean_string_utf8_next(v_str_1617_, v_absP_1620_);
lean_dec(v_absP_1620_);
v___x_1623_ = lean_nat_sub(v___x_1622_, v_startPos_1618_);
lean_dec(v___x_1622_);
return v___x_1623_;
}
else
{
lean_dec(v_absP_1620_);
lean_inc(v_a_1616_);
return v_a_1616_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_next___boxed(lean_object* v_a_1624_, lean_object* v_a_1625_){
_start:
{
lean_object* v_res_1626_; 
v_res_1626_ = l_Substring_next(v_a_1624_, v_a_1625_);
lean_dec(v_a_1625_);
lean_dec_ref(v_a_1624_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_Substring_prev(lean_object* v_a_1627_, lean_object* v_a_1628_){
_start:
{
lean_object* v_str_1629_; lean_object* v_startPos_1630_; lean_object* v_absP_1631_; uint8_t v_decide_1632_; 
v_str_1629_ = lean_ctor_get(v_a_1627_, 0);
v_startPos_1630_ = lean_ctor_get(v_a_1627_, 1);
v_absP_1631_ = lean_nat_add(v_startPos_1630_, v_a_1628_);
v_decide_1632_ = lean_nat_dec_eq(v_absP_1631_, v_startPos_1630_);
if (v_decide_1632_ == 0)
{
lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1633_ = lean_string_utf8_prev(v_str_1629_, v_absP_1631_);
lean_dec(v_absP_1631_);
v___x_1634_ = lean_nat_sub(v___x_1633_, v_startPos_1630_);
lean_dec(v___x_1633_);
return v___x_1634_;
}
else
{
lean_dec(v_absP_1631_);
lean_inc(v_a_1628_);
return v_a_1628_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_prev___boxed(lean_object* v_a_1635_, lean_object* v_a_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l_Substring_prev(v_a_1635_, v_a_1636_);
lean_dec(v_a_1636_);
lean_dec_ref(v_a_1635_);
return v_res_1637_;
}
}
LEAN_EXPORT uint8_t l_Substring_atEnd(lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v_startPos_1640_; lean_object* v_stopPos_1641_; lean_object* v___x_1642_; uint8_t v_decide_1643_; 
v_startPos_1640_ = lean_ctor_get(v_a_1638_, 1);
v_stopPos_1641_ = lean_ctor_get(v_a_1638_, 2);
v___x_1642_ = lean_nat_add(v_startPos_1640_, v_a_1639_);
v_decide_1643_ = lean_nat_dec_eq(v___x_1642_, v_stopPos_1641_);
lean_dec(v___x_1642_);
return v_decide_1643_;
}
}
LEAN_EXPORT lean_object* l_Substring_atEnd___boxed(lean_object* v_a_1644_, lean_object* v_a_1645_){
_start:
{
uint8_t v_res_1646_; lean_object* v_r_1647_; 
v_res_1646_ = l_Substring_atEnd(v_a_1644_, v_a_1645_);
lean_dec(v_a_1645_);
lean_dec_ref(v_a_1644_);
v_r_1647_ = lean_box(v_res_1646_);
return v_r_1647_;
}
}
LEAN_EXPORT uint8_t l_Substring_beq(lean_object* v_ss1_1648_, lean_object* v_ss2_1649_){
_start:
{
uint8_t v___x_1650_; 
v___x_1650_ = l_Substring_Raw_beq(v_ss1_1648_, v_ss2_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Substring_beq___boxed(lean_object* v_ss1_1651_, lean_object* v_ss2_1652_){
_start:
{
uint8_t v_res_1653_; lean_object* v_r_1654_; 
v_res_1653_ = l_Substring_beq(v_ss1_1651_, v_ss2_1652_);
v_r_1654_ = lean_box(v_res_1653_);
return v_r_1654_;
}
}
lean_object* runtime_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_BasicAux(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Substring(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Substring(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_Option_BasicAux(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Substring(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Substring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Substring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Substring(builtin);
}
#ifdef __cplusplus
}
#endif
